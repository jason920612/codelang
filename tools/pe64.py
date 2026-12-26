"""Deterministic PE32+ console images for the Windows x64 backend.

Code starts at TEXT_RVA. Use RIP-relative addressing for data and calls
through IAT[name]. All public RVAs are offsets from the loaded image base.
"""
from struct import pack, pack_into


IMAGE_BASE = 0x140000000
FILE_ALIGNMENT = 0x200
SECTION_ALIGNMENT = 0x1000
IDATA_RVA = SECTION_ALIGNMENT
TEXT_RVA = IDATA_RVA + SECTION_ALIGNMENT
STACK_RESERVE = 16 * 1024 * 1024
STACK_COMMIT = 64 * 1024
HIGH_ENTROPY_VA = 0x20
DYNAMIC_BASE = 0x40
NX_COMPAT = 0x100
DLL_CHARACTERISTICS = HIGH_ENTROPY_VA | DYNAMIC_BASE | NX_COMPAT

IMPORTS = (
    ("kernel32.dll", ("WriteFile", "GetStdHandle", "ExitProcess", "GetCommandLineW", "WideCharToMultiByte")),
    ("shell32.dll", ("CommandLineToArgvW",)),
)


def _align(size, alignment):
    return (size + alignment - 1) & -alignment


def data_rva(code_size: int) -> int:
    """Start of initialized data, followed immediately by zero-filled space."""
    if not isinstance(code_size, int) or code_size <= 0:
        raise ValueError("expected nonempty x64 code")
    return TEXT_RVA + _align(code_size, SECTION_ALIGNMENT)


def _imports(imports):
    # Parallel address and lookup tables have one zero terminator per DLL.
    table_size = sum((len(names) + 1) * 8 for _, names in imports)
    descriptors = 2 * table_size
    descriptor_size = 20 * (len(imports) + 1)
    section = bytearray(descriptors + descriptor_size)
    iat = {}
    slot = 0
    for index, (dll, names) in enumerate(imports):
        first = IDATA_RVA + slot
        pack_into("<5I", section, descriptors + 20 * index,
                  first + table_size, 0, 0, IDATA_RVA + len(section), first)
        section.extend(dll.encode("ascii") + b"\0")
        for name in names:
            if len(section) % 2:
                section.append(0)
            iat[name] = IDATA_RVA + slot
            pack_into("<Q", section, slot, IDATA_RVA + len(section))
            section.extend(b"\0\0" + name.encode("ascii") + b"\0")  # zero hint
            slot += 8
        slot += 8
    section[table_size:descriptors] = section[:table_size]

    # All references are relative. A block containing only ABSOLUTE padding
    # permits rebasing without patching any code or data.
    section.extend(bytes(-len(section) % 4))
    reloc = IDATA_RVA + len(section)
    section.extend(pack("<IIHH", TEXT_RVA, 12, 0, 0))
    directories = {1: (IDATA_RVA + descriptors, descriptor_size),
                   5: (reloc, 12), 12: (IDATA_RVA, table_size)}
    return bytes(section), iat, directories


_IDATA, IAT, _DIRECTORIES = _imports(IMPORTS)


def make_executable(code: bytes, data: bytes = b"", *, bss_size: int = 0) -> bytes:
    """Wrap position-independent machine code. Entry is the first byte."""
    return _image(code, data, bss_size, _IDATA, _DIRECTORIES)


class _ProcedureImage:
    """Only procedure programs need file I/O. Keep the strict IAT stable."""
    TEXT_RVA = TEXT_RVA
    data_rva = staticmethod(data_rva)
    _idata, IAT, _directories = _imports((
        ("kernel32.dll", IMPORTS[0][1] + ("MultiByteToWideChar", "CreateFileW", "ReadFile", "CloseHandle")),
        IMPORTS[1],
    ))

    def make_executable(self, code: bytes, data: bytes = b"", *, bss_size: int = 0) -> bytes:
        return _image(code, data, bss_size, self._idata, self._directories)


PROCEDURES = _ProcedureImage()


def _image(code, data, bss_size, idata, directories):
    if not isinstance(bss_size, int) or bss_size < 0:
        raise ValueError("expected nonnegative BSS size")
    data_start = data_rva(len(code))
    data_size = len(data) + bss_size
    image_size = data_start + _align(data_size, SECTION_ALIGNMENT)
    if image_size >= 1 << 31:
        raise ValueError("PE32+ image must be smaller than 2 GiB")

    # No section is both writable and executable. A pure BSS section has
    # neither a file offset nor a payload.
    sections = [(b".idata", IDATA_RVA, idata, len(idata), 0x40000040),
                (b".text", TEXT_RVA, code, len(code), 0x60000020)]
    if data_size:
        sections.append((b".data", data_start, data, data_size, 0xC0000040 if data else 0xC0000080))
    pe_offset = 64
    optional_size = 112 + 16 * 8
    section_table = pe_offset + 24 + optional_size
    header_size = _align(section_table + 40 * len(sections), FILE_ALIGNMENT)
    if header_size > IDATA_RVA or len(idata) > TEXT_RVA - IDATA_RVA:
        raise ValueError("PE header or imports exceed their reserved page")
    image = bytearray(header_size)
    image[:2] = b"MZ"
    pack_into("<I", image, 60, pe_offset)
    # AMD64, executable, large-address-aware. No timestamp or COFF symbols.
    pack_into("<4sHHIIIHH", image, pe_offset, b"PE\0\0", 0x8664, len(sections),
              0, 0, 0, optional_size, 0x22)
    opt = pe_offset + 24
    code_bytes = _align(len(code), FILE_ALIGNMENT)
    init_bytes = _align(len(idata), FILE_ALIGNMENT) + _align(len(data), FILE_ALIGNMENT)
    pack_into("<HBB5I", image, opt, 0x20B, 1, 0, code_bytes, init_bytes, bss_size, TEXT_RVA, TEXT_RVA)
    pack_into("<QII6H", image, opt + 24, IMAGE_BASE, SECTION_ALIGNMENT, FILE_ALIGNMENT, 6, 0, 0, 0, 6, 0)
    pack_into("<4IHH", image, opt + 52, 0, image_size, header_size, 0, 3, DLL_CHARACTERISTICS)
    pack_into("<4QII", image, opt + 72, STACK_RESERVE, STACK_COMMIT, 1 << 20, 4096, 0, 16)
    for index, (rva, size) in directories.items():
        pack_into("<II", image, opt + 112 + index * 8, rva, size)
    for i, (name, rva, payload, virtual_size, flags) in enumerate(sections):
        raw_size = _align(len(payload), FILE_ALIGNMENT)
        pack_into("<8s6I2HI", image, section_table + i * 40, name, virtual_size, rva,
                  raw_size, len(image) if raw_size else 0, 0, 0, 0, 0, flags)
        image.extend(payload)
        image.extend(bytes(raw_size - len(payload)))
    return bytes(image)
