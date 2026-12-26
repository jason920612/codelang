"""Deterministic PE32+ console images for the Windows x64 backend.

Code starts at TEXT_RVA. Use RIP-relative addressing for data and calls
through IAT[name]. All public RVAs are offsets from the loaded image base.
"""
from struct import pack, pack_into

from amd64_images import data_address, record, words


IDATA_RVA = 0x1000
TEXT_RVA = 0x2000

IMPORTS = (
    ("kernel32.dll", ("WriteFile", "GetStdHandle", "ExitProcess", "GetCommandLineW", "WideCharToMultiByte")),
    ("shell32.dll", ("CommandLineToArgvW",)),
)


def data_rva(code_size: int) -> int:
    """Start of initialized data, followed immediately by zero-filled space."""
    if not isinstance(code_size, int) or code_size <= 0:
        raise ValueError("expected nonempty x64 code")
    return data_address(code_size, True)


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
    if type(bss_size) is not int or bss_size < 0:
        raise ValueError("expected nonnegative BSS size")
    data_start = data_rva(len(code))
    if max(len(code), len(data), bss_size) >= 1 << 31:
        raise ValueError("PE32+ image must be smaller than 2 GiB")
    sizes = words("peLayout", len(idata), len(code), len(data), bss_size, data_start)
    imports, instructions, initialized, total, memory, image_size, header_size = sizes
    if image_size >= 1 << 31:
        raise ValueError("PE32+ image must be smaller than 2 GiB")
    if header_size > IDATA_RVA or len(idata) > TEXT_RVA - IDATA_RVA:
        raise ValueError("PE header or imports exceed their reserved page")

    header = bytearray(record("peDos"))
    header.extend(record("peCoff", memory))
    header.extend(record("peOptional", instructions, total, bss_size, image_size, header_size))
    header.extend(record("peWindows"))
    header.extend(record("peDirectories", *directories[1], *directories[5]))
    header.extend(record("peAddresses", *directories[12]))

    # The order of sections is also their file order and the kind used
    # by PeSection. A virtual data tail alone consumes no file space.
    sections = [(idata, IDATA_RVA, len(idata), imports), (code, TEXT_RVA, len(code), instructions)]
    if memory:
        sections.append((data, data_start, memory, initialized))
    position = header_size
    for kind, (_, rva, extent, size) in enumerate(sections):
        header.extend(record("peSection", kind, extent, rva, size, position))
        position += size
    if len(header) > header_size:
        raise ValueError("PE section table exceeds the reserved header")
    image = header.ljust(header_size, b"\0")
    for payload, _, _, size in sections:
        image.extend(payload)
        image.extend(bytes(size - len(payload)))
    return bytes(image)
