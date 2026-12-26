"""Package position-independent AMD64 code for direct startup on Linux."""

from struct import Struct


_PAGE = 0x1000
TEXT_RVA = _PAGE
_ELF = Struct("<16sHHIQQQIHHHHHH")
_PHDR = Struct("<IIQQQQQQ")
_ET_DYN, _EM_X86_64 = 3, 62
_PT_LOAD, _PT_GNU_STACK = 1, 0x6474E551
_R, _W, _X = 4, 2, 1


def data_rva(code_size: int) -> int:
    """Start writable storage on the first page after the code."""
    if code_size < 0:
        raise ValueError("negative ELF code size")
    start = (TEXT_RVA + code_size + _PAGE - 1) & -_PAGE
    if start >= 1 << 64:
        raise ValueError("ELF code size exceeds the address space")
    return start


def make_executable(code: bytes, data: bytes = b"", *, bss_size: int = 0) -> bytes:
    """Enter code[0] with the kernel's initial stack, without a loader stub.

    File offsets and virtual addresses coincide. Linux adds a common load
    bias to all segments, preserving the encoder's RIP-relative distances.
    """
    if not code:
        raise ValueError("empty ELF entry point")
    start = data_rva(len(code))
    memory = len(data) + bss_size
    if bss_size < 0 or start + memory >= 1 << 64:
        raise ValueError("invalid ELF writable size")

    # The header page is read-only. No interpreter, relocations or section
    # table are needed. Only initialized bytes contribute to the file size.
    count = 3 + int(memory != 0)
    header_size = _ELF.size + count * _PHDR.size
    header = _ELF.pack(b"\x7fELF\x02\x01\x01", _ET_DYN, _EM_X86_64, 1,
                       TEXT_RVA, _ELF.size, 0, 0, _ELF.size, _PHDR.size, count, 0, 0, 0)

    def load(flags, offset, size, extent):
        return _PHDR.pack(_PT_LOAD, flags, offset, offset, offset, size, extent, _PAGE)

    header += load(_R, 0, header_size, header_size)
    header += load(_R | _X, TEXT_RVA, len(code), len(code))
    if memory:
        header += load(_R | _W, start, len(data), memory)
    header += _PHDR.pack(_PT_GNU_STACK, _R | _W, 0, 0, 0, 0, 0, 16)
    image = header.ljust(TEXT_RVA, b"\0") + code
    return image.ljust(start, b"\0") + data if memory else image
