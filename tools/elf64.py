"""Package position-independent AMD64 code for direct startup on Linux."""

from amd64_images import data_address, record


TEXT_RVA = 0x1000


def data_rva(code_size: int) -> int:
    """Start writable storage on the first page after the code."""
    if not isinstance(code_size, int) or code_size < 0:
        raise ValueError("negative ELF code size")
    start = data_address(code_size, False)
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
    if type(bss_size) is not int or bss_size < 0:
        raise ValueError("expected nonnegative BSS size")
    start = data_rva(len(code))
    memory = len(data) + bss_size
    if start + memory >= 1 << 64:
        raise ValueError("invalid ELF writable size")

    # The header page is read-only. No interpreter, relocations or section
    # table are needed. Only initialized bytes contribute to the file size.
    count = 3 + int(memory != 0)
    header = record("elfHeader", count) + record("elfHeaderLoad", count)
    header += record("elfCode", len(code))
    if memory:
        high, low = divmod(start, 1 << 32)
        upper, lower = divmod(memory, 1 << 32)
        header += record("elfData", low, high, len(data), lower, upper)
    header += record("elfStack")
    image = header.ljust(TEXT_RVA, b"\0") + code
    return image.ljust(start, b"\0") + data if memory else image
