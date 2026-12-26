"""System calls for the procedure backend. All names and paths use UTF-8."""
from amd64 import RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R12, R13, R14, R15


def _frame(a, windows):
    if windows:
        # The caller's stack can contain any number of expression operands.
        a.push(RBP)
        a.mov(RBP, RSP)
        a.raw("48 83 e4 f0 48 83 ec 40")  # align, shadow space and four stack arguments


def _return(a, windows):
    if windows:
        a.mov(RSP, RBP)
        a.pop(RBP)
    a.ret()


def _init(a, windows):
    a.mark("sys_init")
    a.raw("fc")  # CLD for forward string operations
    if not windows:
        # The entry point has only pushed our return address.
        a.raw("48 8b 44 24 08")  # argc
        a.store("argc", RAX)
        a.raw("48 8d 44 24 10")  # &argv[0]
        a.store("argv", RAX)
        a.ret()
        return

    _frame(a, windows)
    a.api("GetCommandLineW")
    a.mov(RCX, RAX)
    a.raw("48 8d 54 24 20")  # &argc
    a.api("CommandLineToArgvW")
    a.test(RAX)
    a.jcc("e", "bad")
    # Retain the OS pointer vector for the process lifetime. Replace each
    # consumed UTF-16 pointer with the address of its converted byte string.
    a.store("argv", RAX)
    a.mov(R12, RAX)
    a.raw("8b 44 24 20")
    a.store("argc", RAX)
    a.mov(R13, RAX)
    # The Windows command line fits 32767 UTF-16 units including NUL.
    # Each unit contributes at most three UTF-8 bytes.
    capacity = 32768 * 3
    a.addr(R14, a.bss(capacity))
    a.imm(R15, capacity)
    loop = a.fresh()
    a.mark(loop)
    a.test(R15)  # zero would request a size query instead of conversion
    a.jcc("e", "bad")
    a.imm(RCX, 65001)  # CP_UTF8
    a.imm(RDX, 0x80)   # WC_ERR_INVALID_CHARS
    a.raw("4d 8b 04 24")  # r8 = [r12]
    a.imm(R9, -1)
    a.raw("4c 89 74 24 20 4c 89 7c 24 28")  # destination, available bytes
    a.raw("31 c0 48 89 44 24 30 48 89 44 24 38")  # NULL, NULL
    a.api("WideCharToMultiByte")
    a.raw("89 c0 85 c0")  # zero-extend the returned byte count including NUL
    a.jcc("e", "bad")
    a.raw("4d 89 34 24 49 83 c4 08")  # *r12++ = r14
    a.add(R14, RAX)
    a.sub(R15, RAX)
    a.raw("49 ff cd")  # dec r13
    a.jcc("ne", loop)
    _return(a, windows)


def _transfer(a, windows, read):
    """One synchronous transfer. RBX handle, RSI address, RDI count."""
    error = "sys_file_error" if read else "bad"
    if windows:
        a.mov(RCX, RBX)
        a.mov(RDX, RSI)
        a.mov(R8, RDI)
        a.raw("4c 8d 4c 24 28 48 c7 44 24 20 00 00 00 00")  # &transferred, NULL
        a.api("ReadFile" if read else "WriteFile")
        a.raw("85 c0")
        a.jcc("e", error)
        a.raw("8b 44 24 28")  # DWORD transferred
    else:
        a.mov(RDX, RDI)
        a.mov(RDI, RBX)
        retry = a.fresh()
        a.mark(retry)
        a.imm(RAX, 0 if read else 1)
        a.raw("0f 05 48 83 f8 fc")  # syscall, retry -EINTR
        a.jcc("e", retry)
        a.mov(RDI, RDX)
        a.test(RAX)
        a.jcc("s", error)


def _write(a, windows):
    a.mark("sys_write")
    _frame(a, windows)
    a.mov(RSI, RCX)
    a.mov(RDI, RDX)
    if windows:
        a.imm(RCX, -10)
        a.sub(RCX, RAX)  # stdout -11, stderr -12
        a.api("GetStdHandle")
        a.mov(RBX, RAX)
    else:
        a.mov(RBX, RAX)
    loop, done = a.fresh(), a.fresh()
    a.test(RDI)
    a.jcc("e", done)
    a.mark(loop)
    _transfer(a, windows, False)
    a.test(RAX)
    a.jcc("e", "bad")
    a.add(RSI, RAX)
    a.sub(RDI, RAX)
    a.jcc("ne", loop)
    a.mark(done)
    a.imm(RAX, 0)
    _return(a, windows)


def _open(a, windows):
    if windows:
        a.addr(RBX, a.bss(32768 * 2))
        a.imm(RCX, 65001)
        a.imm(RDX, 8)  # MB_ERR_INVALID_CHARS
        a.mov(R8, R12)
        a.imm(R9, -1)
        a.raw("48 89 5c 24 20 c7 44 24 28 00 80 00 00")  # path, 32768 WCHARs
        a.api("MultiByteToWideChar")
        a.raw("85 c0")
        a.jcc("e", "sys_file_error")
        a.mov(RCX, RBX)
        a.imm(RDX, 0x80000000)  # GENERIC_READ
        a.imm(R8, 3)  # share read/write
        a.imm(R9, 0)
        a.raw("c7 44 24 20 03 00 00 00")  # OPEN_EXISTING
        a.raw("c7 44 24 28 80 00 00 00")  # FILE_ATTRIBUTE_NORMAL
        a.raw("48 c7 44 24 30 00 00 00 00")
        a.api("CreateFileW")
        a.raw("48 83 f8 ff")  # INVALID_HANDLE_VALUE
        a.jcc("e", "sys_file_error")
    else:
        a.mov(RDI, R12)
        a.imm(RSI, 0)  # O_RDONLY
        retry = a.fresh()
        a.mark(retry)
        a.imm(RAX, 2)  # open
        a.raw("0f 05 48 83 f8 fc")
        a.jcc("e", retry)
        a.test(RAX)
        a.jcc("s", "sys_file_error")
    a.mov(RBX, RAX)


def _read(a, windows):
    # Both entries take RAX=path, RCX=bytes, RDX=size. Baselines compare
    # the exact prefix and then accept only CR/LF, with no tail size limit.
    a.mark("sys_read")
    a.imm(R15, 0)
    a.jmp("sys_file")
    a.mark("sys_baseline")
    a.addr(R15, a.bss(4096))
    a.mark("sys_file")
    _frame(a, windows)
    a.mov(R12, RAX)  # retain path for diagnostics
    a.mov(R13, RCX)
    a.mov(R14, RDX)
    _open(a, windows)
    a.test(R15)
    a.jcc("ne", "sys_compare")
    a.mov(RSI, R13)
    a.mov(RDI, R14)
    loop, done = a.fresh(), a.fresh()
    a.mark(loop)
    a.test(RDI)
    a.jcc("e", done)
    _transfer(a, windows, True)
    a.test(RAX)
    a.jcc("e", done)
    a.add(RSI, RAX)
    a.sub(RDI, RAX)
    a.jmp(loop)
    a.mark(done)
    a.sub(R14, RDI)  # requested minus remaining
    a.jmp("sys_close")

    a.mark("sys_compare")
    a.test(R13)
    a.jcc("e", "stream_no_capture")
    block, prefix, tail, next_byte, mismatch, eof = (a.fresh() for _ in range(6))
    a.mark(block)
    a.mov(RSI, R15)
    a.imm(RDI, 4096)
    _transfer(a, windows, True)
    a.test(RAX)
    a.jcc("e", eof)
    a.mov(RCX, RAX)
    a.cmp(RCX, R14)
    a.jcc("be", prefix)
    a.mov(RCX, R14)
    a.mark(prefix)
    a.sub(R14, RCX)
    a.sub(RAX, RCX)  # bytes in this block past the expected prefix
    a.mov(RDI, R13)
    a.test(RCX)
    a.jcc("e", tail)
    a.raw("fc f3 a6")  # cld; repe cmpsb
    a.jcc("ne", mismatch)
    a.mov(R13, RDI)
    a.mark(tail)
    a.test(RAX)
    a.jcc("e", block)
    a.raw("8a 16 80 fa 0d")  # dl = *rsi, compare CR
    a.jcc("e", next_byte)
    a.raw("80 fa 0a")
    a.jcc("ne", mismatch)
    a.mark(next_byte)
    a.raw("48 ff c6 48 ff c8")  # inc rsi; dec rax
    a.jmp(tail)
    a.mark(mismatch)
    a.imm(R14, 0)
    a.jmp("sys_close")
    a.mark(eof)
    a.test(R14)
    a.boolean("e")  # the expected prefix must be exhausted
    a.mov(R14, RAX)

    a.mark("sys_close")
    if windows:
        a.mov(RCX, RBX)
        a.api("CloseHandle")
        a.raw("85 c0")
        a.jcc("e", "sys_file_error")
    else:
        a.mov(RDI, RBX)
        a.imm(RAX, 3)  # close
        a.raw("0f 05")
        a.test(RAX)
        a.jcc("s", "sys_file_error")
    a.mov(RAX, R14)
    _return(a, windows)

    a.mark("sys_file_error")
    a.mov(RCX, R12)
    a.imm(RDX, 0)
    count, report = a.fresh(), a.fresh()
    a.mark(count)
    a.raw("80 3c 11 00")  # cmp byte [rcx+rdx],0
    a.jcc("e", report)
    a.raw("48 ff c2")
    a.jmp(count)
    a.mark(report)
    a.imm(RAX, 2)
    a.call("sys_write")
    message = ": cannot read file\n"
    a.addr(RCX, a.literal(message))
    a.imm(RDX, len(message))
    a.imm(RAX, 2)
    a.call("sys_write")
    a.call("flush")
    a.imm(RAX, 2)
    a.jmp("sys_exit")


def emit_system(a, windows: bool):
    _init(a, windows)
    _write(a, windows)
    _read(a, windows)
    a.mark("sys_exit")
    if windows:
        a.mov(RCX, RAX)
        a.raw("48 83 e4 f0 48 83 ec 20")
        a.api("ExitProcess")
    else:
        a.mov(RDI, RAX)
        a.imm(RAX, 60)  # exit
        a.raw("0f 05")
