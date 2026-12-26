"""Emit the console boundary for directly compiled Windows and Linux programs.

R12 points to the next argument. RDI and R15 delimit remaining output space.
R13 and R14 belong to the caller's array loops, including across helper calls.
"""
from amd64 import RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R12, R15


class Console:
    def __init__(self, a, windows: bool):
        self.a = a
        self.windows = windows
        self.parse = self.convert = self.format = False

    def start(self, argc: int):
        a = self.a
        a.raw("fc")  # CLD for forward byte copies
        if self.windows:
            a.raw("48 83 e4 f0 48 83 ec 30")  # align, shadow space and argc
            a.api("GetCommandLineW")
            a.mov(RCX, RAX)
            a.raw("48 8d 54 24 20")  # lea rdx,[rsp+32]
            a.api("CommandLineToArgvW")
            a.test(RAX)
            a.jcc("e", "bad")
            # Keep the argv allocation alive until process exit.
            a.raw("4c 8d 60 08 8b 44 24 20 48 83 c4 30")  # r12 = argv+1, eax = argc
        else:
            a.raw("48 8b 04 24 4c 8d 64 24 10")  # argc, &argv[1] at process entry
        a.imm(RCX, argc)
        a.cmp(RAX, RCX)
        a.jcc("ne", "bad")

    def argument(self, text: bool):
        a = self.a
        a.raw("49 8b 34 24 49 83 c4 08")  # rsi = *r12++
        if text:
            self.convert = True
            a.addr(RAX, a.bss(4097))
            a.call("io_string")
        else:
            self.parse = True
            a.call("io_integer")

    def _string(self):
        a = self.a
        a.mark("io_string")
        if self.windows:
            # Negative input length includes the terminating NUL in the
            # 4097-byte conversion limit. Reject malformed UTF-16.
            a.push(RBP)
            a.mov(RBP, RSP)
            a.raw("48 83 e4 f0 48 83 ec 40")  # shadow space and four stack arguments
            a.mov(RDI, RAX)  # keep destination in a nonvolatile register
            a.imm(RCX, 65001)  # CP_UTF8
            a.imm(RDX, 0x80)   # WC_ERR_INVALID_CHARS
            a.mov(R8, RSI)
            a.imm(R9, -1)
            a.raw("48 89 44 24 20 c7 44 24 28 01 10 00 00")  # destination, 4097
            a.raw("31 c0 48 89 44 24 30 48 89 44 24 38")    # no replacement arguments
            a.api("WideCharToMultiByte")
            a.raw("85 c0")  # test eax,eax
            a.jcc("e", "bad")
            a.mov(RAX, RDI)
            a.mov(RSP, RBP)
            a.pop(RBP)
        else:
            # Linux argv already contains bytes. Copy through the first NUL.
            a.mov(RDX, RAX)
            a.mov(RDI, RAX)
            a.imm(RCX, 4097)
            loop, done = a.fresh(), a.fresh()
            a.mark(loop)
            a.raw("ac aa 84 c0")  # lodsb; stosb; test al,al
            a.jcc("e", done)
            a.raw("ff c9")  # dec ecx
            a.jcc("ne", loop)
            a.jmp("bad")
            a.mark(done)
            a.mov(RAX, RDX)
        a.ret()

    def _integer(self, label="io_integer", bad="bad"):
        a = self.a
        # Read ASCII digits directly from UTF-16 or byte argv. Long runs of
        # leading zeros do not consume a string slot or hit the text limit.
        read = "0f b7 0e 48 83 c6 02" if self.windows else "0f b6 0e 48 ff c6"
        a.mark(label)
        a.raw(read)  # zero-extend next character into ecx
        a.raw("83 f9 20")
        a.jcc("e", label)
        a.raw("8d 51 f7 83 fa 04")  # unsigned (c-9) <= 4
        a.jcc("be", label)
        a.mov(R8, RCX)  # preserve the first non-space character
        sign, first, digit, done = (a.fresh() for _ in range(4))
        a.raw("83 f9 2b")  # '+'
        a.jcc("e", sign)
        a.raw("83 f9 2d")  # '-'
        a.jcc("ne", first)
        a.mark(sign)
        a.raw(read)
        a.mark(first)
        a.raw("31 c0")
        # Accumulate a negative number so INT64_MIN is representable.
        # Require at least one digit and a NUL immediately after the last.
        a.mark(digit)
        a.raw("83 e9 30 83 f9 09")
        a.jcc("a", bad)
        a.raw("48 6b c0 0a")  # imul rax,rax,10
        a.jcc("o", bad)
        a.sub(RAX, RCX)
        a.jcc("o", bad)
        a.raw(read)
        a.test(RCX)
        a.jcc("ne", digit)
        a.raw("41 83 f8 2d")
        a.jcc("e", done)
        a.raw("48 f7 d8")  # neg rax
        a.jcc("o", bad)
        a.mark(done)
        a.ret()

    def begin(self, max_bytes: int):
        self.buffer = self.a.bss(max_bytes + 1)  # separate newline slot
        self.a.addr(RDI, self.buffer)
        self.a.imm(R15, max_bytes)
        self.a.add(R15, RDI)

    def _room(self):
        self.a.cmp(RDI, R15)
        self.a.jcc("ae", "bad")

    def append(self, text: bool):
        a = self.a
        if not text:
            self.format = True
            a.call("io_decimal")
            return
        loop, done = a.fresh(), a.fresh()
        a.mov(RSI, RAX)
        a.mark(loop)
        a.raw("ac 84 c0")  # lodsb; test al,al
        a.jcc("e", done)
        self._room()
        a.raw("aa")  # stosb
        a.jmp(loop)
        a.mark(done)

    def _decimal(self):
        a = self.a
        a.mark("io_decimal")
        # Build at most 19 digits and one sign backwards on the stack.
        a.mov(RSI, RSP)
        a.raw("48 83 ec 18")
        a.mov(R8, RAX)
        a.imm(RCX, 10)
        digit, copy = a.fresh(), a.fresh()
        a.test(RAX)
        a.jcc("ns", digit)
        a.raw("48 f7 d8")  # unsigned magnitude, including 2^63
        a.mark(digit)
        a.raw("31 d2 48 f7 f1 80 c2 30")  # div rcx with rdx=0, dl += '0'
        a.raw("48 ff ce 88 16")  # *--rsi = dl
        a.test(RAX)
        a.jcc("ne", digit)
        a.test(R8)
        a.jcc("ns", copy)
        a.raw("48 ff ce c6 06 2d")  # *--rsi = '-'
        a.mark(copy)
        a.raw("48 8d 4c 24 18")  # end of scratch
        a.sub(RCX, RSI)
        a.mov(RDX, R15)
        a.sub(RDX, RDI)
        a.cmp(RCX, RDX)
        a.jcc("a", "bad")
        a.raw("f3 a4 48 83 c4 18")  # rep movsb; release scratch
        a.ret()

    def space(self):
        self._room()
        self.a.raw("c6 07 20 48 ff c7")

    def _write(self):
        a = self.a
        a.raw("c6 07 0a 48 ff c7")  # *rdi++ = '\n'
        a.addr(RSI, self.buffer)
        a.sub(RDI, RSI)
        loop = a.fresh()
        if self.windows:
            a.raw("48 83 e4 f0 48 83 ec 30")
            a.imm(RCX, -11)  # STD_OUTPUT_HANDLE
            a.api("GetStdHandle")
            a.mov(RBX, RAX)
            a.mark(loop)
            a.mov(RCX, RBX)
            a.mov(RDX, RSI)
            a.mov(R8, RDI)
            a.raw("4c 8d 4c 24 28 48 c7 44 24 20 00 00 00 00")  # &written, NULL
            a.api("WriteFile")
            a.raw("85 c0")
            a.jcc("e", "bad")
            a.raw("8b 44 24 28")  # DWORD written
        else:
            a.mark(loop)
            a.mov(RDX, RDI)
            a.imm(RAX, 1)  # write
            a.imm(RDI, 1)  # stdout
            a.raw("0f 05")
            a.mov(RDI, RDX)
            a.raw("48 83 f8 fc")  # retry -EINTR
            a.jcc("e", loop)
        a.test(RAX)
        a.jcc("le", "bad")
        a.add(RSI, RAX)
        a.sub(RDI, RAX)
        a.jcc("ne", loop)

    def finish(self):
        a = self.a
        self._write()
        status = RCX if self.windows else RDI
        a.imm(status, 0)
        a.jmp("io_exit")
        a.mark("bad")
        a.imm(status, 2)
        a.mark("io_exit")
        if self.windows:
            # Failure can branch here with any stack depth.
            a.raw("48 83 e4 f0 48 83 ec 20")
            a.api("ExitProcess")
        else:
            a.imm(RAX, 60)  # exit
            a.raw("0f 05")
        if self.convert:
            self._string()
        if self.parse:
            self._integer()
        if self.format:
            self._decimal()
