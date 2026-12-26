"""Emit the sequential runtime's byte streams and diagnostic boundaries."""
from amd64 import RAX, RCX, RDX, RSI, RDI, R8


CAPACITY = 4 * 1024 * 1024
SOURCE = 1024 * 1024
BUFFER = 16 * 1024


def emit_stream(a):
    # A null cursor means ordinary output. Otherwise it points one byte
    # past the captured prefix, with one more byte reserved for the NUL.
    capture, cursor = a.bss(CAPACITY + 1), a.bss()
    output, pending = a.bss(BUFFER), a.bss()

    a.mark("rt_capture")
    a.load(RAX, cursor)
    a.test(RAX)
    a.jcc("ne", "stream_nested")
    a.addr(RAX, capture)
    a.store(cursor, RAX)
    a.jmp("stream_zero")

    # Preserve the path in RAX for matchFile. A null RCX asks sys_baseline
    # to diagnose the missing capture after checking that the file opens.
    a.mark("rt_matchFile")
    a.call("ptr")
    a.call("stream_take")
    a.jmp("sys_baseline")
    a.mark("rt_finish")
    a.call("stream_take")
    a.test(RCX)
    a.jcc("e", "stream_no_capture")
    a.mov(RAX, RCX)
    a.mov(RCX, RDX)
    a.jmp("intern")

    a.mark("stream_take")
    a.load(RDX, cursor)
    a.imm(RCX, 0)
    a.test(RDX)
    a.jcc("e", "stream_taken")
    a.raw("c6 02 00")  # mov byte [rdx],0
    a.store(cursor, RCX)
    a.addr(RCX, capture)
    a.sub(RDX, RCX)
    a.mark("stream_taken")
    a.ret()

    # All callers of stream_length supply an already terminated pointer.
    a.mark("stream_length")
    a.mov(RSI, RAX)
    a.mov(RDI, RAX)
    a.imm(RCX, -1)
    a.raw("31 c0 fc f2 ae")  # xor eax,eax / cld / repne scasb
    a.raw("48 f7 d1 48 ff c9")  # not rcx / dec rcx
    a.mov(RAX, RSI)
    a.ret()

    a.mark("rt_put")
    a.call("ptr")
    a.jmp("stream_write")
    a.mark("rt_num")
    a.call("stream_decimal")
    a.jmp("stream_write")
    a.mark("stream")
    a.call("stream_length")
    a.mark("stream_write")  # RAX = bytes, RCX = length
    a.mov(RSI, RAX)
    a.load(RDI, cursor)
    a.test(RDI)
    a.jcc("e", "stream_stdout")
    a.addr(RDX, capture)
    a.imm(R8, CAPACITY)
    a.add(RDX, R8)
    a.sub(RDX, RDI)
    a.cmp(RCX, RDX)
    a.jcc("a", "stream_capacity")
    a.raw("fc f3 a4")  # cld / rep movsb
    a.store(cursor, RDI)
    a.jmp("stream_zero")

    a.mark("stream_stdout")
    a.load(RDX, pending)
    a.mov(RAX, RDX)
    a.add(RAX, RCX)
    a.imm(R8, BUFFER)
    a.cmp(RAX, R8)
    a.jcc("a", "stream_direct")
    a.addr(RDI, output)
    a.add(RDI, RDX)
    a.raw("fc f3 a4")  # cld / rep movsb
    a.store(pending, RAX)
    a.mark("stream_zero")
    a.raw("31 c0")
    a.ret()

    # Flush the older prefix before a span that would cross the buffer.
    # The new span goes straight to stdout, even if it exceeds BUFFER.
    a.mark("stream_direct")
    a.push(RSI)
    a.push(RCX)
    a.call("flush")
    a.pop(RDX)
    a.pop(RCX)
    a.jmp("stream_send")
    a.mark("flush")
    a.load(RDX, pending)
    a.test(RDX)
    a.jcc("e", "stream_zero")
    a.addr(RCX, output)
    a.raw("31 c0")
    a.store(pending, RAX)
    a.mark("stream_send")
    a.imm(RAX, 1)
    a.jmp("sys_write")

    _decimal(a)
    _quote(a)
    _diagnostics(a)
    _read(a)
    for label, message in (("nested", "nested capture"), ("no_capture", "no active capture"),
                           ("capacity", "capture capacity"), ("control", "invalid text character"),
                           ("source", "expected text up to 1 MiB without NUL")):
        a.mark("stream_" + label)
        a.addr(RAX, a.literal("runtime: " + message + "\n"))
        a.jmp("panic")


def _decimal(a):
    # One sign and at most 19 digits. Unsigned division also handles the
    # magnitude 2^63 left by negating INT64_MIN. No permanent text ID.
    a.mark("stream_decimal")
    a.mov(RSI, RAX)
    a.addr(RDI, a.bss(24))
    a.raw("48 83 c7 18")  # add rdi,24
    a.mov(RCX, RDI)
    a.imm(R8, 10)
    a.test(RAX)
    a.jcc("ns", "stream_digit")
    a.raw("48 f7 d8")  # neg rax
    a.mark("stream_digit")
    a.raw("31 d2 49 f7 f0 80 c2 30")  # xor edx,edx / div r8 / add dl,'0'
    a.raw("48 ff cf 88 17")  # dec rdi / mov [rdi],dl
    a.test(RAX)
    a.jcc("ne", "stream_digit")
    a.test(RSI)
    a.jcc("ns", "stream_digits")
    a.raw("48 ff cf c6 07 2d")  # dec rdi / mov byte [rdi],'-'
    a.mark("stream_digits")
    a.sub(RCX, RDI)
    a.mov(RAX, RDI)
    a.ret()


def _quote(a):
    a.mark("rt_quote")
    a.call("ptr")
    a.push(RAX)
    a.addr(RAX, a.literal('"'))
    a.call("stream")
    a.pop(RSI)
    # Copy each run of plain bytes in one operation. The source is an
    # immutable interned string, so the scan can resume after any write.
    a.mark("stream_run")
    a.mov(RDX, RSI)
    a.mark("stream_scan")
    a.raw("8a 06 3c 20")  # mov al,[rsi] / cmp al,32
    a.jcc("b", "stream_escape")
    a.raw("3c 22")
    a.jcc("e", "stream_escape")
    a.raw("3c 5c")
    a.jcc("e", "stream_escape")
    a.raw("48 ff c6")
    a.jmp("stream_scan")
    a.mark("stream_escape")
    a.cmp(RSI, RDX)
    a.jcc("e", "stream_special")
    a.push(RSI)
    a.mov(RAX, RDX)
    a.mov(RCX, RSI)
    a.sub(RCX, RDX)
    a.call("stream_write")
    a.pop(RSI)
    a.mark("stream_special")
    a.raw("0f b6 06")  # movzx eax,byte [rsi]
    a.test(RAX)
    a.jcc("e", "stream_close")
    a.raw("48 ff c6")
    for ch, escaped in (('\r', '\\r'), ('\n', '\\n'), ('\t', '\\t'), ('"', '\\"'), ('\\', '\\\\')):
        skip = a.fresh()
        a.raw(f"3c {ord(ch):02x}")  # cmp al,ch
        a.jcc("ne", skip)
        a.addr(RAX, a.literal(escaped))
        a.jmp("stream_escaped")
        a.mark(skip)
    a.jmp("stream_control")
    a.mark("stream_escaped")
    a.push(RSI)
    a.imm(RCX, 2)
    a.call("stream_write")
    a.pop(RSI)
    a.jmp("stream_run")
    a.mark("stream_close")
    a.addr(RAX, a.literal('"'))
    a.jmp("stream")


def _diagnostics(a):
    a.mark("rt_warn")
    a.call("ptr")
    a.jmp("stream_stderr")
    a.mark("rt_warnNum")
    a.call("stream_decimal")
    a.jmp("stream_stderr")
    a.mark("stream_message")
    a.call("stream_length")
    a.mark("stream_stderr")
    a.mov(RDX, RCX)
    a.mov(RCX, RAX)
    a.imm(RAX, 2)
    a.jmp("sys_write")

    def message(text):
        a.addr(RAX, a.literal(text))
        a.call("stream_message")

    a.mark("rt_failAt")
    a.push(RDX)  # detail
    a.push(RCX)  # code
    a.test(RAX)
    a.jcc("e", "stream_detail")
    a.push(RAX)  # line
    a.load(RAX, "argc")
    a.imm(RCX, 2)
    a.cmp(RAX, RCX)
    a.jcc("le", "stream_input")
    a.load(RAX, "argv")
    a.raw("48 8b 40 10")  # mov rax,[rax+16]
    a.jmp("stream_path")
    a.mark("stream_input")
    a.addr(RAX, a.literal("input"))
    a.mark("stream_path")
    a.call("stream_message")
    message(":")
    a.pop(RAX)
    a.call("rt_warnNum")
    message(": ")
    a.mark("stream_detail")
    a.pop(RAX)
    a.call("rt_warn")
    message(" ")
    a.pop(RAX)
    a.call("rt_warn")
    a.addr(RAX, a.literal("\n"))
    a.mark("panic")
    a.call("stream_message")
    a.call("flush")
    a.imm(RAX, 1)
    a.jmp("sys_exit")


def _read(a):
    # Read an extra byte to distinguish an exact 1 MiB file from truncation.
    # Reject embedded NUL here to preserve read's diagnostic before intern.
    data = a.bss(SOURCE + 1)
    a.mark("rt_read")
    a.call("ptr")
    a.addr(RCX, data)
    a.imm(RDX, SOURCE + 1)
    a.call("sys_read")
    a.imm(RCX, SOURCE)
    a.cmp(RAX, RCX)
    a.jcc("a", "stream_source")
    a.mov(RDX, RAX)
    a.test(RAX)
    a.jcc("e", "stream_intern")
    a.mov(RCX, RAX)
    a.addr(RDI, data)
    a.raw("31 c0 fc f2 ae")  # xor eax,eax / cld / repne scasb
    a.jcc("e", "stream_source")
    a.mark("stream_intern")
    a.addr(RAX, data)
    a.mov(RCX, RDX)
    a.jmp("intern")
