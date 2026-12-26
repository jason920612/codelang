"""Emit the sequential runtime's immutable byte strings and their handles."""
from amd64 import RAX, RCX, RDX, RBX, RSI, RDI, R8, R9, R10, R11, R12
from amd64_io import Console

STR_COUNT = 65536
STR_BYTES = 4194304
STR_BUCKETS = 131071


def emit_pool(a):
    # BSS starts at zero. Handle 0 points to the first NUL. The tail
    # records the last NUL's offset (cl_used - 1), including for handle 0.
    pool = a.bss(STR_BYTES)
    records = a.bss(8 * STR_COUNT)  # two uint32 fields: offset and length
    buckets = a.bss(4 * STR_BUCKETS)
    last, tail = a.bss(), a.bss()

    # A valid handle yields both the address in RAX and length in RCX.
    # The byte and substring routines also rely on RSI and RDX surviving.
    a.mark("ptr")
    a.load(RCX, last)
    a.cmp(RAX, RCX)
    a.jcc("a", "pool_invalid")
    a.addr(R8, records)
    a.raw("41 8b 4c c0 04 41 8b 04 c0")  # ecx,eax = records[rax].len,off
    a.addr(R8, pool)
    a.add(RAX, R8)
    a.ret()

    a.mark("rt_len")
    a.call("ptr")
    a.mov(RAX, RCX)
    a.ret()

    a.mark("rt_byte")
    a.mov(RDX, RCX)
    a.call("ptr")
    a.cmp(RDX, RCX)
    a.jcc("ae", "pool_zero")
    a.raw("0f b6 04 10")  # movzx eax,byte [rax+rdx]
    a.ret()

    a.mark("rt_part")
    a.mov(RSI, RCX)
    a.call("ptr")
    a.cmp(RSI, RCX)
    a.jcc("a", "pool_bounds")
    a.sub(RCX, RSI)
    a.cmp(RDX, RCX)
    a.jcc("a", "pool_bounds")
    a.add(RAX, RSI)
    a.mov(RCX, RDX)
    a.jmp("intern")

    a.mark("rt_arg")
    a.load(RCX, "argc")
    a.cmp(RAX, RCX)
    a.jcc("ae", "pool_arg")
    a.load(RCX, "argv")
    a.raw("48 8b 04 c1")  # rax = argv[rax]
    a.mark("cstr")
    a.mov(RDI, RAX)
    a.mov(R8, RAX)
    a.imm(RCX, -1)
    a.raw("fc 31 c0 f2 ae")  # cld / xor eax,eax / repne scasb
    a.raw("48 f7 d1 48 ff c9")  # not rcx / dec rcx excludes NUL
    a.mov(RAX, R8)

    # R8 and R9 retain the original span during hashing and probing.
    a.mark("intern")
    a.test(RCX)
    a.jcc("e", "pool_zero")
    a.mov(R8, RAX)
    a.mov(R9, RCX)
    a.raw("fc 31 c0 31 d2")  # cld / hash = index = 0
    a.mark("pool_hash")
    a.raw("41 0f b6 0c 10")  # movzx ecx,byte [r8+rdx]
    a.test(RCX)
    a.jcc("e", "pool_nul")
    a.raw("6b c0 1f 01 c8 48 ff c2")  # eax = 31*eax+ecx modulo 2^32, ++rdx
    a.cmp(RDX, R9)
    a.jcc("b", "pool_hash")
    a.imm(RCX, STR_BUCKETS)
    a.raw("31 d2 f7 f1")  # unsigned div ecx, remainder in edx
    a.addr(R10, buckets)
    a.addr(R11, records)
    a.addr(RBX, pool)
    a.mark("pool_probe")
    a.raw("41 8b 04 92")  # eax = buckets[rdx]
    a.test(RAX)
    a.jcc("e", "pool_insert")
    a.raw("41 8b 4c c3 04")  # ecx = records[rax].len
    a.cmp(RCX, R9)
    a.jcc("ne", "pool_next")
    a.raw("41 8b 3c c3")  # edi = records[rax].off
    a.add(RDI, RBX)
    a.mov(RSI, R8)
    a.raw("f3 a6")  # repe cmpsb, nonempty strings
    a.jcc("e", "pool_found")
    a.mark("pool_next")
    a.raw("ff c2")
    a.imm(RCX, STR_BUCKETS)
    a.cmp(RDX, RCX)
    a.jcc("b", "pool_probe")
    a.raw("31 d2")
    a.jmp("pool_probe")

    # Full tables must still answer lookups. Check space only on a miss.
    a.mark("pool_insert")
    a.load(RAX, last)
    a.raw("48 ff c0")
    a.imm(RCX, STR_COUNT)
    a.cmp(RAX, RCX)
    a.jcc("ae", "pool_full")
    a.load(R12, tail)
    a.raw("49 ff c4")  # r12 = first unused byte
    a.imm(RCX, STR_BYTES)
    a.sub(RCX, R12)
    a.cmp(R9, RCX)
    a.jcc("ae", "pool_full")  # also reserve the terminator
    # A substring of an existing value ends before the append region.
    # Publish its handle only after the copy and terminating NUL.
    a.mov(RSI, R8)
    a.mov(RDI, RBX)
    a.add(RDI, R12)
    a.mov(RCX, R9)
    a.raw("f3 a4 c6 07 00")  # rep movsb / mov byte [rdi],0
    a.raw("45 89 24 c3 45 89 4c c3 04")  # records[rax] = {r12d,r9d}
    a.add(R12, R9)
    a.store(tail, R12)
    a.raw("41 89 04 92")  # buckets[rdx] = eax
    a.store(last, RAX)
    a.mark("pool_found")
    a.ret()
    a.mark("pool_zero")
    a.raw("31 c0")
    a.ret()

    a.mark("rt_number")
    a.call("ptr")
    a.mov(RSI, RAX)
    Console(a, False)._integer(label="pool_integer", bad="pool_number")
    _decode(a)
    for label, message in (
        ("pool_invalid", "invalid text"), ("pool_arg", "buffer bounds"),
        ("pool_bounds", "substring bounds"), ("pool_nul", "NUL in text"),
        ("pool_full", "text capacity"), ("pool_number", "integer range or syntax"),
        ("pool_literal", "invalid string literal"), ("pool_escape", "invalid escape"),
    ):
        a.mark(label)
        a.addr(RAX, a.literal(f"runtime: {message}\n"))
        a.jmp("panic")


def _decode(a):
    # The limit is on decoded bytes. A complete 4096-byte span needs no
    # extra NUL here because intern receives an explicit byte count.
    scratch = a.bss(4096)
    a.mark("rt_decode")
    a.call("ptr")
    a.mov(RSI, RAX)
    a.addr(RDI, scratch)
    a.raw("fc 31 c9")  # cld / xor ecx,ecx
    a.mark("pool_decode")
    a.raw("ac 84 c0")  # lodsb / test al,al
    a.jcc("e", "pool_decoded")
    a.raw("3c 20")  # raw control byte
    a.jcc("b", "pool_literal")
    a.raw("81 f9 00 10 00 00")  # cmp ecx,4096
    a.jcc("ae", "pool_literal")
    a.raw("3c 5c")  # backslash
    a.jcc("ne", "pool_put")
    a.raw("ac 3c 5c")
    a.jcc("e", "pool_put")
    a.raw("3c 22")  # double quote
    a.jcc("e", "pool_put")
    for letter, byte in (("n", 10), ("r", 13), ("t", 9)):
        skip = a.fresh()
        a.raw(f"3c {ord(letter):02x}")
        a.jcc("ne", skip)
        a.raw(f"b0 {byte:02x}")  # mov al,decoded
        a.jmp("pool_put")
        a.mark(skip)
    a.jmp("pool_escape")
    a.mark("pool_put")
    a.raw("aa ff c1")  # stosb / inc ecx
    a.jmp("pool_decode")
    a.mark("pool_decoded")
    a.addr(RAX, scratch)
    a.jmp("intern")
