"""Decode the assembler's integer and control instructions from both final images."""
from itertools import product
from pathlib import Path
from struct import unpack_from
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import amd64
import elf64
import pe64


REGS = "RAX RCX RDX RBX RSP RBP RSI RDI R8 R9 R10 R11 R12 R13 R14 R15".split()
CONDITIONS = "o - b ae e ne be a s ns - - l ge le g".split()
REGISTER = {0x89: "mov", 0x01: "add", 0x29: "sub", 0x39: "cmp", 0x85: "test"}
MEMORY = {0x8D: "addr", 0x8B: "load", 0x89: "store"}


def sections(image):
    """Read virtual addresses and file extents without the encoder's layout helpers."""
    if image[:2] == b"MZ":
        pe, = unpack_from("<I", image, 60)
        count, size = unpack_from("<H12xH", image, pe + 6)
        entry, = unpack_from("<I", image, pe + 40)
        for i in range(count):
            name, extent, va, length, offset = unpack_from("<8sIIII", image, pe + 24 + size + 40*i)
            if name.rstrip(b"\0") in (b".text", b".data"):
                yield va == entry, va, extent, image[offset:offset + min(length, extent)]
    else:
        assert image[:6] == b"\x7fELF\x02\x01"
        entry, table, size, count = unpack_from("<QQ14xHH", image, 24)
        for i in range(count):
            kind, flags, offset, va, length, extent = unpack_from("<IIQQ8xQQ", image, table + i*size)
            if kind == 1 and flags & 3:
                yield va == entry, va, extent, image[offset:offset + length]


def decode(code, base):
    """Consume one instruction at a time, including the full signed immediate or disp32."""
    pos = 0

    def take(width=1, signed=False):
        nonlocal pos
        pos += width
        assert pos <= len(code)
        return int.from_bytes(code[pos-width:pos], "little", signed=signed)

    def target():
        delta = take(4, signed=True)
        return base + pos + delta

    while pos < len(code):
        op = take()
        if op == 0xC3:
            yield ("ret",)
        elif op in (0xE8, 0xE9):
            yield ("call" if op == 0xE8 else "jmp", target())
        elif op == 0x0F:
            group, cc = divmod(take(), 16)
            if group == 8:
                yield ("jcc", CONDITIONS[cc], target())
            else:
                suffix = take(), take(), take(), take()
                assert group == 9 and suffix == (0xC0, 0x0F, 0xB6, 0xC0)  # SETcc AL then MOVZX EAX,AL
                yield ("boolean", CONDITIONS[cc])
        else:
            rex = 0
            if op >> 4 == 4:
                rex, op = op, take()
            high_reg = 8 if rex & 4 else 0
            high_rm = 8 if rex & 1 else 0
            group, low = divmod(op, 8)
            if 0x50 <= op <= 0x5F:
                assert rex in (0, 0x41)
                yield ("push" if group == 10 else "pop", high_rm + low)
                continue
            assert rex & 8 and not rex & 2  # W=1, X=0
            if 0xB8 <= op <= 0xBF:
                value = take(8, signed=True)
                assert not high_reg and not -(2**31) <= value < 2**31
                yield ("imm", high_rm + low, value)
                continue
            mode, rest = divmod(take(), 64)
            reg, rm = divmod(rest, 8)
            reg += high_reg
            rm += high_rm
            if mode == 0:
                assert rm == 5  # RIP relative, no base extension
                address = target()
                yield ("store", address, reg) if op == 0x89 else (MEMORY[op], reg, address)
            elif op == 0xC7:
                assert mode == 3 and reg == 0
                yield ("imm", rm, take(4, signed=True))
            else:
                assert mode == 3
                if op == 0x85:
                    assert rm == reg
                    yield ("test", rm)
                else:
                    yield (REGISTER[op], rm, reg)


def check(backend):
    assembler = amd64.Assembler(backend)
    expected = []

    def emit(op, *args):
        getattr(assembler, op)(*args)
        expected.append((op, *args))

    def branches(label):
        emit("call", label)
        emit("jmp", label)
        for cc in amd64.CC:
            emit("jcc", cc, label)
            emit("boolean", cc)

    first, last = assembler.fresh(), assembler.fresh()
    assembler.literal("")
    text = assembler.literal("é")
    x, y = assembler.bss(3), assembler.bss(9)
    assembler.mark(first)
    branches(last)
    for op, dst, src in product(("mov", "add", "sub", "cmp"), range(16), range(16)):
        emit(op, dst, src)
    for reg in range(16):
        for op in ("test", "push", "pop"):
            emit(op, reg)
        for n in (-2**63, -2**31-1, -2**31, -1, 0, 1, 2**31-1, 2**31, 0x0102030405060708, 2**63-1):
            emit("imm", reg, n)
        emit("addr", reg, text)
        emit("load", reg, x)
        emit("store", y, reg)
    branches(first)
    assembler.mark(last)
    emit("ret")
    (start, base, size, code), (other, data, extent, raw) = sections(assembler.finish())
    assert start and not other and len(code) == size and code == assembler.code
    assert data >= base + size and extent == 32 and raw[:8] == b"\0\xc3\xa9" + bytes(5)
    # Two literals padded to eight bytes, then 3 and 9 bytes of aligned BSS.
    locations = {first: base, last: base + size - 1, text: data + 1, x: data + 8, y: data + 16}
    assert len(locations) == 5
    actual = list(decode(code, base))
    assert len(actual) == len(expected)
    for i, (got, operands) in enumerate(zip(actual, expected)):
        want = tuple(locations.get(item, item) for item in operands)
        assert got == want, (backend.__name__, i, got, want)
    return len(actual)


def check_rejections():
    assembler = amd64.Assembler(elf64)

    def reject(op, *args):
        try:
            getattr(assembler, op)(*args)
        except ValueError:
            return
        raise AssertionError((op, args))

    for n in (-2**63-1, 2**63):
        reject("imm", 0, n)
    for reg in (-1, 16):
        for op in ("mov", "add", "sub", "cmp"):
            reject(op, reg, 0)
            reject(op, 0, reg)
        for op in ("test", "push", "pop"):
            reject(op, reg)
        for op in ("load", "addr"):
            reject(op, reg, "target")
        reject("store", "target", reg)
        reject("imm", reg, 0)
        reject("imm", reg, 2**31)


if __name__ == "__main__":
    assert [getattr(amd64, name) for name in REGS] == list(range(16))
    assert set(amd64.CC) == set(CONDITIONS) - {"-"}
    total = sum(check(backend) for backend in (pe64, elf64))
    check_rejections()
    print(f"decoded {total} assembler operations across PE32+ and ELF64")
