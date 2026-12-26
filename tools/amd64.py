"""Small AMD64 encoder and linker for position-independent functions."""
from typing import NamedTuple
from struct import pack, pack_into

RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13, R14, R15 = range(16)
CC = dict(o=0, b=2, ae=3, e=4, ne=5, be=6, a=7, s=8, ns=9, l=12, ge=13, le=14, g=15)


class Fragment(NamedTuple):
    code: bytes
    space: int
    literals: list
    refs: list


class Assembler:
    def __init__(self, image):
        self.image = image
        self.code = bytearray()
        self.data = bytearray()
        self.zero = 0
        self.labels = {}
        self.literals = {}
        self.fixups = []

    def fresh(self):
        return object()

    def mark(self, label):
        if label in self.labels:
            raise ValueError("duplicate code label")
        self.labels[label] = self.image.TEXT_RVA + len(self.code)

    def bss(self, size=8):
        if size < 1 or self.zero + size >= 1 << 31:
            raise ValueError("native static storage exceeds RIP-relative range")
        offset = self.zero
        self.zero += (size + 7) & -8
        return ("bss", offset)

    def literal(self, value):
        if value not in self.literals:
            # A Codelang string may include isolated non-UTF-8 bytes.
            raw = value.encode("utf-8", "surrogateescape")
            if b"\0" in raw or len(raw) > 4096:
                raise ValueError("invalid string literal")
            self.literals[value] = ("data", len(self.data))
            self.data.extend(raw + b"\0")
        return self.literals[value]

    def raw(self, digits):
        self.code.extend(bytes.fromhex(digits))

    def relative(self, target):
        self.fixups.append((len(self.code), target))
        self.code.extend(bytes(4))

    def _patch(self, pos, address):
        displacement = address - (self.image.TEXT_RVA + pos + 4)
        if not -(1 << 31) <= displacement < 1 << 31:
            raise ValueError("native image exceeds RIP-relative range")
        pack_into("<i", self.code, pos, displacement)

    def fragment(self):
        # Only jumps within this function keep their displacements when
        # the function moves. Everything else needs a symbolic reference.
        refs = []
        for pos, target in self.fixups:
            if target in self.labels:
                self._patch(pos, self.labels[target])
            else:
                refs.append((pos, target))
        return Fragment(bytes(self.code), self.zero, list(self.literals), refs)

    def append(self, fragment):
        start = len(self.code)
        self.code.extend(fragment.code)
        if type(fragment.space) is not int or fragment.space < 0 or fragment.space % 8:
            raise ValueError("invalid native frame size")
        base = self.zero
        if fragment.space:
            self.bss(fragment.space)
        # Intern into this image in original first-use order. Even a
        # shared literal must be recoverable after another unit disappears.
        literals = {}
        offset = 0
        for value in fragment.literals:
            literals[offset] = self.literal(value)
            offset += len(value.encode("utf-8", "surrogateescape")) + 1
        end = 0
        for pos, target in fragment.refs:
            if (type(pos) is not int or pos < end or
                    fragment.code[pos:pos+4] != bytes(4)):
                raise ValueError("invalid native relocation")
            end = pos + 4
            if not isinstance(target, str):
                kind, offset = target
                if kind == "data":
                    target = literals[offset]
                elif kind == "bss" and 0 <= offset < fragment.space and offset % 8 == 0:
                    target = ("bss", base + offset)
                else:
                    raise ValueError("invalid native storage reference")
            self.fixups.append((start + pos, target))

    def finish(self):
        self.data.extend(bytes(-len(self.data) % 8))
        data = self.image.data_rva(len(self.code))
        bases = {"data": data, "bss": data + len(self.data), "iat": 0}
        for pos, target in self.fixups:
            address = self.labels.get(target, target)
            if isinstance(address, tuple):
                address = bases[address[0]] + address[1]
            if not isinstance(address, int):
                raise ValueError(f"unresolved code reference {target}")
            self._patch(pos, address)
        return self.image.make_executable(bytes(self.code), bytes(self.data), bss_size=self.zero)

    def call(self, label):
        self.code.append(0xE8)
        self.relative(label)

    def api(self, name):
        self.raw("ff 15")
        self.relative(("iat", self.image.IAT[name]))

    def jmp(self, label):
        self.code.append(0xE9)
        self.relative(label)

    def jcc(self, cc, label):
        self.code.extend((0x0F, 0x80 + CC[cc]))
        self.relative(label)

    def boolean(self, cc):
        self.code.extend((0x0F, 0x90 + CC[cc], 0xC0))  # SETcc AL
        self.raw("0f b6 c0")  # movzx eax, al

    def ret(self):
        self.code.append(0xC3)

    def _rip(self, opcode, reg, label):
        self.code.extend((0x48 | (reg >> 3) << 2, opcode, 5 | (reg & 7) << 3))
        self.relative(label)

    def addr(self, reg, label):
        self._rip(0x8D, reg, label)

    def load(self, reg, label):
        self._rip(0x8B, reg, label)

    def store(self, label, reg):
        self._rip(0x89, reg, label)

    def _rr(self, opcode, dst, src):
        # REX.W, R = high bit of src, B = high bit of dst.
        self.code.extend((0x48 | (src >> 3) << 2 | dst >> 3, opcode,
                          0xC0 | (src & 7) << 3 | (dst & 7)))

    def mov(self, dst, src):
        self._rr(0x89, dst, src)

    def add(self, dst, src):
        self._rr(0x01, dst, src)

    def sub(self, dst, src):
        self._rr(0x29, dst, src)

    def cmp(self, left, right):
        self._rr(0x39, left, right)

    def test(self, reg):
        self._rr(0x85, reg, reg)

    def imm(self, reg, num):
        if not -(1 << 63) <= num < 1 << 63:
            raise ValueError("integer outside AMD64 signed range")
        if -(1 << 31) <= num < 1 << 31:
            self.code.extend((0x48 | reg >> 3, 0xC7, 0xC0 | (reg & 7)))
            self.code.extend(pack("<i", num))
        else:
            self.code.extend((0x48 | reg >> 3, 0xB8 | (reg & 7)))
            self.code.extend(pack("<q", num))

    def push(self, reg):
        if reg >= 8:
            self.code.append(0x41)
        self.code.append(0x50 | (reg & 7))

    def pop(self, reg):
        if reg >= 8:
            self.code.append(0x41)
        self.code.append(0x58 | (reg & 7))
