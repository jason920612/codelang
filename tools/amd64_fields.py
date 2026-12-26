"""Fixed AMD64 operand fields derived from the strict Codelang backend."""
from hashlib import sha256
import json
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / "compiler/amd64.clproj"
SOURCES = (PROJECT, ROOT / "compiler/amd64.cl", ROOT / "compiler/amd64_contracts.json")
SEED = ROOT / "bootstrap/amd64.json"
# Digest of the reviewed field bytes only. Changes to source spelling
# do not change the machine instruction format.
FIELD_DIGEST = "ddeaea6f40e5ab23ae5faa82819250710b4be226b373990baafabaed7bc56ee8"


class Register(NamedTuple):
    rip_rex: int
    rip_modrm: int
    mov_rex: int
    mov_modrm: int
    mov_opcode: int
    push: int
    pop: int


def source_id():
    return sha256(b"".join(sha256(path.read_bytes()).digest() for path in SOURCES)).hexdigest()


class Fields:
    def __init__(self, pairs, registers, conditions, prefixes):
        if (len(pairs), len(registers), len(conditions), len(prefixes)) != (512, 112, 32, 16):
            raise ValueError("incomplete AMD64 field table")
        if sha256(pairs + registers + conditions + prefixes).hexdigest() != FIELD_DIGEST:
            raise ValueError("AMD64 fields differ from the reviewed encoding")
        self.pairs = tuple(pairs[i:i+2] for i in range(0, 512, 2))
        self.registers = tuple(Register(*registers[i:i+7]) for i in range(0, 112, 7))
        self.conditions = tuple(conditions[i:i+2] for i in range(0, 32, 2))
        self.prefixes = prefixes

    def snapshot(self):
        data = dict(source=source_id(), pairs=b"".join(self.pairs).hex(),
                    registers=b"".join(map(bytes, self.registers)).hex(),
                    conditions=b"".join(self.conditions).hex(), prefixes=self.prefixes.hex())
        return (json.dumps(data, indent=2) + "\n").encode("ascii")


def load_fields():
    try:
        raw = SEED.read_bytes()
        data = json.loads(raw)
        fields = Fields(*(bytes.fromhex(data[k]) for k in ("pairs", "registers", "conditions", "prefixes")))
        if raw == fields.snapshot():
            return fields
    except (KeyError, TypeError, ValueError, OSError):
        pass
    raise ValueError("missing, invalid or stale AMD64 fields, run tools/bootstrap_amd64.py --refresh")
