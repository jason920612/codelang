"""Materialize Codelang's exact image updates, including at first bootstrap.

Only the pinned, strict image project supplies equations. No source parser,
general expression execution or application graph is used by this adapter.
"""
from functools import lru_cache
from hashlib import sha256
import json
import operator
from pathlib import Path
from struct import pack


COMPILER = Path(__file__).resolve().parents[1] / "compiler"
SOURCES = tuple(COMPILER / f for f in ("images.clproj", "image_layout.cl", "pe64.cl",
                                       "elf64.cl", "image_contracts.json"))
PROJECT, CONTRACTS = SOURCES[0], SOURCES[-1]
DIGEST = "bd607b2749b9df160c882f70a0a3a9f06963068d50aee4e715a48bd0e8ba79d6"
OPS = {"+": operator.add, "*": operator.mul, "/": operator.floordiv,
       "%": operator.mod, "==": operator.eq, ">": operator.gt}


def check_sources():
    sources = [path.read_bytes() for path in SOURCES]
    digest = sha256(b"".join(sha256(s).digest() for s in sources)).hexdigest()
    if digest != DIGEST:
        raise ValueError(f"AMD64 image sources differ from the reviewed contracts ({digest})")
    return sources[-1]


@lru_cache(maxsize=1)
def records():
    result = {}
    for rule in json.loads(check_sources())["contracts"]:
        if "updates" not in rule:  # proof-only lemmas
            continue
        output, *inputs = rule["inputs"]
        if (rule["unverified"] or "allows" in rule or rule["requires"] is not None
                or rule["ensures"] != ["==", "result", 0] or output[0] != "words"
                or output[1][0] != 0 or not 1 <= output[2][0] <= 16
                or any(len(p) != 2 or int(p[1][0]) < 0 for p in inputs)):
            raise ValueError("unexpected image record interface")
        updates = rule["updates"]
        if isinstance(updates[0], str):
            updates = [updates]
        for array, index, _ in updates:
            if array != "words" or type(index) is not int or not 0 <= index < output[2][0]:
                raise ValueError("invalid image record destination")
        result[rule["fn"]] = (output[2][0], output[1][1], inputs, updates)
    return result


def value(expr, env):
    # Inputs and constants are nonnegative. The only arithmetic operations
    # preserve that property, so floor division equals truncation here.
    if type(expr) is int:
        if expr < 0:
            raise ValueError("expected a nonnegative image constant")
        return expr
    if isinstance(expr, str):
        return env[expr]
    if expr[0] == "?:":
        return value(expr[2] if value(expr[1], env) else expr[3], env)
    op, left, right = expr
    return OPS[op](value(left, env), value(right, env))


def words(name, *args):
    size, upper, inputs, updates = records()[name]
    if len(inputs) != len(args):
        raise ValueError(f"wrong argument count for {name}")
    env = {}
    for (key, bounds), arg in zip(inputs, args):
        if type(arg) is not int or not int(bounds[0]) <= arg <= int(bounds[1]):
            raise ValueError(f"{name}: {key} outside its declared range")
        env[key] = arg
    out = [0] * size
    for _, index, expr in updates:
        word = value(expr, env)
        if not 0 <= word <= upper:
            raise ValueError(f"{name}: field outside its declared range")
        out[index] = word
    return out


def record(name, *args):
    fields = words(name, *args)
    return pack(f"<{len(fields)}I", *fields)


def data_address(code_size, windows):
    high, low = divmod(code_size, 1 << 32)
    offset, = words("dataPage", low, int(windows))
    return (high << 32) + offset
