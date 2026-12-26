"""One bounded, local AMD64 object pack per output. No proofs live here.

The checksum detects damage, not provenance. As with the C backend, use
a trusted build directory. Never load Python objects from a cache file.
"""
import hashlib
import json
import os
from struct import Struct
import zlib

from amd64 import Fragment

MAGIC = b"CLAMD64\x01"
# The common case checks this fixed header and both digests without
# inflating the relocation tables. Layout follows the file checksum.
HEADER = Struct("<32s32s32sII")  # tools, recipe, executable, exe size, JSON size
OVERHEAD = len(MAGIC) + 32 + HEADER.size


def encode(value):
    return json.dumps(value, ensure_ascii=True, separators=(",", ":")).encode("ascii")


def digest(value):
    return hashlib.sha256(value).digest()


def keys(functions):
    # The emitter addresses parameters by position and copies string
    # results on return. No callee body is inlined. clc separately checks
    # the full contracts and all proof dependencies on every invocation.
    abi = {f["intent"]: (name, f["inputs"], f["output"]) for name, f in functions.items()}
    return {
        name: digest(encode([name, f.get("arithmetic"), f["inputs"], f.get("nodes"), f.get("body"),
                             [abi[dep] for dep in f["uses"]]])).hex()
        for name, f in functions.items()
    }


class NativeCache:
    def __init__(self, path, output, target, sources, limit, clean):
        self.path, self.output, self.limit = path, output, limit
        self.clean = clean
        self.stamp = digest(target.encode("ascii") + b"".join(digest(s.read_bytes()) for s in sources))
        self.fragments = {}
        self.reused = 0
        self.unchanged = False
        self.previous = None

    def select(self, functions, entry, raw, buffers):
        """Called only after fresh graph checking and reachability analysis."""
        self.keys = keys(functions)
        if raw:
            layout = {name: ["array", width] for name, width in buffers.items()}
            layout.update({name: ["raw", len(p["args"])] for name, p in raw.items()})
            layout.update({name: ["checked", f["inputs"], f["output"]] for name, f in functions.items()})
            for name, p in raw.items():
                deps = [layout.get(edge, "builtin") for edge in p["uses"]]
                self.keys[name] = digest(encode(["procedure", p, deps])).hex()
            # The entry also emits all boundaries used by raw code. A
            # changed contract must relink even if its body is identical.
            boundaries = [[name, f["requires"], f["output"], f.get("updates")]
                          for name, f in functions.items()]
            extra = ["procedures", list(buffers.items()), boundaries]
        else:
            root = functions[entry]
            extra = ["checked", root["output"], root["requires"], root.get("updates")]
        self.recipe = digest(encode([list(self.keys.items()), entry, extra]))
        if self.clean or not self.path.is_file():
            return
        try:
            self.load()
        except (OSError, ValueError, TypeError, IndexError, KeyError, RecursionError, zlib.error):
            self.fragments.clear()
            self.previous = None
        self.reused = len(self.keys) if self.unchanged else len(self.fragments)

    def load(self):
        with self.path.open("rb") as stream:
            size = os.fstat(stream.fileno()).st_size
            if not OVERHEAD < size <= self.limit or stream.read(len(MAGIC)) != MAGIC:
                return
            checksum = stream.read(32)
            data = stream.read(size - len(MAGIC) - 32)
        if len(data) + len(MAGIC) + 32 != size or digest(data) != checksum:
            return
        stamp, recipe, exe, size, end = HEADER.unpack_from(data)
        if stamp != self.stamp:
            return
        output = self.output
        if (recipe == self.recipe and output.is_file() and output.stat().st_size == size
                and (os.name == "nt" or os.access(output, os.X_OK)) and digest(output.read_bytes()) == exe):
            self.unchanged = True
            return

        # The stored and expanded forms must each fit the same budget.
        stream = zlib.decompressobj()
        data = stream.decompress(data[HEADER.size:], self.limit - OVERHEAD + 1)
        if (not stream.eof or stream.unused_data or len(data) + OVERHEAD > self.limit
                or not 0 < end < len(data)):
            return
        units = json.loads(data[:end])
        if not isinstance(units, dict):
            return
        # Bodies follow the table contiguously in the previous build's
        # order. Reuse is by name and key, never by the old byte position.
        for name, row in units.items():
            key, size, space, literals, refs = row
            if type(size) is not int or not 0 < size <= len(data) - end:
                raise ValueError("invalid native object extent")
            if name in self.keys and key == self.keys[name]:
                self.fragments[name] = Fragment(data[end:end+size], space, literals, refs)
            end += size
        if end != len(data):
            raise ValueError("unexpected native object data")
        self.previous = checksum

    def serialize(self, image):
        """Return a replacement only when the latest object set changed."""
        units = {}
        code = bytearray()
        for name, key in self.keys.items():
            f = self.fragments[name]
            units[name] = (key, len(f.code), f.space, f.literals, f.refs)
            code.extend(f.code)
        table = encode(units)
        if OVERHEAD + len(table) + len(code) > self.limit:
            return None
        payload = zlib.compress(table + code, level=1)
        if OVERHEAD + len(payload) > self.limit:
            return None
        data = HEADER.pack(self.stamp, self.recipe, digest(image), len(image), len(table)) + payload
        checksum = digest(data)
        if checksum == self.previous:
            return None
        return MAGIC + checksum + data
