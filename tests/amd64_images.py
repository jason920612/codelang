"""Decode PE32+ and ELF64 layouts and compare complete images to Codelang 1.241."""
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
from struct import pack, unpack_from
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import amd64_images as layout
import elf64
import pe64


# Recorded from 6ce33d0. Each digest covers the length and every byte of
# each image in order, including imports, padding and the maximum BSS case.
EXPECTED = {
    pe64: "ec8f53bb20b919e4cb51517b9bf0fee25407ba63924d98ee65a2d00c61969238",
    pe64.PROCEDURES: "9acf5ec73a476163c2a7d22d35edf0e4ed972cca013452b807e3c444d66ba7e0",
    elf64: "fa808f9b63e35928f60b274def6bb036dc7e27c2954d32f53068d61217e38823",
}
CASES = (
    (1, 0, 0), (1, 0, 1), (1, 1, 0),
    (511, 511, 0), (512, 512, 1), (513, 513, 511),
    (4095, 0, 4095), (4096, 0, 0), (4097, 0, 4097),
    (8191, 4095, 1), (8192, 4096, 0), (8193, 4097, 4096),
)


def aligned(value, end, unit):
    return value % unit == 0 and end <= value < end + unit


def check_pe(backend, image, code, data, bss):
    assert image[:2] == b"MZ"
    pe, = unpack_from("<I", image, 60)
    magic, machine, count, size = unpack_from("<4sHH12xH", image, pe)
    assert (magic, machine, count) == (b"PE\0\0", 0x8664, 3 if data or bss else 2)
    opt = pe + 24
    kind, code_bytes, init_bytes, zero, entry = unpack_from("<H2x4I", image, opt)
    assert (kind, zero, entry) == (0x20B, bss, 8192)
    assert unpack_from("<II", image, opt + 32) == (4096, 512)
    total, headers = unpack_from("<II", image, opt + 56)
    assert aligned(headers, opt + size + 40*count, 512)
    file_end = memory_end = headers
    for i in range(count):
        name, extent, address, length, offset, flags = unpack_from("<8s4I12xI", image, opt + size + 40*i)
        assert name.rstrip(b"\0") == (b".idata", b".text", b".data")[i]
        assert aligned(address, memory_end, 4096) and offset == (file_end if length else 0)
        assert (flags >> 29) == (2, 3, 6)[i]  # R, RX, RW
        used = extent if i != 2 else len(data)
        assert aligned(length, used, 512)
        assert image[offset+used:offset+length] == bytes(length-used)
        if i == 0:
            imports = image[offset:offset+used]
            iat, span = unpack_from("<II", image, opt + 112 + 12*8)
            assert iat == address and span % 8 == 0 and span <= extent
            names = {}
            for pos in range(0, span, 8):
                hint, = unpack_from("<Q", imports, pos)
                if hint:
                    start = hint - iat + 2
                    assert 2 <= start < extent
                    names[imports[start:imports.index(0, start)].decode("ascii")] = iat + pos
            assert names == backend.IAT
        elif i == 1:
            assert entry == address and code_bytes == length and image[offset:offset+extent] == code
        else:
            assert address == backend.data_rva(len(code)) and extent == len(data) + bss
            assert image[offset:offset+used] == data
        file_end += length
        memory_end = address + extent
    assert aligned(total, memory_end, 4096) and total < 2**31
    assert file_end == len(image) == headers + code_bytes + init_bytes


def check_elf(image, code, data, bss):
    assert image[:7] == b"\x7fELF\x02\x01\x01"
    kind, machine, entry, table, size, count = unpack_from("<HH4xQQ14xHH", image, 16)
    assert (kind, machine, entry, table, size, count) == (3, 62, 4096, 64, 56, 4 if data or bss else 3)
    rows = [unpack_from("<II6Q", image, table + size*i) for i in range(count)]
    end = table + size*count
    assert rows[0] == (1, 4, 0, 0, 0, end, end, 4096)
    assert rows[1] == (1, 5, entry, entry, entry, len(code), len(code), 4096)
    assert rows[-1] == (0x6474E551, 6, 0, 0, 0, 0, 0, 16)  # non-executable stack
    end = entry + len(code)
    assert image[entry:end] == code
    if data or bss:
        base = rows[2][3]
        assert aligned(base, end, 4096) and base == elf64.data_rva(len(code))
        assert rows[2] == (1, 6, base, base, base, len(data), len(data) + bss, 4096)
        assert image[end:base] == bytes(base-end) and image[base:] == data
    else:
        assert len(image) == end


def reject(fn, *args, **kwargs):
    try:
        fn(*args, **kwargs)
    except ValueError:
        return
    raise AssertionError((fn, args, kwargs))


def check(backend):
    # With one code byte the PE image ends on a page below 2^31. ELF
    # counts the exact writable extent and requires its end below 2^64.
    limit = 2**64 - 8193 if backend is elf64 else 2**31 - 16384
    digest = sha256()
    pattern = bytes(range(256)) * 34
    for n, m, bss in (*CASES, (1, 1, limit-1)):
        code, data = pattern[19:19+n], pattern[113:113+m]
        image = backend.make_executable(code, data, bss_size=bss)
        if backend is elf64:
            check_elf(image, code, data, bss)
        else:
            check_pe(backend, image, code, data, bss)
        digest.update(pack("<Q", len(image)))
        digest.update(image)
    assert digest.hexdigest() == EXPECTED[backend], (backend, digest.hexdigest())
    reject(backend.data_rva, -1)
    reject(backend.make_executable, b"")
    reject(backend.make_executable, b"x", bss_size=-1)
    reject(backend.make_executable, b"x", b"y", bss_size=limit)
    if backend is elf64:
        assert backend.data_rva(0) == 4096
        assert backend.data_rva(2**64 - 8192) == 2**64 - 4096
        reject(backend.data_rva, 2**64 - 8191)
    else:
        reject(backend.data_rva, 0)


def check_producers(clc):
    """Compare the linked header equations to both implementations of the checked procedures."""
    from native import compile_graph

    def run(*cmd):
        return subprocess.check_output(cmd, cwd=ROOT, env=dict(os.environ, PATH=""), timeout=30)

    flags = ["--strict", "--require-contracts", layout.CONTRACTS]
    graph = json.loads(run(clc, "graph", layout.PROJECT, *flags))
    definitions = {f["fn"]: f for f in graph["functions"] if "updates" in f}
    assert definitions.keys() == layout.records().keys()
    host = {"win32": "windows-amd64", "linux": "linux-amd64"}.get(sys.platform)
    local = host and platform.machine().lower() in ("x86_64", "amd64")
    extra = {
        "peSection": [(1, 4096, 8192, 4096, 1024), (2, 9, 12288, 0, 1536)],
        "peLayout": [(513, 4097, 511, 512, 16384)],
        "dataPage": [(n, w) for n in (4095, 4096, 4097) for w in (0, 1)],
        "elfData": [(0, 1, 2**32, 4096, 2**31)],
    }
    (ROOT / "build").mkdir(exist_ok=True)
    cases = 0
    with tempfile.TemporaryDirectory(dir=ROOT / "build", prefix="image-records-") as folder:
        exe = Path(folder) / "record.exe"
        for name, fn in definitions.items():
            if local:
                exe.write_bytes(compile_graph(graph, name, host))
                exe.chmod(0o755)
            out, *params = fn["inputs"]
            args = [tuple(int(p[1][i]) for p in params) for i in range(2)]
            for values in dict.fromkeys(args + extra.get(name, [])):
                argv = ["0"] * out[2][0] + list(map(str, values))
                expected = [0, *layout.words(name, *values)]
                result = run(clc, "run", layout.PROJECT, name, *argv, *flags)
                assert list(map(int, result.split())) == expected, (name, values)
                if local:
                    assert list(map(int, run(exe, *argv).split())) == expected, (name, values)
                cases += 1
    print(f"{len(definitions)} record producers agree on {cases} cases, native={bool(local)}")


if __name__ == "__main__":
    for backend in EXPECTED:
        check(backend)
    print(f"{len(EXPECTED)*(len(CASES)+1)} AMD64 images match Codelang 1.241")
    if len(sys.argv) > 1:
        check_producers(Path(sys.argv[1]).resolve())
