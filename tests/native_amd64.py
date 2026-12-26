"""Check direct AMD64 builds without a C toolchain on the search path."""
import argparse
import os
from pathlib import Path
import platform
import struct
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples"
HOST = {"win32": "windows-amd64", "linux": "linux-amd64"}.get(sys.platform)


def check_image(image, target):
    # Check that the entry is in a file-backed executable section, even
    # when this host cannot run the target.
    if target == "windows-amd64":
        assert image[:2] == b"MZ"
        pe, = struct.unpack_from("<I", image, 60)
        magic, machine, count = struct.unpack_from("<4sHH", image, pe)
        size, flags, kind = struct.unpack_from("<HHH", image, pe + 20)
        assert (magic, machine, kind) == (b"PE\0\0", 0x8664, 0x20B)
        assert flags & 2 and not flags & 0x2000
        entry, = struct.unpack_from("<I", image, pe + 40)
        for i in range(count):
            start, length, offset, flags = struct.unpack_from("<III12xI", image, pe + 24 + size + 40*i + 12)
            if flags & 0x20000000 and start <= entry < start + length and offset + length <= len(image):
                return
    else:
        assert image[:7] == b"\x7fELF\x02\x01\x01"
        kind, machine, entry, table = struct.unpack_from("<HH4xQQ", image, 16)
        assert kind in (2, 3) and machine == 62
        size, count = struct.unpack_from("<HH", image, 54)
        for i in range(count):
            kind, flags, offset, start, length = struct.unpack_from("<IIQQ8xQ", image, table + size*i)
            if kind == 1 and flags & 1 and start <= entry < start + length and offset + length <= len(image):
                return
    raise AssertionError(f"{target} entry {entry:#x} outside executable code")


def check(work, clc, target):
    exe = work / "native program.exe"
    driver = [Path(sys.executable).absolute(), "-B", ROOT / "tools/build.py"]
    options = ["--clc", clc, "--target", target, "-o", exe]
    local = target == HOST and platform.machine().lower() in ("x86_64", "amd64")
    cache, pack = (Path(str(exe) + suffix) for suffix in (".clcache", ".clpack"))

    def run(*args, status=0):
        p = subprocess.run(args, cwd=work, env=dict(os.environ, PATH=""), capture_output=True, timeout=20)
        assert (p.returncode == status if status is not None else p.returncode in (1, 2)), (args, p)
        return p

    def counts(result, compiled, reused, linked):
        stats = f"compiled={compiled} reused={reused} linked={linked}".encode()
        assert stats in result.stderr and (linked or b"unchanged" in result.stderr), result
        assert 0 < pack.stat().st_size <= 8 * 1024 * 1024
        assert not list(work.glob(".clbuild-*"))

    def program(source, entry, valid, invalid=(), flags=("--strict",), stats=None):
        result = run(*driver, source, entry, *options, *flags)
        if stats:
            counts(result, *stats)
        check_image(exe.read_bytes(), target)
        if not local:
            return
        for args, answer in valid:
            words = list(map(str, args))
            expected = (str(answer) + "\n").encode()
            reference = run(clc, "run", source, entry, *words, "--", *flags)
            assert reference.stdout.replace(b"\r\n", b"\n") == expected, reference
            actual = run(exe, *words)
            assert actual.stdout == expected, (entry, actual)
        for args in invalid:
            actual = run(exe, *map(str, args), status=2)
            assert not actual.stdout, (entry, actual)

    # Forward lets, conditional calls and both reviewed baselines.
    source = EXAMPLES / "checkout.cl"
    flags = ["--strict"]
    for kind in ("contracts", "effects"):
        lock = work / (kind + ".json")
        lock.write_bytes(run(clc, kind, source).stdout)
        flags += ["--require-" + kind, lock]
    inputs = set(work.iterdir())
    program(source, "checkout", [(("+009", "001"), 8), ((2, 5), 0)],
            [(101, 0), ("", 0), ("3x", 0), (1,), (1, 2, 3)], flags, stats=(2, 0, 1))
    saved = exe.read_bytes()
    stamp = exe.stat().st_mtime_ns
    pack_stamp = pack.stat().st_mtime_ns
    again = ["--clc", clc, "-o", exe] if local else options
    result = run(*driver, source, "checkout", *again, *flags)
    counts(result, 0, 2, 0)
    assert exe.stat().st_mtime_ns == stamp and exe.read_bytes() == saved
    assert pack.stat().st_mtime_ns == pack_stamp
    assert set(work.iterdir()) - inputs <= {exe, pack, cache} and (os.name == "nt" or not cache.exists())
    proof = cache.read_bytes() if cache.exists() else None
    objects = pack.read_bytes()

    def reject(src, entry, *extra, reason=b""):
        p = run(*driver, src, entry, *options, *extra, status=None)
        assert reason in p.stderr and b"Traceback" not in p.stderr and exe.read_bytes() == saved, p
        assert pack.read_bytes() == objects
        assert (cache.read_bytes() if cache.exists() else None) == proof

    for kind in ("contracts", "effects"):
        wrong = work / "other.json"
        wrong.write_bytes(run(clc, kind, EXAMPLES / "budget.cl").stdout)
        reject(source, "checkout", "--require-" + kind, wrong, reason=(kind[:-1] + "-mismatch").encode())
    reject(EXAMPLES / "wrong.cl", "absolute", reason=b"postcondition")
    reject(source, "missing")
    sample = work / "sample.cl"
    sample.write_text(source.read_text().replace("[price, saved, sub]", "[price, saved]"))
    reject(sample, "checkout", reason=b"missing-dependency")
    sample.write_text("""intent Skip() -> 0..1 { uses []; ensures result == 1; }
unverified fn skip implements Skip { return [] = 0; }
intent Client() -> 0..0 { uses [Skip]; ensures result == 0; }
fn client implements Client { let v [skip] = skip(); return [v] = v-v; }
""")
    run(clc, "graph", sample)
    reject(sample, "skip")
    reject(sample, "client")
    sample.write_text("unverified proc other() uses [] { [] return 0; }")
    reject(sample, "other")
    sample.write_text("intent Any() -> 0..1 { uses []; allows result >= 0; } fn any implements Any { return [] = 1; }")
    reject(sample, "any", "--strict", reason=b"unique-intent-required")
    program(EXAMPLES / "guarantees.cl", "gap", [((4, 9), 5)], flags=())

    # Neither the precondition nor the body may divide on the zero arm.
    sample.write_text("""intent Safe<i64>(n:-9999999999..9999999999, d:0..99) -> -9223372036854775808..9223372036854775807 {
    uses []; requires d == 0 || n/d >= -50;
    ensures result == (d == 0 ? -9223372036854775808 : n/d - n%d);
}
fn safe implements Safe { return [n,d] = d == 0 ? -9223372036854775808 : n/d - n%d; }
""")
    low, high = -(2**63), 2**63-1
    program(sample, "safe", [((8, 0), low), ((-7, 3), -1), ((9999999999, 2), 4999999998)], [(-51, 1)])
    # A nested call in the last argument must not overwrite the first seven.
    sample.write_text("""intent Eight(a:0..9,b:0..9,c:0..9,d:0..9,e:0..9,f:0..9,g:0..9,h:0..9) -> 0..99999999 {
    uses []; ensures result == ((((((a*10+b)*10+c)*10+d)*10+e)*10+f)*10+g)*10+h;
}
fn eight implements Eight {
    return [a,b,c,d,e,f,g,h] = ((((((a*10+b)*10+c)*10+d)*10+e)*10+f)*10+g)*10+h;
}
intent Nested() -> 12345678..12345678 { uses [Eight]; ensures result == 12345678; }
fn nested implements Nested { return [eight] = eight(1,2,3,4,5,6,7,eight(0,0,0,0,0,0,0,8)); }
""")
    program(sample, "nested", [((), 12345678)], [(1,)])
    program(EXAMPLES / "offline/quotes.clproj", "accept", [((60, 0, 1), 1), ((0, 1, 1), 0)])

    graph = work / "rotate.json"
    graph.write_bytes(run(clc, "graph", EXAMPLES / "rotate.cl", "--strict").stdout)
    program(graph, "rotate", [((low, 2, 3, high), f"{high} {high} {low} 2 3")],
            [(low-1, 0, 0, 0), (0, 0, 0, high+1)])
    program(EXAMPLES / "exchange.cl", "exchangeAcross", [((1, 2, 3, 1, 4, 5, 6, 7, 3), "2 1 7 3 4 5 6 2")])
    program(EXAMPLES / "segments.cl", "movePair", [((1, 2, 3, 4, 5, 6, 3, 1), "4 1 2 3 2 3 6")],
            [(1, 2, 3, 4, 5, 6, 2, 1), (1, 2, 3, 4, 5, 100, 3, 1)])
    program(EXAMPLES / "updates.cl", "localUpdate", [((3, 5, 20), 25)])
    program(EXAMPLES / "windows.cl", "pick", [((0, 0, 9), 0), ((6, 2, 9), 9)])

    # String length, slicing, ordering and indexing all operate on bytes.
    limit = "\u540d" * 1365 + "x"
    # The other two implementations are unreachable from this entry.
    program(EXAMPLES / "strings.cl", "welcome", [(("",), "Guest"), (("a b",), "a b"), ((limit,), limit)],
            [(limit + "x",)], stats=(1, 0, 1))
    program(EXAMPLES / "message_segment.cl", "segment", [(("\u8a2a", "a🙂b", 1, 5), "🙂"), (("", "", 0, 0), "")],
            [("!", limit, 0, 1), ("", "x", 0, 2)])
    program(EXAMPLES / "text_order.cl", "compareText", [(("é", "~"), 1), (("a", "ab"), -1), (("x", "x"), 0)])
    program(EXAMPLES / "scan.cl", "scanLast", [(("",), 0), (("é",), 169)])
    # Both calls reach the same static frame. Each result must survive
    # reuse of that frame, including embedded line breaks.
    sample.write_text("""intent Twice(a:string,b:string) -> string {
   uses [Wrap];
   requires #a <= 2046 && #b <= 2046;
   ensures result == ("[" + a + "]") + ("[" + b + "]");
}
fn twice implements Twice {
   return [wrap,a,b] = wrap(a) + wrap(b);
}
intent Wrap(name:string) -> string {
   uses [];
   requires #name <= 2046;
   ensures result == "[" + name + "]";
}
fn wrap implements Wrap {
   return [name] = "[" + name + "]";
}
""")
    cases = [(("first", "\u4ee3"), "[first][\u4ee3]"), (("a\nb", ""), "[a\nb][]")]
    program(sample, "twice", cases, stats=(2, 0, 1))
    original, first = sample.read_text(), exe.read_bytes()
    # Only wrap changes. Its longer body, extra literal, slice helper and
    # storage shift references in both calls made by the reused parent.
    sample.write_text(original.replace('return [name] = "[" + name + "]";',
                                       'let edges [] = "prefix["; return [edges,name] = edges[6:7] + name + "]";'))
    program(sample, "twice", cases[:1], stats=(1, 1, 1))
    changed = exe.read_bytes()
    assert changed != first

    def rebuild(expected, compiled, reused, *extra):
        result = run(*driver, sample, "twice", *options, "--strict", *extra)
        counts(result, compiled, reused, 1)
        assert exe.read_bytes() == expected, result

    # Keep the damaged file the same size so metadata cannot mask corruption.
    exe.write_bytes(bytes([changed[0] ^ 1]) + changed[1:])
    rebuild(changed, 0, 2)
    rebuild(changed, 2, 0, "--clean")
    # With a truncated pack, restoring the old source needs both bodies.
    pack.write_bytes(pack.read_bytes()[:4])
    sample.write_text(original)
    rebuild(first, 2, 0)
    opposite = "linux-amd64" if target == "windows-amd64" else "windows-amd64"
    result = run(*driver, sample, "twice", "--clc", clc, "--target", opposite, "-o", exe, "--strict")
    counts(result, 2, 0, 1)
    check_image(exe.read_bytes(), opposite)
    rebuild(first, 2, 0)

    # Changing only the entry condition must replace its checks even
    # though the same function body, literal and copy helper are reused.
    display = (EXAMPLES / "strings.cl").read_text(encoding="utf-8")
    sample.write_text(display, encoding="utf-8")
    program(sample, "display", [(("", "x"), "x")], stats=(1, 0, 1))
    sample.write_text(display.replace('fallback != ""', '#fallback > 1'), encoding="utf-8")
    program(sample, "display", [(("", "xy"), "xy")], [("", "x")], stats=(0, 1, 1))
    print(target, "native execution and format verified" if local else "cross-target format verified")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("clc", type=Path)
    parser.add_argument("target", nargs="?", choices=("windows-amd64", "linux-amd64"), default=HOST)
    args = parser.parse_args()
    if not args.target:
        parser.error("specify a target on this host")
    (ROOT / "build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / "build", prefix="native-amd64-") as folder:
        check(Path(folder), args.clc.resolve(), args.target)
