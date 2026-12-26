"""Rebuild the whole compiler twice with just clc and the Python standard library."""
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "compiler/compiler.cl"
DRIVER = [sys.executable, "-B", "-S", ROOT / "tools/build.py"]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "tools"))
import bootstrap_native


def run(*command, status=0, stdout=subprocess.PIPE):
    p = subprocess.run(command, cwd=ROOT, env=dict(os.environ, PATH=""),
                       stdout=stdout, stderr=subprocess.PIPE, timeout=60)
    assert p.returncode == status, (command, p.returncode, p.stderr[-1600:])
    return p


def check(work, clc):
    def generation(parent, child, reuse=False):
        p = run(*DRIVER, SOURCE, "main", "--allow-procedures", "--clc", parent, "-o", child)
        assert b"Compiler graph:" in p.stdout and b"0 allows definitions" in p.stdout
        stats = re.search(rb"compiled=(\d+) reused=(\d+) linked=(\d+)", p.stderr)
        assert stats, p.stderr[-300:]
        compiled, reused, linked = map(int, stats.groups())
        if reuse:
            assert not compiled and reused and not linked
        else:
            assert compiled and not reused and linked
        return compiled + reused

    # Distinct output paths prevent the second generation from reusing
    # the first compiler's machine code or its proof snapshot.
    starter, first, second = (work / name for name in ("starter.exe", "first.exe", "second.exe"))
    # The starter is constructed from reviewed text only. Require the
    # independent host and the starter to produce identical images.
    bootstrap_native.bootstrap(starter)
    count = generation(clc, first)
    assert starter.read_bytes() == first.read_bytes()
    assert generation(first, second) == count
    assert first.read_bytes() == second.read_bytes()
    pack = Path(str(second) + ".clpack")
    assert 0 < pack.stat().st_size <= 8 * 1024 * 1024
    stamps = [f.stat().st_mtime_ns for f in (second, pack)]
    assert generation(first, second, True) == count
    assert stamps == [f.stat().st_mtime_ns for f in (second, pack)]
    assert set(work.iterdir()) <= {starter, first, second, pack, Path(str(first) + ".clpack"),
                                   Path(str(first) + ".clcache")}

    graph = run(second, "graph", SOURCE).stdout
    assert graph == run(clc, "graph", SOURCE).stdout.replace(b"\r\n", b"\n")
    reviewed = bootstrap_native.SEED.read_bytes()
    assert bootstrap_native.snapshot(graph) == reviewed
    # A valid JSON graph with an unchanged file size still needs approval.
    altered = work / "altered.json"
    altered.write_bytes(reviewed.replace(b'"fn":"digit"', b'"fn":"other"', 1))
    with patch.object(bootstrap_native, "SEED", altered):
        try:
            bootstrap_native.bootstrap(starter)
        except ValueError as error:
            assert "differs from the reviewed graph" in str(error)
        else:
            raise AssertionError("accepted modified compiler seed")
    assert starter.read_bytes() == second.read_bytes() and not list(work.glob(".clseed-*"))
    # Optional C output is checked independently, never used for the build.
    seed = run(second, "emit-c", SOURCE, "main").stdout
    assert seed == (ROOT / "bootstrap/seed.c").read_bytes().replace(b"\r\n", b"\n")
    examples = ROOT / "examples"
    p = run(second, "check", examples / "wrong.cl", "--strict", status=1)
    assert b"counterexample: absolute(x=-2)" in p.stderr and b"postcondition Absolute" in p.stderr
    p = run(second, "check", examples / "sequence.cl", "--strict", status=1)
    assert b"unverified-forbidden" in p.stderr
    p = run(second, "run", examples / "strings.cl", "welcome", "\u5c0f\u6797", "--strict")
    assert p.stdout == "\u5c0f\u6797\n".encode()
    if sys.platform == "linux" and Path("/dev/full").exists():
        with open("/dev/full", "wb") as sink:
            run(second, "run", examples / "checkout.cl", "checkout", "80", "30",
                "--strict", status=2, stdout=sink)

    app = work / "checkout.exe"
    run(*DRIVER, examples / "checkout.cl", "checkout", "--strict", "--clc", second, "-o", app)
    assert run(app, "80", "30").stdout == b"50\n"
    print(f"{count} native definitions, {second.stat().st_size} identical bytes, "
          f"{len(graph)} graph bytes, {len(seed)} seed bytes")


if __name__ == "__main__":
    if sys.platform in ("win32", "linux") and platform.machine().lower() in ("x86_64", "amd64"):
        (ROOT / "build").mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=ROOT / "build", prefix="native-bootstrap-") as folder:
            check(Path(folder), Path(sys.argv[1]).resolve())
    else:
        print("Native bootstrap requires a Windows or Linux AMD64 host")
