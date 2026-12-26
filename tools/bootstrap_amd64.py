"""Regenerate the AMD64 fields with the interpreter and the native backend."""
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from amd64_fields import Fields, PROJECT, ROOT, SEED
from native import compile_graph


def evaluate(run):
    def field(name, size, *args):
        result = run(name, *map(str, args))
        digits = result.removesuffix(b"\n").removesuffix(b"\r")
        if not digits.isdigit() or result not in (digits + b"\n", digits + b"\r\n"):
            raise ValueError(f"invalid {name} result for {args}")
        return int(digits).to_bytes(size, "big")

    values = range(16)
    return Fields(
        b"".join(field("pairBytes", 2, dst, src) for dst in values for src in values),
        b"".join(field("regBytes", 7, reg) for reg in values),
        b"".join(field("conditionBytes", 2, cc) for cc in values),
        b"".join(field("stackPrefix", 1, reg) for reg in values))


def rebuild(clc, refresh):
    # A missing or stale seed must never be needed to reconstruct itself.
    # Neither stage consults the ordinary driver's .clcache or .clpack.
    env = dict(os.environ, PATH="")

    def execute(*args):
        return subprocess.check_output(args, env=env, timeout=20)

    graph = json.loads(execute(clc, "graph", PROJECT, "--strict"))
    first = evaluate(lambda fn, *args: execute(clc, "run", PROJECT, fn, *args, "--strict"))
    snapshot = first.snapshot()
    targets = ("windows-amd64", "linux-amd64")
    host = {"win32": targets[0], "linux": targets[1]}.get(sys.platform)
    if host and platform.machine().lower() in ("amd64", "x86_64"):
        with tempfile.TemporaryDirectory(prefix="cl-amd64-") as work:
            images = {}
            local = {}
            for entry in ("pairBytes", "regBytes", "conditionBytes", "stackPrefix"):
                for target in targets:
                    image = compile_graph(graph, entry, target, fields=first)
                    images[entry, target] = image
                    if target == host:
                        path = Path(work) / (entry + (".exe" if os.name == "nt" else ""))
                        path.write_bytes(image)
                        path.chmod(0o755)
                        local[entry] = path
            second = evaluate(lambda fn, *args: execute(local[fn], *args))
            if second.snapshot() != snapshot:
                raise ValueError("native and interpreted AMD64 fields disagree")
            for (entry, target), previous in images.items():
                if compile_graph(graph, entry, target, fields=second) != previous:
                    raise ValueError(f"AMD64 bootstrap changed {entry} for {target}")
            print(f"{host}: interpreter and native agree on 304 inputs, 8 images reproduced")
    else:
        print("AMD64 execution unavailable on this host, checked interpreter output only")

    if SEED.is_file() and SEED.read_bytes() == snapshot:
        print("AMD64 fields match the repository")
    elif refresh:
        with tempfile.TemporaryDirectory(dir=SEED.parent) as directory:
            path = Path(directory) / SEED.name
            path.write_bytes(snapshot)
            os.replace(path, SEED)
        print(f"Updated {SEED}")
    else:
        raise ValueError("AMD64 field snapshot differs, review the source and run with --refresh")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clc", type=Path)
    parser.add_argument("--refresh", action="store_true", help="update the checked field snapshot")
    args = parser.parse_args()
    try:
        clc = args.clc or ROOT / "build" / ("clc.exe" if os.name == "nt" else "clc")
        if not args.clc and not clc.exists():
            from bootstrap_native import OUTPUT
            clc = OUTPUT
        rebuild(clc.resolve(), args.refresh)
    except (OSError, ValueError, OverflowError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
