"""Build a local AMD64 clc from the pinned compiler graph and recheck its source."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
import amd64_images
from amd64_fields import PROJECT as FIELDS, ROOT, load_fields
from amd64_procedures import audit_compiler
from native import compile_graph

PROJECT = ROOT / "compiler"
SEED = ROOT / "bootstrap/seed.json"
OUTPUT = ROOT / "build" / ("clc-native.exe" if os.name == "nt" else "clc-native")
# This is a trust root, like bootstrap/seed.c. Never accept an external
# graph, a user-supplied checksum or a machine code cache for this step.
SEED_DIGEST = "02a7e60578293680f6f81272b3ba80025b5e1111ea6805b83eb56882925188ec"


def local_target():
    target = {"win32": "windows-amd64", "linux": "linux-amd64"}.get(sys.platform)
    if not target or platform.machine().lower() not in ("amd64", "x86_64"):
        raise ValueError("native bootstrap needs a Windows or Linux AMD64 host, or supply --clc")
    return target


def checked_graph(clc, source):
    # No incremental proof snapshot, even when checking with a C-built host.
    return subprocess.check_output([clc, "graph", source,
                                    "--require-contracts", PROJECT / "contracts.json",
                                    "--require-effects", PROJECT / "effects.json"],
                                   cwd=ROOT, timeout=60).replace(b"\r\n", b"\n")


def snapshot(data):
    """One definition per line. No changes to field order, tokens or string escapes."""
    graph = json.loads(data.decode("utf-8", "surrogateescape"))
    parts = []
    for key in ("functions", "buffers", "procedures"):
        rows = (json.dumps(row, ensure_ascii=False, separators=(",", ":")) for row in graph[key])
        parts.append('"' + key + '":[\n' + ",\n".join(rows) + "\n]")
    result = ('{"version":2,' + ",".join(parts) + "}\n").encode("utf-8", "surrogateescape")
    if data.replace(b"\n", b"") != result.replace(b"\n", b""):
        raise ValueError("unexpected compiler graph encoding")
    return result


def load_seed():
    with SEED.open("rb") as stream:
        data = stream.read(1024 * 1024 + 1)
    if len(data) > 1024 * 1024 or sha256(data).hexdigest() != SEED_DIGEST:
        raise ValueError("compiler seed differs from the reviewed graph")
    graph = json.loads(data.decode("utf-8", "surrogateescape"))
    audit_compiler(graph)
    return data, graph


def bootstrap(output=OUTPUT):
    target = local_target()
    data, graph = load_seed()
    image = compile_graph(graph, "main", target, fields=load_fields(), procedures=True)
    output.parent.mkdir(parents=True, exist_ok=True)
    if output.is_symlink():
        raise ValueError("use a regular file for the compiler")
    # Only one temporary executable. Recheck the reviewed graph as a
    # language input and independently derive it from the current sources.
    with tempfile.TemporaryDirectory(dir=output.parent, prefix=".clseed-") as folder:
        child = Path(folder) / output.name
        child.write_bytes(image)
        child.chmod(0o755)
        source = checked_graph(child, PROJECT / "compiler.cl")
        if snapshot(source) != data or checked_graph(child, SEED) != source:
            raise ValueError("compiler source did not reproduce the reviewed graph")
        # The two strict backend projects are independent of the compiler
        # graph. Require the new verifier to check both before publication.
        for project in (FIELDS, amd64_images.PROJECT):
            subprocess.run([child, "check", project, "--strict"], check=True, cwd=ROOT,
                           stdout=subprocess.DEVNULL, timeout=60)
        if (not output.is_file() or output.stat().st_size != len(image)
                or not os.access(output, os.X_OK) or output.read_bytes() != image):
            os.replace(child, output)
    print(f"Verified {target} compiler from the source and seed: {output}", file=sys.stderr)


def candidate(clc):
    """Write only a review copy. Never change the seed or its digest."""
    graph = checked_graph(clc, PROJECT / "compiler.cl")
    audit_compiler(json.loads(graph))
    data = snapshot(graph)
    path = ROOT / "build/seed-candidate.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=path.parent, prefix=".clseed-") as folder:
        copy = Path(folder) / path.name
        copy.write_bytes(data)
        if checked_graph(clc, copy) != graph:
            raise ValueError("candidate graph failed to reproduce itself")
        os.replace(copy, path)
    print(f"Review {path} and SHA-256 {sha256(data).hexdigest()}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", metavar="CLC", type=Path,
                        help="use a trusted compiler to prepare a graph for review instead")
    args = parser.parse_args()
    try:
        if args.candidate:
            candidate(args.candidate.resolve())
        else:
            bootstrap()
    except (OSError, ValueError, subprocess.SubprocessError) as failure:
        sys.exit(str(failure))
