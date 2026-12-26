"""Build a checked program directly for AMD64, or use the explicit C backend."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import zipfile
sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[1]
RUNTIME = ROOT / "bootstrap"
TOOLS = ROOT / "tools"
AMD64_SOURCES = tuple(TOOLS / name for name in ("build.py", "native.py", "amd64.py", "amd64_fields.py",
                                               "amd64_cache.py", "amd64_io.py", "amd64_images.py",
                                               "pe64.py", "elf64.py"))
LIMIT = 8 * 1024 * 1024
SOURCE_LIMIT = 1024 * 1024
FLAGS = ["-std=c11", "-pipe", "-O1", "-Werror=implicit-function-declaration"]
# clc emits top-level declarations at column zero. Strings contain no raw
# newlines. Split only at those declarations, never at a brace in a string.
TOP = re.compile(rb"\n(?:static (?:V |long long |struct cl_string |const char \*)|int main\()")
FUNCTION = re.compile(rb"static (?:V |long long |struct cl_string |const char \*)([fzw]_[a-zA-Z_0-9]+)\([^)\n]*\)")
STORAGE = re.compile(rb"static V (b_[a-zA-Z_0-9]+)\[")
# Skip C strings before looking up names. Match the two-byte prefix first
# so the regex can skip other bytes, then check the boundary before it.
STRING = re.compile(rb'"[^"\\]*(?:\\.[^"\\]*)*"')
SYMBOL = re.compile(rb'[fzwb]_(?<=\b..)\w+')
PROJECT = re.compile(rb'(?:\xef\xbb\xbf)?[ \t\r\n]*(?://[^\n]*\n[ \t\r\n]*)*project\b')
MEMBER = re.compile(rb'//[^\n]*|' + STRING.pattern)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def partition(code, dispatch=None):
    # Prepending one newline makes each match start at the declaration's
    # original offset and covers a declaration at byte zero.
    starts = [m.start() for m in TOP.finditer(b"\n" + code)]
    if not starts:
        raise ValueError("missing generated declarations")
    # GCC reads these units from stdin. A quoted include would search the
    # caller's working directory before the reviewed runtime supplied by -I.
    # Bind both owner and part units before computing their cache keys.
    header = code[:starts[0]].replace(b'#include "cl_runtime.h"', b'#include <cl_runtime.h>')
    definitions, declarations, storage = {}, {}, {}
    main = None
    for begin, end in zip(starts, starts[1:] + [len(code)]):
        chunk = code[begin:end]
        if chunk.startswith(b"int main("):
            main = chunk
        elif chunk.startswith(b"static V b_"):
            m = STORAGE.match(chunk)
            if not m:
                raise ValueError("unexpected buffer declaration")
            storage[m[1]] = chunk.removeprefix(b"static ")
            declarations[m[1]] = b"extern " + storage[m[1]]
        else:
            m = FUNCTION.match(chunk)
            if not m:
                raise ValueError("unexpected generated declaration")
            if chunk[m.end():].strip() == b";":
                continue
            name = m[1].decode("ascii")
            if name in definitions:
                raise ValueError("duplicate generated symbol")
            definitions[name] = chunk.removeprefix(b"static ")
            declarations[m[1]] = m[0].removeprefix(b"static ") + b";\n"
    if main is None:
        raise ValueError("missing generated entry")
    if dispatch is not None:
        import audit_native
        dispatch["header"] = digest(header)
        # The locked graph already lists every compiler definition. Only
        # checked callees used from raw code need additional z_/w_ wrappers.
        effects = json.loads((ROOT / "compiler/effects.json").read_bytes())
        for row in effects["functions"]:
            name = ("z_" if row["unverified"] else "f_") + row["name"]
            if name not in definitions:
                raise ValueError("missing audited compiler procedure " + name)
        for name, body in definitions.items():
            dispatch[name] = digest(body)
        builtins = {b"z_" + name.encode("ascii") for name in audit_native.BUILTINS}
    def unit(mode, body):
        names = set(SYMBOL.findall(STRING.sub(b" ", body)))
        if dispatch is not None:
            missing = names - declarations.keys() - builtins
            if missing:
                raise ValueError("missing compiler symbol " + min(missing).decode("ascii"))
        names.intersection_update(declarations)
        return mode + header + b"".join(declarations[k] for k in sorted(names)) + body

    # Keep native work bounded even when compiling the compiler itself.
    groups = {}
    for name, body in sorted(definitions.items()):
        group = name if len(definitions) <= 8 else "group" + str(int(digest(name.encode())[:2], 16) % 8)
        groups.setdefault(group, []).append(body)
    units = {name: unit(b"#define CL_PART\n", b"".join(parts))
             for name, parts in groups.items()}
    units["entry"] = unit(b"#define CL_OWNER\n", b"".join(storage[k] for k in sorted(storage)) + main)
    return units


def unpack(path):
    if not path.exists() or path.stat().st_size > LIMIT:
        return {}, {}
    try:
        with zipfile.ZipFile(path) as z:
            info = z.infolist()
            if len(info) > 10 or sum(i.file_size for i in info) > LIMIT:
                return {}, {}
            manifest = json.loads(z.read("manifest"))
            objects = {i.filename: z.read(i) for i in info if i.filename != "manifest"}
            if not isinstance(manifest, dict) or not isinstance(manifest.get("units"), dict):
                return {}, {}
            return manifest, objects
    except (OSError, zipfile.BadZipFile, ValueError, KeyError, RuntimeError):
        return {}, {}


def save_pack(tmp, pack, state, units, objects):
    """Publish the checked manifest and its corresponding objects together."""
    payload = io.BytesIO()
    with zipfile.ZipFile(payload, "w", zipfile.ZIP_STORED) as z:
        z.writestr("manifest", json.dumps(state))
        for name in units:
            z.writestr(name, objects[name])
    if payload.tell() > LIMIT:
        print("native cache over 8 MiB, skipping save", file=sys.stderr)
        return
    (tmp / "objects").write_bytes(payload.getvalue())
    os.replace(tmp / "objects", pack)


def staging_directory(parent):
    # A fully reused build never needs the temporary file machinery.
    import tempfile
    return tempfile.TemporaryDirectory(prefix=".clbuild-", dir=parent)


def project_inputs(source):
    # A manifest contains only member and baseline names in quotes. Use
    # the supplied path's parent, just as clc does for a linked manifest.
    with source.open("rb") as stream:
        text = stream.read(SOURCE_LIMIT + 1)
    if len(text) > SOURCE_LIMIT or b"\0" in text or not PROJECT.match(text):
        return
    count = 0
    for match in MEMBER.finditer(text):
        token = match[0]
        if token.startswith(b"//"):
            continue
        count += 1
        if count > 66:  # clc accepts up to 64 members and two baselines.
            return
        name = token[1:-1].replace(b'\\"', b'"')
        if not name.endswith((b".cl", b".json")) or b":" in name or b"\\" in name:
            continue
        if any(not part or part.startswith(b".") for part in name.split(b"/")):
            continue
        # Windows fopen can use the active ANSI code page for a byte path.
        if os.name == "nt" and not name.isascii():
            yield source.parent / name.decode("mbcs", "replace")
            try:
                yield source.parent / name.decode("utf-8")
            except UnicodeDecodeError:
                continue
        else:
            yield source.parent / os.fsdecode(name)


def file_identity(path):
    try:
        info = path.stat()
    except (FileNotFoundError, NotADirectoryError):
        return None
    return (info.st_dev, info.st_ino) if info.st_ino else path.resolve()


def protect_inputs(source, outputs, inputs):
    # Check existing names by file identity to include hard links and
    # aliases of the source, tools, project members and either cache file.
    existing = set()
    for path in outputs:
        key = file_identity(path)
        if key is not None:
            if key in existing:
                raise ValueError("output and caches must be distinct files")
            existing.add(key)
    if not existing:
        return
    inputs.update(project_inputs(source))
    if any(file_identity(path) in existing for path in inputs):
        raise ValueError("output would overwrite a build input")


def with_snapshot(translate, cache, clean, rollback):
    if clean or (rollback and not cache.exists()):
        with staging_directory(cache.parent) as folder:
            fresh = Path(folder) / "new.clcache"
            result = translate(fresh)
            if fresh.exists():
                os.replace(fresh, cache)
            return result
    if rollback:
        # clc commits its own proofs before the final compiler or backend checks.
        # Keep a bounded rollback copy in RAM. No scratch path on a warm hit.
        # Oversized files cannot be valid snapshots. Let clc apply its
        # existing invalid-file policy without loading them into memory.
        previous = None
        if cache.stat().st_size <= LIMIT:
            with cache.open("rb") as stream:
                previous = stream.read(LIMIT + 1)
        try:
            return translate(cache)
        except (ValueError, OSError, subprocess.CalledProcessError):
            if previous is not None and len(previous) <= LIMIT and cache.is_file() and not cache.is_symlink():
                with cache.open("rb") as stream:
                    changed = stream.read(len(previous) + 1) != previous
                if not changed:
                    raise
                with staging_directory(cache.parent) as folder:
                    saved = Path(folder) / "previous.clcache"
                    saved.write_bytes(previous)
                    os.replace(saved, cache)
            raise
    return translate(cache)


def direct(args, command, out, cache, pack, compiler_source, proof_cache):
    import amd64_images
    from amd64_cache import NativeCache
    from amd64_fields import SEED, SOURCES, load_fields
    from native import compile_graph

    target = args.target
    if not target:
        import platform
        if platform.machine().lower() in ("amd64", "x86_64"):
            target = {"win32": "windows-amd64", "linux": "linux-amd64"}.get(sys.platform)
        if not target:
            raise ValueError("choose --target windows-amd64 or linux-amd64")

    # Check the same generated fields before either a cold build or a hit.
    fields = load_fields()
    amd64_images.check_sources()
    sources = (*AMD64_SOURCES, *SOURCES, SEED, *amd64_images.SOURCES, command[0])
    if args.allow_procedures:
        sources += tuple(TOOLS / name for name in ("amd64_procedures.py", "amd64_system.py",
                                                   "amd64_stream.py", "amd64_pool.py"))
    objects = NativeCache(pack, out, target, sources, LIMIT, args.clean)

    def generate(path):
        # clc owns validation, scheduling and (on Windows) the proof cache.
        # Never accept user JSON directly as checked input to the encoder.
        options = ["--incremental", path] if proof_cache else []
        checked = subprocess.check_output([*command, *options])
        graph = json.loads(checked.decode("utf-8", "surrogateescape"))
        if compiler_source and args.allow_procedures:
            from amd64_procedures import audit_compiler
            audit_compiler(graph)
        return compile_graph(graph, args.entry, target, objects, fields=fields,
                             procedures=args.allow_procedures)

    image = with_snapshot(generate, cache, args.clean, True) if proof_cache else generate(None)
    linked = image is not None
    replace = linked and (args.clean or not out.is_file() or out.stat().st_size != len(image)
                          or out.read_bytes() != image or (os.name != "nt" and not os.access(out, os.X_OK)))
    payload = objects.serialize(image) if linked else None
    if replace or payload:
        with staging_directory(out.parent) as folder:
            program, snapshot = Path(folder) / "program", Path(folder) / "objects"
            if payload:
                snapshot.write_bytes(payload)
            if replace:
                program.write_bytes(image)
                if os.name != "nt":
                    program.chmod(0o755)
                os.replace(program, out)
            if payload:
                os.replace(snapshot, pack)
    compiled = len(objects.keys) - objects.reused
    print(f"native target={target} compiled={compiled} reused={objects.reused} linked={int(linked)} "
          f"bytes={out.stat().st_size} {'written' if replace else 'unchanged'}", file=sys.stderr)


def run(args):
    if args.allow_procedures and (args.cc or args.strict):
        raise ValueError("--allow-procedures cannot be combined with --cc or --strict")
    clc = args.clc or ROOT / "build" / ("clc.exe" if os.name == "nt" else "clc")
    native_host = not args.clc and not args.cc and not clc.exists()
    if native_host:
        from bootstrap_native import OUTPUT, bootstrap
        clc = OUTPUT
    if clc.parent == Path("."):
        clc = Path(shutil.which(str(clc)) or clc).absolute()
    if args.output.is_symlink():
        raise ValueError("use a regular file for the executable")
    out = args.output.resolve()
    cache = Path(str(out) + ".clcache")
    pack = Path(str(out) + ".clpack")
    if out.suffix.lower() in {".cl", ".clproj", ".json", ".clcache", ".clpack",
                              ".c", ".h", ".o", ".obj", ".a", ".lib"}:
        raise ValueError("output would overwrite a source, baseline or cache file")
    compiler_source = args.source.resolve() == (ROOT / "compiler/compiler.cl").resolve()
    contract = ROOT / "compiler/contracts.json" if compiler_source else args.require_contracts
    if compiler_source and args.require_contracts and args.require_contracts.resolve() != contract:
        raise ValueError("use the compiler's reviewed contracts.json")
    effects = ROOT / "compiler/effects.json" if compiler_source else args.require_effects
    if compiler_source and args.require_effects and args.require_effects.resolve() != effects:
        raise ValueError("use the compiler's reviewed effects.json")
    # Resolve verification tools from the project even when this driver
    # was started through a launcher symlink in another directory.
    # Protect the other backend's inputs too, without importing the C
    # audit implementation on a direct AMD64 build.
    inputs = {args.source.resolve(), clc.resolve(), Path(sys.executable), ROOT / "src/cl.h"}
    inputs.update(TOOLS.glob("*.py"))
    inputs.update(ROOT / "compiler" / name for name in ("amd64.cl", "amd64.clproj", "amd64_contracts.json"))
    if not args.cc:
        import amd64_images
        inputs.update(amd64_images.SOURCES)
    inputs.update((RUNTIME / "amd64.json", RUNTIME / "seed.json"))
    inputs.update((ROOT / "src").glob("*.c"))
    inputs.update(RUNTIME / name for name in ("utf8.rc", "utf8.manifest", "native.json",
                                              "exemptions.json", "cl_runtime.h", "local_cache.h"))
    if args.cc:
        import audit_native
        inputs.update(ROOT / name for name in audit_native.RUNTIME + audit_native.REFERENCE)
        cc = shutil.which(args.cc)
        if not cc:
            raise ValueError("GCC not found, set --cc")
        cc_file = Path(cc).resolve()
        inputs.add(cc_file)
    if effects:
        inputs.add(effects.resolve())
    if contract:
        inputs.add(contract.resolve())
    if {out, cache.resolve(), pack.resolve()} & inputs:
        raise ValueError("output would overwrite a build input")
    if cache.is_symlink() or pack.is_symlink():
        raise ValueError("use regular files for the cache")
    protect_inputs(args.source, (out, cache, pack), inputs)
    if native_host and not clc.exists():
        bootstrap()
    out.parent.mkdir(parents=True, exist_ok=True)
    command = [clc, "emit-c", args.source, args.entry] if args.cc else [clc, "graph", args.source]
    if contract:
        command += ["--require-contracts", contract]
    if effects:
        command += ["--require-effects", effects]
    if args.strict:
        command.append("--strict")
    if not args.cc:
        # The compiler generated from the graph seed has no persistent
        # proof store. Avoid even an empty snapshot directory on warm hits.
        return direct(args, command, out, cache, pack, compiler_source,
                      proof_cache=os.name == "nt" and not native_host)
    audit_native.check_sources(audit_native.RUNTIME, cc)
    # Include the toolchain, runtime and build recipe. Rebuild with --clean
    # after replacing system headers/libraries in place.
    # The compiler is the only program built with access to the proof store.
    compiler = os.name == "nt" and args.entry == "main" and compiler_source
    options = ["-DCLC_LOCAL_CACHE"] if compiler else []
    # A checked chain may keep 1024 frames of 1024 int64 cells live.
    link_flags = ["-Wl,--stack,16777216"] if os.name == "nt" else []
    libraries = ["-lcrypt32", "-lcabinet"] if compiler else []
    stamp = [options, str(cc_file), digest(cc_file.read_bytes()),
             digest(Path(__file__).read_bytes()),
             digest((RUNTIME / "cl_runtime.h").read_bytes()),
             digest((RUNTIME / "local_cache.h").read_bytes()) if compiler else None,
             [os.environ.get(k) for k in ("CPATH", "C_INCLUDE_PATH", "LIBRARY_PATH", "GCC_EXEC_PREFIX")]]
    old, objects = ({}, {}) if args.clean else unpack(pack)
    # The translator always verifies the source and emits C. Changing
    # it requires a new compiler audit, but GCC depends on the resulting
    # unit bytes, its own toolchain and the build recipe above.
    dispatch = {"translator": digest(clc.read_bytes())} if compiler_source else None

    def translate(snapshot):
        code = subprocess.check_output([*command, "--incremental", snapshot])
        result = partition(code.replace(b"\r\n", b"\n"), dispatch)
        if compiler_source:
            # New readers or writers of either memory table change the effect lock
            # even if none of the known frame procedures was edited.
            dispatch["effects"] = digest(effects.read_bytes())
            dispatch["contracts"] = digest(contract.read_bytes())
            dispatch["exemptions"] = digest(audit_native.EXEMPTIONS.read_bytes())
            dispatch["native"] = digest(audit_native.RECORD.read_bytes())
            dispatch["products"] = digest((TOOLS / "prove_products.py").read_bytes())
            dispatch["checker"] = digest((TOOLS / "audit_native.py").read_bytes())
            dispatch["rules"] = digest((TOOLS / "prove_runtime.py").read_bytes())
            dispatch["strings"] = digest((TOOLS / "prove_strings.py").read_bytes())
            dispatch["intern"] = digest((TOOLS / "prove_intern.py").read_bytes())
            if old.get("dispatch") != dispatch or old.get("stamp") != stamp:
                audit_native.audit_compiler(clc, code.replace(b"\r\n", b"\n"))
        return result

    units = with_snapshot(translate, cache, args.clean, compiler_source)
    # The compiler and raw programs that call arg() receive the C runtime's
    # argv. On Windows enable UTF-8 in their executable. The two resource
    # inputs affect linking only. A fully reused build never runs windres.
    utf8 = os.name == "nt" and (compiler or any(
        b"z_arg(" in data and re.search(rb"\bz_arg\(", STRING.sub(b" ", data)) for data in units.values()))
    resource_key = [digest((RUNTIME / name).read_bytes()) for name in ("utf8.rc", "utf8.manifest")] if utf8 else None
    hashes = {k: digest(v) for k, v in units.items()}
    prior = old.get("units", {}) if old.get("stamp") == stamp else {}
    dirty = [k for k in units if k not in objects or
             prior.get(k) != [hashes[k], digest(objects[k])]]
    if (not dirty and set(prior) == set(units) and old.get("resource") == resource_key
            and out.is_file() and digest(out.read_bytes()) == old.get("exe")):
        # A changed checker or specification can require a fresh audit
        # without changing any C unit. Publish its accepted fingerprints
        # once, without invoking GCC or replacing the existing executable.
        if compiler_source and old.get("dispatch") != dispatch:
            with staging_directory(out.parent) as directory:
                save_pack(Path(directory), pack, dict(old, dispatch=dispatch), units, objects)
        print(f"native compiled=0 reused={len(units)} linked=0", file=sys.stderr)
        return
    # GCC reads C from stdin. There are at most nine C objects and one Windows resource.
    # They are deleted together on success or error. No persistent .c or .o.
    with staging_directory(out.parent) as directory:
        tmp = Path(directory)
        members = []
        for index, (name, data) in enumerate(units.items()):
            # Source identifiers are case-sensitive even on Windows.
            obj = tmp / f"unit{index}.o"
            members.append(obj)
            if name in dirty:
                print("compile", name, file=sys.stderr)
                subprocess.run([cc, *FLAGS, *options, "-I", RUNTIME, "-x", "c", "-c", "-", "-o", obj],
                               input=data, check=True)
                objects[name] = obj.read_bytes()
            else:
                obj.write_bytes(objects[name])
        if utf8:
            resource = tmp / "utf8.o"
            windres = cc_file.with_name("windres.exe")
            subprocess.run([windres if windres.exists() else "windres", "-I", RUNTIME,
                            RUNTIME / "utf8.rc", "-o", resource], check=True)
            members.append(resource)
        program = tmp / "out.exe"
        subprocess.run([cc, *members, *link_flags, *libraries, "-o", program], check=True)
        state = {"stamp": stamp, "resource": resource_key, "exe": digest(program.read_bytes()),
                 "units": {k: [hashes[k], digest(objects[k])] for k in units}}
        if compiler_source:
            state["dispatch"] = dispatch
        save_pack(tmp, pack, state, units, objects)
        os.replace(program, out)
    print(f"native compiled={len(dirty)} reused={len(units)-len(dirty)} linked=1", file=sys.stderr)


class RequireBaseline(argparse.Action):
    """Match clc's single requirement per baseline, including repeated paths."""

    def __call__(self, parser, namespace, values, option_string=None):
        if getattr(namespace, self.dest) is not None:
            parser.error(f"duplicate {option_string}")
        setattr(namespace, self.dest, values)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("entry")
    parser.add_argument("-o", "--output", type=Path, required=True)
    parser.add_argument("--clc", type=Path, help="use this trusted compiler instead of the local default")
    backend = parser.add_mutually_exclusive_group()
    backend.add_argument("--target", choices=("windows-amd64", "linux-amd64"),
                         help="direct executable format (default: local AMD64 platform)")
    backend.add_argument("--cc", help="use the C backend with this GCC executable")
    parser.add_argument("--clean", action="store_true")
    parser.add_argument("--strict", action="store_true", help="reject all unverified code")
    parser.add_argument("--allow-procedures", action="store_true",
                        help="use an explicitly unverified zero-argument procedure entry on AMD64")
    parser.add_argument("--require-effects", type=Path, action=RequireBaseline,
                        help="check against reviewed effects")
    parser.add_argument("--require-contracts", type=Path, action=RequireBaseline,
                        help="check against reviewed public contracts")
    try:
        run(parser.parse_args())
    except subprocess.CalledProcessError as failure:
        sys.exit(failure.returncode)
    except (OSError, ValueError, subprocess.TimeoutExpired) as failure:
        sys.exit(str(failure))
