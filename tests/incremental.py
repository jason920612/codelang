"""Compare warm builds with cold results and exercise invalidation boundaries."""
from pathlib import Path
import json
import os
import shlex
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CLC, GCC = sys.argv[1:]


def execute(*argv, ok=True):
    p = subprocess.run(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30)
    log = p.stderr.decode(errors="replace")
    if (p.returncode == 0) != ok:
        raise AssertionError((argv, p.returncode, log))
    return p.stdout, log


def verify_store_protocol(work):
    exe = work / "protocol.exe"
    path = work / "record.clcache"
    execute(GCC, "-std=c11", "-I", ROOT / "bootstrap", ROOT / "tests/cache_protocol.c",
            "-lcrypt32", "-lcabinet", "-o", exe)
    execute(exe, "rows")
    path.write_bytes(b"unrelated file")
    execute(exe, "unknown", path)
    assert path.read_bytes() == b"unrelated file"
    path.unlink()
    execute(exe, "snapshot", path)
    assert not path.exists()
    execute(exe, "empty", path)
    assert not path.exists()
    execute(exe, "first", path)
    before = path.read_bytes(), path.stat().st_mtime_ns
    for operation in ("late-read", "late-write"):
        assert "invalid cache group" in execute(exe, operation, path, ok=False)[1]
        assert (path.read_bytes(), path.stat().st_mtime_ns) == before
    assert set(work.iterdir()) == {exe, path}


def verify_choice_order(work):
    src, cache = work / "order.cl", work / "order.clcache"
    flags = ["--incremental", cache]
    check = [CLC, "check", src]
    emit = [CLC, "emit-c", src, "goal"]
    contract = """intent Choice(x:0..10, y:0..10) -> 0..10 {
    uses []; allows result == x || result == y;
}
fn choose implements Choice { return [x,y] = x > y ? x : y; }
intent Goal(x:0..10, y:0..10) -> 1..1 { uses [Choice]; ensures result == 1; }
"""

    def one_path():
        out, log = execute(*check, *flags)
        assert out == execute(*check)[0] and b"goal implements Goal (1 symbolic path)" in out, (out, log)

    def reject(text, reason):
        stable = cache.read_bytes()
        src.write_text(text)
        for options in (flags, []):
            out, log = execute(*check, *options, ok=False)
            assert not out and reason in log and cache.read_bytes() == stable, log

    # Moving a below its users leaves the proof graph unchanged. Guessing
    # the common operand from slot order used to exhaust the path budget.
    names = [f"t{i}" for i in range(9)]
    a = "let a [x] = x;\n"
    choices = "".join(f"let {t} [choose,a,y] = choose(a,y);\n" for t in names)
    penalties = " + ".join(f"(({t} == a || {t} == y) ? 0 : 1)" for t in names)
    body = contract + "fn goal implements Goal {\n"
    result = f"return [a,y,{','.join(names)}] = 1 + {penalties};\n}}"
    src.write_text(body + a + choices + result)
    first, _ = execute(*emit, *flags)
    one_path()
    moved = body + choices + a + result
    src.write_text(moved)
    code, log = execute(*emit, *flags)
    assert "verified=0 proof_hits=2 emitted=1 code_hits=1" in log and "emit goal" in log, log
    one_path()
    assert first != code == execute(*emit)[0]
    reject(moved.replace("t0 == y", "t0 == a"), "output-range goal")
    # A common input on both sides does not imply either equation.
    # The two positive queries differ only in the surviving column.
    for query in ("a == t0 || t0 == y", "t0 == a || y == t0"):
        src.write_text(moved.replace("t0 == a || t0 == y", query))
        one_path()
    for query in ("t0 == a || y == a", "a == t0 || a == y"):
        reject(moved.replace("t0 == a || t0 == y", query), "output-range goal")

    # The last three locals occupy slots 61..63. A saved copy is the
    # same symbolic choice only until its binding changes.
    locals_ = "".join(f"[] var pad{i} = 0;\n" for i in range(59))
    late = contract + "proc goal implements Goal {\n" + locals_ + """[choose,x,y] var selected = choose(x,y);
    [selected] var saved = selected;
    [y] var other = y;
    [x,selected,saved,other] assert x == selected || saved == other;
    [] return 1;
}"""
    src.write_text(late)
    one_path()
    reject(late.replace("[x,selected", "[x] saved = x; [x,selected"), "assertion")


def verify_cache(work):
    source = work / "program.cl"
    cache = work / "latest.clcache"

    def emit(text, verified, emitted, entry="top", field_boundaries=None):
        source.write_text(text, encoding="utf-8")
        args = [CLC, "emit-c", source, entry]
        output, log = execute(*args, "--incremental", cache)
        cold, _ = execute(*args)
        assert output == cold, log
        if field_boundaries is not None:
            assert b"f_fieldLine(" in output
            for kind in "zw":
                signature = f"static V {kind}_fieldLine(".encode()
                assert output.count(signature) == (kind in field_boundaries), field_boundaries
        assert [s[7:] for s in log.splitlines() if s.startswith("verify ")] == verified, log
        assert [s[5:] for s in log.splitlines() if s.startswith("emit ")] == emitted, log
        return log

    program = """
intent Leaf(x: 0..100) -> 0..100 { uses []; ensures result == x; }
fn leaf implements Leaf { return [x] = x; }
intent Middle(x: 0..100) -> 0..100 { uses [Leaf]; ensures result == x; }
fn middle implements Middle { return [x,leaf] = leaf(x); }
intent Top(x: 0..100) -> 0..100 { uses [Middle]; ensures result == x; }
fn top implements Top { return [x,middle] = middle(x); }
"""
    all_names = ["leaf", "middle", "top"]
    abandoned = Path(str(cache) + ".tmp")
    abandoned.write_bytes(b"pre-existing file")
    emit(program, all_names, all_names)
    assert abandoned.read_bytes() == b"pre-existing file"
    abandoned.unlink()
    stamp = cache.stat().st_mtime_ns
    assert "cache=unchanged" in emit("// formatting\n" + program, [], [])
    assert cache.stat().st_mtime_ns == stamp

    # Source and graph share the proof and C snapshots. Changing only
    # declared edges must still produce the cold diagnostic in each format.
    wire = json.dumps(json.loads(execute(CLC, "graph", source)[0]))
    assert "cache=unchanged" in emit(wire, [], [])
    saved = cache.read_bytes()
    for original, broken, reason in [
            (["Leaf"], [], "missing-dependency Leaf"),
            (["x", "leaf"], ["x", "leaf", "spare"], "unused-dependency spare"),
            (["x", "leaf"], ["x", "leaf", "x"], "duplicate x")]:
        bad_graph = wire.replace(json.dumps(original), json.dumps(broken))
        bad_source = program.replace(f"[{','.join(original)}]", f"[{','.join(broken)}]")
        for invalid in (bad_source, bad_graph):
            source.write_text(invalid)
            args = (CLC, "emit-c", source, "top")
            out, log = execute(*args, "--incremental", cache, ok=False)
            assert not out and reason in log and (out, log) == execute(*args, ok=False), log
            assert cache.read_bytes() == saved and cache.stat().st_mtime_ns == stamp
    assert "cache=unchanged" in emit(wire, [], [])

    changed = program.replace("return [x] = x;", "return [x] = 0 + x;")
    emit(changed, ["leaf"], ["leaf"])
    proof = changed.replace("0 + x;", "0 + x; proof { split x at 50; }")
    emit(proof, ["leaf"], [])
    contract = proof.replace("result == x;", "result == x + 0;", 1)
    emit(contract, ["leaf", "middle"], [])
    # A check-only request updates proofs but must preserve code records.
    source.write_text(proof, encoding="utf-8")
    checked, log = execute(CLC, "check", source, "--incremental", cache)
    assert checked == execute(CLC, "check", source)[0]
    assert "verified=2 proof_hits=1 emitted=0 code_hits=0" in log, log
    emit(proof, [], [])
    emit(contract, ["leaf", "middle"], [])

    # Calls bind to names, not positions. Changing declaration order must
    # neither force recompilation nor redirect cached calls.
    lines = contract.strip().splitlines()
    reordered = "\n".join(lines[4:] + lines[:4])
    emit(reordered, [], [])
    before = cache.read_bytes()
    for invalid, expected in [
            (contract.replace("0 + x;", "0 + 0;"), "unused-dependency"),
            (contract.replace("0 + x;", "x - x;"), "proof-required"),
            (contract.replace("result == x + 0;", "result >= x;"), "intent-uniqueness-unproved"),
            (contract.replace("ensures result == x + 0;", "allows result >= x;"), "proof-required"),
            (contract.replace("fn leaf", "unverified fn leaf"), "proof-required"),
            (contract.replace("uses []; ensures", "uses []; requires x < 100; ensures"), "precondition")]:
        source.write_text(invalid, encoding="utf-8")
        out, log = execute(CLC, "emit-c", source, "top", "--incremental", cache, ok=False)
        assert expected in log and not out and cache.read_bytes() == before, log
    emit(reordered, [], [])
    cache.write_bytes(before[:-8])
    assert "damaged" in emit(reordered, all_names, all_names)
    emit(reordered, [], [])
    # A changed local declaration order keeps the same graph but changes
    # C slot numbers. Reuse the proof and regenerate the affected C body.
    nodes = "let a [x] = x; let b [a] = a;"
    declared = program.replace("return [x] = x;", nodes + " return [b] = b;")
    emit(declared, ["leaf", "middle"], ["leaf"])
    reordered_nodes = declared.replace(nodes, "let b [a] = a; let a [x] = x;")
    emit(reordered_nodes, [], ["leaf"])
    assert len(list(work.iterdir())) == 2

    # A first matching import must not hide a change to the second.
    # Rechecking Middle leaves Top's only public input unchanged.
    second = """intent Second(x: 0..100) -> 0..100 { uses []; ensures result == x; }
fn second implements Second { return [x] = x; }
"""
    joined = second + reordered_nodes.replace("uses [Leaf]", "uses [Leaf,Second]").replace(
        "[x,leaf] = leaf(x)", "[x,leaf,second] = leaf(second(x))")
    emit(joined, ["second", "middle"], ["second", "middle"])
    emit(joined.replace("result == x;", "result == x + 0;", 1), ["second", "middle"], [])
    before = cache.read_bytes()
    source.write_text(joined.replace("uses [];", "uses []; requires x > 0;", 1))
    out, log = execute(CLC, "check", source, "--incremental", cache, ok=False)
    assert not out and "precondition Second" in log and cache.read_bytes() == before, log

    # Both dependency lists cross eight entries. Calls visit the new imports
    # in reverse order, each with a distinct required argument.
    indices = range(1, 9)
    parts = [f"part{i}" for i in indices]
    leaves = [f"intent Part{i}(x: 0..100) -> 0..100 {{ uses []; requires x == {i}; ensures result == x; }}\n"
              f"fn part{i} implements Part{i} {{ return [x] = x; }}\n" for i in indices]
    uses = ["Leaf", *(name.title() for name in parts)]
    deps = ["x", "leaf", *parts]
    calls = " + ".join(f"part{i}({i})" for i in reversed(indices))
    caller = reordered_nodes.replace("uses [Leaf]", f"uses [{','.join(uses)}]").replace(
        "fn middle implements Middle { return [x,leaf] = leaf(x); }",
        f"proc middle implements Middle {{ [{','.join(deps)}] return leaf(x) + {calls} - {sum(indices)}; }}")
    emit("".join(leaves) + caller, parts + ["middle"], parts + ["middle"])
    joined = "".join(reversed(leaves)) + caller
    emit(joined, [], [])
    source.write_bytes(execute(CLC, "graph", source)[0])
    expected = execute(CLC, "emit-c", source, "top")[0]
    graph = json.loads(source.read_bytes())
    middle = next(f for f in graph["functions"] if f["fn"] == "middle")
    assert middle["uses"] == uses and middle["body"][0][0] == deps
    middle["uses"].reverse()
    middle["body"][0][0].reverse()
    source.write_text(json.dumps(graph))
    assert execute(CLC, "emit-c", source, "top")[0] == expected
    changed = joined.replace("x == 8;", "x >= 8;")
    emit(changed, ["part8", "middle"], [])
    before = cache.read_bytes()
    for invalid, reason in [
            (changed.replace("x >= 8;", "x > 8;"), "precondition Part8"),
            (changed.replace(",Part8]", "]"), "missing-dependency Part8"),
            (changed.replace(",part8]", "]"), "missing-dependency part8"),
            # Even an indexed list must report the first unused declaration.
            (changed.replace(",part8]", ",spare,other,part8]"), "unused-dependency spare"),
            (changed.replace(",Part8]", ",Spare,Other,Part8]"), "unused-dependency Spare")]:
        source.write_text(invalid)
        out, log = execute(CLC, "check", source, "--incremental", cache, ok=False)
        assert not out and reason in log and cache.read_bytes() == before, log
    emit(changed, [], [])

    flow = (ROOT / "examples/count.cl").read_text(encoding="utf-8")
    emit(flow, ["countTo", "store"], ["countTo", "store"], "store")
    emit(flow, [], [], "store")
    # A split changes the proof, never the procedure's code or contract.
    partition = flow.replace("[i] return i;", "[i] return i; proof { split n at 500000000; }")
    emit(partition, ["countTo"], [], "store")
    assert "cache=unchanged" in emit(partition, [], [], "store")
    emit(partition.replace("at 500000000", "at 1"), ["countTo"], [], "store")
    before = cache.read_bytes()
    source.write_text(partition.replace("at 500000000", "at 0"))
    out, log = execute(CLC, "emit-c", source, "store", "--incremental", cache, ok=False)
    assert not out and "invalid-proof n" in log and cache.read_bytes() == before
    emit(flow, ["countTo"], [], "store")
    stronger = flow.replace("i <= n;", "i <= n && i >= 0;")
    emit(stronger, ["countTo"], [], "store")
    emit(stronger.replace("[i] return i;", "[i,n] assert i == n; [i] return i;"),
         ["countTo"], [], "store")
    emit(stronger, ["countTo"], [], "store")
    before = cache.read_bytes()
    source.write_text(stronger.replace("n - i;", "n + i;"), encoding="utf-8")
    out, log = execute(CLC, "emit-c", source, "store", "--incremental", cache, ok=False)
    assert not out and "loop-decreases" in log and cache.read_bytes() == before
    emit(stronger.replace("cells[4]", "cells[5]"), ["store"], ["store"], "store")
    assert len(list(work.iterdir())) == 2

    branch = """intent Keep(n: 0..10) -> 0..10 { uses []; ensures result == n; }
proc keep implements Keep {
    [n] if (n > 3) { [n] return n; }
    [n] return n;
}"""
    emit(branch, ["keep"], ["keep"], "keep")
    emit(branch.replace("[n] return n; }", "[n] return n; } else { [n] assert n <= 3; }"),
         ["keep"], [], "keep")
    # Skip proof-only statements at both ends of the nested block.
    # The executable key must not have a trailing comma after the variable.
    nested = branch.replace("[n] return n; }", "[n] var t = n; }")
    emit(nested, ["keep"], ["keep"], "keep")
    emit(nested.replace("[n] var t = n;", "[n] assert n > 3; [n] var t = n; [t] assert t <= 10;"),
         ["keep"], [], "keep")

    typed = (ROOT / "examples/units.cl").read_text(encoding="utf-8")
    emit(typed, ["twice", "onShelf"], ["twice", "onShelf"], "onShelf")
    emit(typed.replace("Packs", "Boxes"), ["twice", "onShelf"], [], "onShelf")
    source.write_text(typed.replace("inventory[shelf] = twice(packs)", "inventory[packs] = twice(shelf)"),
                      encoding="utf-8")
    out, log = execute(CLC, "emit-c", source, "onShelf", "--incremental", cache, ok=False)
    assert not out and "unit-mismatch" in log
    emit(typed.replace("Packs", "Boxes"), [], [], "onShelf")

    sized = (ROOT / "examples/length.cl").read_text(encoding="utf-8")
    emit(sized, ["readBack"], ["readBack"], "readBack")
    emit(sized.replace("0..64,", "0..80,"), ["readBack"], ["readBack"], "readBack")
    emit(sized.replace("0..64,", "1..80,"), ["readBack"], [], "readBack")

    views = (ROOT / "examples/views.cl").read_text(encoding="utf-8")
    symbols = ["pick", "relay", "localPick"]
    emit(views, symbols, symbols, "relay")
    emit(views, [], [], "relay")
    emit(views.replace("@Slot", "@Bin"), symbols, [], "relay")
    emit(views.replace("[4 @Slot]", "[5 @Slot]"), symbols, symbols, "relay")

    # Equal-width parameters still bind a named reference to different C slots.
    for params, expected in (("x:0..9,y:0..9", b"3"), ("y:0..9,x:0..9", b"7")):
        pair = f"""intent Select({params}) -> 0..9 {{ uses []; ensures result == x; }}
fn select implements Select {{ return [x] = x; }}"""
        emit(pair, ["select"], ["select"], "select")
        assert execute(CLC, "run", source, "select", "3", "7")[0].strip() == expected

    # Only the entry guard changes in C. The direct caller must prove it
    # again from the cell it wrote, while its own public contract is stable.
    guarded = """intent Fetch(a[2 @Slot]: 0..9, i: 0..2 @Slot) -> 0..9 {
    uses []; requires i < 2 && a[i] <= 9; ensures result == a[i];
}
fn fetch implements Fetch { return [a,i] = a[i]; }
intent Load() -> 5..5 { uses [Fetch]; ensures result == 5; }
proc load implements Load {
    [] var data[2 @Slot]: 0..9 = 0;
    [data] data[1] = 5;
    [fetch,data] return fetch(data,1);
}
intent Wrap() -> 5..5 { uses [Load]; ensures result == 5; }
fn wrap implements Wrap { return [load] = load(); }"""
    symbols = ["fetch", "load", "wrap"]
    emit(guarded, symbols, symbols, "fetch")
    tightened = guarded.replace("a[i] <= 9", "a[i] <= 5")
    emit(tightened, ["fetch", "load"], [], "fetch")
    before = cache.read_bytes()
    source.write_text(guarded.replace("a[i] <= 9", "a[i] <= 4"))
    out, log = execute(CLC, "emit-c", source, "fetch", "--incremental", cache, ok=False)
    assert not out and "precondition" in log and cache.read_bytes() == before, log
    assert "cache=unchanged" in emit(tightened, [], [], "fetch")
    # Renaming the index unit affects Fetch and its direct caller only.
    # The local array and the parameter keep their original C layout.
    emit(tightened.replace("@Slot", "@Cell"), ["fetch", "load"], [], "fetch")

    # Moving the write changes relay's C signature even though its body
    # and both array lengths stay identical.
    updates = """intent Store(left[2]: 0..10, right[2]: 0..10, x: 0..10) -> 0..10 {
    uses []; updates left[1] = x; ensures result == x;
}
proc store implements Store {
    [left,x] left[1] = x;
    [x] return x;
}
intent Relay(left[2]: 0..10, right[2]: 0..10, x: 0..10) -> 0..10 {
    uses [Store]; updates left[1] = x; ensures result == x;
}
proc relay implements Relay {
    [store,left,right,x] return store(left,right,x);
}"""
    symbols = ["store", "relay"]
    emit(updates, symbols, symbols, "relay")
    moved = updates.replace("left[1]", "right[1]").replace("[left,x]", "[right,x]")
    emit(moved, symbols, symbols, "relay")
    emit(moved, [], [], "relay")
    assert execute(CLC, "run", source, "relay", "1", "2", "3", "4", "5")[0].strip() == b"5 3 5"
    effects = json.loads(execute(CLC, "effects", source)[0])
    assert [f["updates"] for f in effects["functions"]] == ["right", "right"]
    # A contract-only edit rechecks direct importers without emitting C.
    emit(moved.replace("updates right[1] = x;", "updates right[1] = x + 0;", 1),
         symbols, [], "relay")

    # A second cell on the same parameter keeps relay's C signature.
    same = moved.replace("updates right[1] = x;", "updates right[1] = x; updates right[0] = 6;")
    same = same.replace("[right,x] right[1] = x;", "[right,x] right[1] = x; [right] right[0] = 6;")
    emit(same, symbols, ["store"], "relay")
    effects = json.loads(execute(CLC, "effects", source)[0])
    assert [f["updates"] for f in effects["functions"]] == ["right", "right"]

    # Keep right writable in both contracts. Only Store drops its second
    # write, so the unchanged Relay must prove both writes again.
    before = cache.read_bytes()
    source.write_text(moved[:moved.index("intent Relay")] + same[same.index("intent Relay"):])
    for flags in (("--incremental", cache), ()):
        out, log = execute(CLC, "emit-c", source, "relay", *flags, ok=False)
        assert not out and "update-required right" in log and cache.read_bytes() == before, log
        if flags:
            assert [s[7:] for s in log.splitlines() if s.startswith("verify ")] == symbols, log
    assert "proof_hits=2 emitted=0 code_hits=2 cache=unchanged" in emit(same, [], [], "relay")

    # Moving just the second clause makes left writable. The public
    # effects and returned arrays follow parameter order, even here.
    both = same.replace("right[0]", "left[0]").replace("[right] left[0]", "[left] left[0]")
    emit(both, symbols, symbols, "relay")
    assert execute(CLC, "run", source, "relay", "1", "2", "3", "4", "5")[0].strip() == b"5 6 2 3 5"
    effects = json.loads(execute(CLC, "effects", source)[0])
    assert [f["updates"] for f in effects["functions"]] == [["left", "right"]] * 2
    # Missing stores are diagnosed in parameter order before matching
    # any clauses. A rejected edit must leave the prior snapshot intact.
    stable = cache.read_bytes(), cache.stat().st_mtime_ns
    for replacement, name in (("", "left"), ("[left] left[0] = 6;", "right")):
        source.write_text(both.replace("[right,x] right[1] = x; [left] left[0] = 6;", replacement))
        for flags in ((), ("--incremental", cache)):
            out, log = execute(CLC, "emit-c", source, "relay", *flags, ok=False)
            assert not out and f":1: update-required {name}" in log, log
            assert (cache.read_bytes(), cache.stat().st_mtime_ns) == stable
    assert "proof_hits=2 emitted=0 code_hits=2 cache=unchanged" in emit(both, [], [], "relay")
    emit(both.replace("updates left[0] = 6;", "updates left[0] = 6 + 0;", 1),
         symbols, [], "relay")

    # Raw calls can share two read-only views. Each writable argument
    # must be distinct from every other view, in either argument order.
    buffers = both.partition("intent Relay")[0].replace("right[2]:", "mid[2]: 0..10, right[2]:")
    buffers = buffers.replace("x: 0..10)", "other[2]: 0..10, x: 0..10)") + """
buffer a[2]; buffer b[2]; buffer c[2];
unverified proc main() uses [store,a,b,c] {
    [store,a,b,c] return store(a,c,b,c,3);
}"""
    one = buffers.replace("left[0]", "right[0]").replace("[left] right[0]", "[right] right[0]")
    emit(one, ["store"], ["store", "main"], "main")
    assert json.loads(execute(CLC, "effects", source)[0])["functions"][-1]["writes"] == ["b"]
    emit(buffers, ["store"], ["store"], "main")
    main = json.loads(execute(CLC, "effects", source)[0])["functions"][-1]
    assert main["reads"] == ["a", "b", "c"] and main["writes"] == ["a", "b"]
    before = cache.read_bytes()
    for args in ("a,a,b,c", "a,c,c,b", "a,c,a,b"):
        source.write_text(buffers.replace("a,c,b,c", args), encoding="utf-8")
        out, log = execute(CLC, "emit-c", source, "main", "--incremental", cache, ok=False)
        assert not out and "update-alias" in log and cache.read_bytes() == before, log
    assert "cache=unchanged" in emit(buffers, [], [], "main")

    # A slice carries its base, offset expression and literal width into
    # the caller's cache key. The buffer itself still owns every effect.
    slices = buffers.replace("buffer a[2]; buffer b[2]", "buffer a[4]; buffer b[4]")
    slices = slices.replace("[store,a,b,c] return store(a,c,b,c,3);",
                            "[] var i = 1; [store,a,b,c,i] return store(a[i,2],c,b[0,2],c,3);")
    emit(slices, [], ["main"], "main")
    main = json.loads(execute(CLC, "effects", source)[0])["functions"][-1]
    assert main["reads"] == ["a", "b", "c"] and main["writes"] == ["a", "b"]
    before = cache.read_bytes()
    for old, new, expected in [
        ("a[i,2]", "a[i,3]", "array-length"),
        ("buffer a[4]", "buffer a[1]", "array-length"),
        (",c,b[0,2]", ",b[1,2],b[0,2]", "update-alias"),
        ("b[0,2],c", "c[0,2],b[0,2]", "update-alias"),
        (",c,3)", ",c,a[i,2])", "slice-context"),
        ("a[i,2]", "a[store(a[0,2],c,b[0,2],c,3),2]", "update-context"),
        ("[store,a,b,c,i]", "[store,a,b,c]", "missing-dependency"),
        ("uses [store,a,b,c]", "uses [store,b,c]", "missing-dependency"),
    ]:
        source.write_text(slices.replace(old, new), encoding="utf-8")
        out, log = execute(CLC, "emit-c", source, "main", "--incremental", cache, ok=False)
        assert not out and expected in log and cache.read_bytes() == before, log
    assert "cache=unchanged" in emit(slices, [], [], "main")
    # Constant or equal-base adjacent windows need only range checks.
    fixed = slices.replace(",c,b[0,2]", ",b[2,2],b[0,2]")
    relative = fixed.replace("b[2,2],b[0,2]", "b[i+1,2],b[i-1,2]")
    for case in (fixed, relative):
        emit(case, [], ["main"], "main")
        assert b'cl_stop("update-alias")' not in execute(CLC, "emit-c", source, "main")[0]
        assert "cache=unchanged" in emit(case, [], [], "main")
    # Removing a write for a statically separated pair can reuse the caller.
    static_read = relative.replace("right[1]", "other[1]").replace("[right,x]", "[other,x]")
    emit(static_read, ["store"], ["store"], "main")
    emit(relative, ["store"], ["store"], "main")
    # A dynamic pair keeps its guard when the writable side flips. Moving
    # the write to a separate buffer must remove it and invalidate the caller.
    shared = fixed.replace("b[2,2]", "b[i+1,2]")
    emit(shared, [], ["main"], "main")
    assert b'((t[1]+2<=t[2]||t[2]+2<=t[1])?0:cl_stop("update-alias")),' in execute(
        CLC, "emit-c", source, "main")[0]
    mid = shared.replace("right[1]", "mid[1]").replace("[right,x]", "[mid,x]")
    emit(mid, ["store"], ["store"], "main")
    other = shared.replace("right[1]", "other[1]").replace("[right,x]", "[other,x]")
    emit(other, ["store"], ["store", "main"], "main")
    emit(shared, ["store"], ["store", "main"], "main")
    swapped = slices.replace("a[i,2],c,b[0,2]", "b[i,2],c,a[0,2]")
    emit(swapped, [], ["main"], "main")
    shifted = swapped.replace("b[i,2]", "b[i-1,2]")
    emit(shifted, [], ["main"], "main")
    wider = shifted.replace("left[2]:", "left[3]:").replace("b[i-1,2]", "b[i-1,3]")
    emit(wider, ["store"], ["store", "main"], "main")

    guarantees = (ROOT / "examples/guarantees.cl").read_text(encoding="utf-8")
    emit(guarantees, ["larger", "gap"], ["larger", "gap"], "gap")
    emit(guarantees.replace("a >= b ?", "a > b ?"), ["larger"], ["larger"], "gap")
    before = cache.read_bytes()
    for broken, expected in [
        (guarantees.replace("result >= a && ", ""), "intent-uniqueness-unproved"),
        (guarantees.replace("b <= result && ", ""), "intent-uniqueness-unproved"),
        (guarantees.replace("ensures result >= a && ", "allows "), "output-range"),
        (guarantees.replace("allows", "ensures"), "intent-uniqueness-unproved"),
        (guarantees.replace("fn larger", "unverified fn larger"), "output-range"),
        (guarantees.replace("result + x >= y", "result + x > y"), "proof-required"),
        (guarantees.replace("result + x >= y", "result + x >= y && (x < 90 || result > 0)"),
         "proof-required"),
    ]:
        source.write_text(broken, encoding="utf-8")
        out, log = execute(CLC, "emit-c", source, "gap", "--incremental", cache, ok=False)
        assert not out and expected in log and cache.read_bytes() == before, log

    # Same edges, different observable handle allocation. Invalidate only
    # the caller and reconstruct the writer when reusing its cached body.
    streamed = (ROOT / "examples/stream.cl").read_text(encoding="utf-8")
    ordinary = streamed.replace("stream put(", "put(")
    emit(ordinary, ["fieldLine"], ["fieldLine", "main"], "main", "z")
    emit(streamed, [], ["main"], "main", "w")
    assert "cache=unchanged" in emit(streamed, [], [], "main", "w")
    before = cache.read_bytes()
    for bad, error in ((streamed.replace("4094", "4095"), "string-length"),
                       (streamed.replace("#value + 2", "#value + 1"), "proof-required"),
                       (streamed.replace("ensures", "allows"), "stream-result"),
                       (streamed.replace("fn fieldLine", "unverified fn fieldLine"), "stream-result"),
                       (streamed.replace("[put,fieldLine,nargs,arg] stream", "[fieldLine,nargs,arg] stream"),
                        "missing-dependency put")):
        source.write_text(bad, encoding="utf-8")
        out, log = execute(CLC, "emit-c", source, "main", "--incremental", cache, ok=False)
        assert not out and error in log and cache.read_bytes() == before, log
    # A single caller can require both wrappers in either order. Nested
    # arguments to a streamed call return ordinary values, even on a hit.
    direct = next(line for line in streamed.splitlines() if "stream put(" in line)
    value = direct.replace("stream put(", "put(")
    for pair in ((direct, value), (value, direct)):
        emit(streamed.replace(direct, "\n".join(pair)), [], ["main"], "main", "zw")
    nested = streamed.replace('fieldLine("name",', 'fieldLine(fieldLine("a","b"),')
    emit(nested, [], ["main"], "main", "zw")
    assert "cache=unchanged" in emit(nested, [], [], "main", "zw")
    unused = streamed.split("unverified proc")[0] + "unverified proc main() uses [] { [] return 0; }"
    emit(unused, [], ["main"], "main", "")
    emit(ordinary, [], ["main"], "main", "z")

    # The unchanged raw caller uses the same C name for the procedure
    # and its checked replacement's boundary wrapper.
    caller = "unverified proc main() uses [step] { [step] return step(1); }"
    raw = "unverified proc step(x) uses [] { [x] return x+1; }\n"
    checked_step = """intent Step(x: 0..8) -> 1..9 { uses []; ensures result == x+1; }
proc step implements Step { [x] return x+1; }
"""
    emit(raw + caller, [], ["step", "main"], "main")
    emit(checked_step + caller, ["step"], ["step"], "main")
    emit(raw + caller, [], ["step"], "main")

    # Dependency order has no effect on generated C. Dropping an edge
    # must still be rejected before either reuse or publication.
    edges = """buffer a[1]; buffer b[1];
unverified proc main() uses [a,b] { [a,b] return a[0]+b[0]; }
"""
    emit(edges, [], ["main"], "main")
    before = cache.read_bytes()
    assert "cache=unchanged" in emit(edges.replace("[a,b]", "[b,a]"), [], [], "main")
    source.write_text(edges.replace("[a,b] return", "[b] return"))
    out, log = execute(CLC, "emit-c", source, "main", "--incremental", cache, ok=False)
    assert not out and "missing-dependency" in log and cache.read_bytes() == before, log
    emit(edges.replace("a[0]+b[0]", "b[0]+a[0]"), [], ["main"], "main")

    # Exercise the same path on the real compiler, including procedures.
    project = ROOT / "compiler/compiler.cl"
    compiler = execute(CLC, "source", project)[0].decode("utf-8")
    first, _ = execute(CLC, "emit-c", project, "main", "--incremental", cache)
    result, log = execute(CLC, "emit-c", project, "main", "--incremental", cache)
    assert result == first and "verified=0" in log and "emitted=0" in log, log
    # A wrong table index changes neither dependencies nor effects.
    # Its generated body must invalidate the independent check.
    sys.path.insert(0, str(ROOT / "tools"))
    from build import partition
    from audit_native import (check_join_preamble, check_format_output, check_argument_layout, check_contract_import, check_declarations, check_edge_index,
                              check_expression_storage, check_frame_access, check_graph_expression, check_literal_layout,
                              check_token_storage, check_unit_storage, check_trace_storage, check_value_arguments,
                              check_write_history, check_entry_witness, check_equation_projection,
                              check_copy_sources, check_order_search, check_product_evidence, check_propagation, check_windows,
                              check_interval_calls, check_range_flow, check_term_evidence)
    original = {}
    normalized = result.replace(b"\r\n", b"\n")
    partition(normalized, original)
    # The lock requires all checked bodies, including those without a
    # wrapper. Separately, every raw reference must have its own target.
    for kind, symbol in ((b"long long", b"f_wordByte"), (b"V", b"z_digit")):
        signature = b"static " + kind + b" " + symbol + b"("
        assert normalized.count(signature) == 1
        damaged = normalized.replace(signature, b"static " + kind + b" z_missing(")
        try:
            partition(damaged, {})
        except ValueError as exc:
            assert symbol.decode() in str(exc), exc
        else:
            raise AssertionError("accepted missing compiler symbol " + str(symbol))
    specs = {row["fn"]: row for row in json.loads((ROOT / "compiler/contracts.json").read_bytes())["contracts"]}
    check_join_preamble(normalized, specs["emitJoin"], specs["emitSpan"])
    # The preamble sits outside all function bodies. A changed byte
    # must still invalidate the native audit before units can be reused.
    for old, new in ((b"n < 4096 && *b", b"n <= 4096 && *b"), (b"start < end", b"start <= end")):
        broken = normalized.replace(old, new, 1)
        damaged = {}
        partition(broken, damaged)
        assert [k for k in original if damaged[k] != original[k]] == ["header"]
        try:
            check_join_preamble(broken, specs["emitJoin"], specs["emitSpan"])
        except ValueError as exc:
            assert "preamble" in str(exc)
        else:
            raise AssertionError("damaged string preamble accepted")
    pairs = "".join(f"{abs(n):02d}" for n in range(-99, 100))
    for owner, old, new, audit, error in [
        ("checkBlock", "checkBlock(f, no[i], n) && left", "left && checkBlock(f, no[i], n)",
         check_edge_index, "incorrect branch traversal"),
        ("checkProcs", "builtin(key, len(key), builtinNames)", "builtin(key, len(0 * key), builtinNames)",
         check_edge_index, "wrong name order, reservation or dependency closure"),
        ("main", "!(status) && incremental[0]", "status && incremental[0]",
         check_format_output, "incorrect cache publication"),
        ("checkBlock", "slot[root] = 1;", "slot[root] = 0;", check_format_output, "incorrect stream binding"),
        ("moduleSignature", "updateCount[p], mode", "updateCount[j], mode",
         check_format_output, "incorrect parameter type"),
        ("emitProcs", "emitModule(g, 4);", "emitModule(g, 3);", check_format_output, "incorrect writer selection"),
        ("moduleHeader", "var writes = writeCount[s];", "var writes = writeCount[0 * s];",
         check_format_output, "incorrect parameter layout"),
        ("emitProcs", "boundaryUse[g] % 2", "boundaryUse[g] / 2", check_format_output, "incorrect writer selection"),
        ("readCell", 'rejoinParts("-", end, joinCut, at, 0)', 'rejoinParts("-", width, joinCut, at, 0)',
         check_windows, "incorrect window binding"),
        ("readCell", '"ends", outerPos, outerEnd', '"ends", outerEnd, outerPos',
         check_windows, "incorrect window binding"),
        ("readCell", "sameTermOperand(end, limitRow, 0)", "sameTermOperand(pos, limitRow, 0)",
         check_windows, "incorrect window binding"),
        ("bindName", '(ctx == -1) && (name == "result")', '(ctx == 0) && (name == "result")',
         check_edge_index, "incorrect reference or dependency"),
        ("readCell", "var sourceId = literalId(lo[text], hi[text], strings[1]);",
         "var sourceId = literalId(lo[text], lo[text] + 0 * hi[text], strings[1]);",
         check_windows, "incorrect window binding"),
        ("readCell", "spanText(sourceId, lo[pos], lo[end])", "spanText(sourceId, lo[end], lo[pos])",
         check_windows, "incorrect window binding"),
        ("showExpr", 'literalEnd(code, "01234567")', 'literalEnd(1 + 0 * code, "01234567")',
         check_format_output, "incorrect C literal output"),
        ("showBlock", "(j ? rankDeps[i] : invDeps[i])", "(j ? invDeps[i] : rankDeps[i])",
         check_format_output, "incorrect expression, proof or branch"),
        ("showBlock", "part(lead, 0, indent(d))", "part(lead, 1, indent(d))",
         check_format_output, "wrong indentation"),
        ("reportProcs", "reportIndex(i, n, schedule[i])", "reportIndex(i, n, schedule[0 * i])",
         check_format_output, "incorrect report output"),
        ("invoke", "frameArgument(env[argumentSlot(frame, j), 1]",
         "frameArgument(env[argumentSlot(0 * frame, j), 1]", check_frame_access, "incorrect frame or slot"),
        ("traceEmit", "traceDictionary(0, 2);", "traceDictionary(0, 0);",
         check_trace_storage, "stale site state"),
        ("boundary", "rangeGuard(lower[p], upper[p])", "rangeGuard(upper[p], lower[p])",
         check_argument_layout, "incorrect argument guards"),
        ("offsetEvidence", "offsetRow(rule, 1, a, b, u, w)", "offsetRow(rule, 1, a, b, w, u)",
         check_product_evidence, "incorrect offset evidence"),
        ("add", "offsetEvidence(a, b, k, 0)", "offsetEvidence(b, a, k, 0)",
         check_product_evidence, "incorrect sum evidence"),
        ("multiply", "productRadius(lo[d], hi[d])", "productRadius(hi[d], lo[d])",
         check_product_evidence, "incorrect product evidence"),
        ("divide", "divisionEnd(xl, xh, yl, yh, 2), 0)", "divisionEnd(xl, xh, yl, yh, 0), 0)",
         check_term_evidence, "incorrect division or remainder range"),
        ("divide", "hi[exactRow, 1]", "hi[exactRow + 1, 1]", check_term_evidence, "missing or incorrect division guard"),
        ("unpackDigit", "sameTermOperand(digitRow, y, -1)", "sameTermOperand(digitRow, digitRow, -1)",
         check_term_evidence, "incorrect factor or residual evidence"),
        ("rejoinParts", "copyVal(v, 0)", "copyVal(v, 1)",
         check_copy_sources, "incorrect copy source or destination"),
        ("symbolic", "val[e]) : val[e]), 0, 2)", "val[e]) : val[e]), 0, 0)",
         check_interval_calls, "incorrect interval source"),
        ("proveLoans", "interval(w, 0, 2)", "interval(w, 0, 1)",
         check_interval_calls, "incorrect interval source"),
        ("interval", "identity[v, 1], v);", "identity[v, 1], v - 1);",
         check_term_evidence, "stale symbolic row"),
        ("interval", "a, b, mode);", "b, a, mode);",
         check_term_evidence, "stale symbolic row"),
        ("copyVal", "reserveCopy(top, a, requested)", "reserveCopy(top, requested, a)",
         check_term_evidence, "mixed symbolic rows"),
        ("sortFn", "includePeak(f, peakCells[f], peakCells[g])", "includePeak(g, peakCells[f], peakCells[g])",
         check_edge_index, "incorrect call schedule or frame peak"),
        ("sortFn", "intentName[seen[d]]", "intentName[seen[0 * d]]",
         check_edge_index, "incorrect call schedule or frame peak"),
        ("sortFn", "peakCells[visitParent[f], 1]", "peakCells[0 * visitParent[f], 1]",
         check_edge_index, "incorrect call schedule or frame peak"),
        ("bindFlow", "cellsUsed[f, 1]", "cellsUsed[0 * f, 1]",
         check_edge_index, "incorrect local frame peak"),
        ("bindFlow", "transition(slot[l, 1], target[l, 1]", "transition(slot[l, 1], target[0 * l, 1]",
         check_edge_index, "incorrect target selection"),
        ("bindFlow", "localGate(writeRoot, i, k, width,", "localGate(writeRoot, i, k, 0 * width,",
         check_edge_index, "wrong call update context"),
        ("effectRecord", "num(peakCells[f]);", "num(peakCells[0 * f]);",
         check_edge_index, "incorrect frame peak"),
        ("proveWindow", "windowPrefix(lo[extra], hi[extra])", "windowPrefix(lo[extra], hi[0 * extra])",
         check_windows, "incorrect window proof"),
        ("proveWindow", "windowRoom(lo[room], hi[room], needed)", "windowRoom(hi[room], lo[room], needed)",
         check_windows, "incorrect window proof"),
        ("symbolicCall", "symbolicView(target[child[((e * 8) + j)]]", "symbolicView(target[child[((e * 8) + 0)]]",
         check_contract_import, "incorrect symbolic view argument"),
        ("proveLoans", "viewOwner(env[(base + i)])", "viewOwner(env[(base + 0 * i + j)])",
         check_windows, "incorrect view disjointness"),
        ("proveLoans", "add(y, interval(w, 0, 2)", "add(x, interval(w, 0, 2)",
         check_windows, "incorrect view disjointness"),
        ("readCell", "add(viewOffset(binding), x, 0, loc[e])", "add(viewOffset(binding), x, 1, loc[e])",
         check_windows, "incorrect window binding"),
        ("add", "(mode ? mode : 1)", "(mode ? mode : -1)",
         check_product_evidence, "incorrect sum evidence"),
        ("applyUpdate", "viewOffset(env[(base + (p % 8))])", "viewOffset(env[(base + (p % 7))])",
         check_write_history, "incorrect entry expression or offset"),
        ("applyUpdate", "env[(base + j)]", "env[(base + 0 * j)]",
         check_write_history, "incorrect forwarded write"),
        ("readCell", "proveWindow(e, frame)", "proveWindow(e, 0 * frame)",
         check_windows, "incorrect window binding"),
        ("knownOrder", "followAffine(joined, origin[dest], origin[goal], equalityOnly)",
         "followAffine(joined, origin[goal], origin[dest], equalityOnly)", check_order_search, "incorrect order search"),
        ("knownOrder", "delta[(dest * 16), 16], delta[(goal * 16), 16]",
         "delta[(dest * 16), 16], delta[(dest * 16), 16]", check_order_search, "incorrect order search"),
        ("knownOrder", "sameTermOperand(from, x, matchMode)",
         "sameTermOperand(from, x, 0)",
         check_order_search, "incorrect order search"),
        ("knownOrder", "matchBases(opaque[a], opaque[b], 0, 0)) && sameTerms",
         "matchBases(opaque[a], opaque[b], 0, 0)) || sameTerms", check_order_search, "incorrect order search"),
        ("inRange", "knownOrder(v, 0, 0)", "knownOrder(v, 0, 1)", check_range_flow, "incorrect range projection"),
        ("refineOrder", "orderRoute(identity[v], identity[x], identity[y])",
         "orderRoute(identity[v], identity[y], identity[x])", check_contract_import, "invalid endpoint exclusion"),
        ("refineOrder", "((route < 0) ? x : y)", "((route > 0) ? x : y)",
         check_contract_import, "invalid endpoint exclusion"),
        ("refineOrder", "fixedEnd(x, y, lo[x], hi[x],", "fixedEnd(x, y, lo[x], lo[x],",
         check_contract_import, "invalid endpoint exclusion"),
        ("knownOrder", "var base = (flip ? a : b);", "var base = (flip ? b : a);",
         check_order_search, "incorrect order search"),
        ("knownOrder", 'stepOrder((formKind[source] == "-"),', 'stepOrder((formKind[source] == "+"),',
         check_order_search, "incorrect order search"),
        ("offsetEvidence", "unitStep(lo[b], hi[b])", "unitStep(lo[b], hi[a])",
         check_product_evidence, "incorrect offset evidence"),
        ("offsetEvidence", "knownOrder(abs(shifted), wanted, 0)", "knownOrder(wanted, abs(shifted), 0)",
         check_product_evidence, "incorrect offset evidence"),
        ("compareValues", "hi[add(a, b, -1, at)] < 0", "hi[add(a, b, -1, at)] <= 0",
         check_contract_import, "wrong reduced comparison"),
        ("knownOrder", "mergeOrder(inclusive, orderSeen[j], side, joined, reverse, atGoal)",
         "mergeOrder(inclusive, orderSeen[j], joined, side, reverse, atGoal)",
         check_order_search, "incorrect order search"),
        ("knownOrder", "orderEndpoint(orderSide[0, 1], x, y,", "orderEndpoint(orderSide[1, 1], x, y,",
         check_order_search, "incorrect order search"),
        ("knownOrder", "(reverse ? leftLo : lo[b]), (reverse ? leftHi : hi[b])",
         "(reverse ? leftHi : lo[b]), (reverse ? leftLo : hi[b])", check_order_search, "incorrect order search"),
        ("knownOrder", "nextWalk(reverse, fromB, equalityOnly, tail)",
         "nextWalk(reverse, equalityOnly, fromB, tail)", check_order_search, "incorrect order search"),
        ("offsetEvidence", "mergeRange(best, way, 0)", "mergeRange(best, way, 1)",
         check_product_evidence, "incorrect offset evidence"),
        ("symbolic", "? -(endsB) : 0", "? endsB : 0",
         check_term_evidence, "inconsistent arithmetic evidence"),
        ("symbolic", "readCell(e, frame, a, b)", "readCell(e, frame, b, a)",
         check_term_evidence, "inconsistent arithmetic evidence"),
        ("symbolic", "knownOrder(stop, limit, 0)", "knownOrder(limit, stop, 0)",
         check_term_evidence, "inconsistent arithmetic evidence"),
        ("symbolic", "knownOrder(y, endsA, 0)", "knownOrder(endsA, y, 0)",
         check_term_evidence, "inconsistent arithmetic evidence"),
        ("propagateEntry", "inverseEnd(lo[x], hi[x], lo[right], hi[right], diff, 0)",
         "inverseEnd(lo[x], hi[x], lo[right], hi[right], diff, 1)",
         check_propagation, "incorrect entry projection"),
        ("applyValue", '((k == "neg") ? 0 : x), y, 1)', '((k == "neg") ? 0 : x), y, 0)',
         check_unit_storage, "incorrect concrete operands or dispatch"),
        ("evaluateGuard", ' + (k != "neg"))]], activeWidth[0]', ' + (k == "neg"))]], activeWidth[0]',
         check_entry_witness, "incorrect concrete evaluation"),
        ("entryWitness", "return (changed && confirmEntry(n, s, 0));",
         "return (changed || confirmEntry(n, s, 0));", check_entry_witness, "unconfirmed candidate"),
        ("confirmEntry", "spanText(sample, (index + len(patch)), width)",
         "spanText(sample, (index + len(sample)), width)", check_entry_witness, "missing concrete precondition"),
        ("entryWitness", "trialPart(termTrial[(parent - 1)],", "trialPart(termTrial[parent],",
         check_entry_witness, "unconfirmed candidate"),
        ("entryWitness", "entryValue(origin[i],", "entryValue(origin[i * 0],",
         check_entry_witness, "incorrect affine evaluation"),
        ("compareValues", "sameTermOperand(a, b, 2)", "sameTermOperand(b, a, 2)",
         check_contract_import, "wrong offset comparison"),
        ("arithmeticTerm", "shiftBase(source, owner, offset)", "shiftBase(owner, source, offset)",
         check_term_evidence, "incorrect normalization"),
        ("sameTermOperand", "request, total, proof);", "request, total, 4 - proof);",
         check_term_evidence, "unproved operand equality"),
        ("compareValues", "entryOrder(k, collecting[0],", "entryOrder(k, collecting[0] * 0,",
         check_contract_import, "wrong comparison choice"),
        ("inRange", "projectionPair(residualRow, remaining,", "projectionPair(residualRow, 0 * remaining,",
         check_range_flow, "incorrect range projection"),
        ("refine", "lowerEnvelope(residualRow), (weight * direction[j]), 0);",
         "lowerEnvelope(residualRow), (weight * direction[j]), 1);",
         check_range_flow, "incorrect range projection"),
        ("symbolic", "var ordered = (slot[e] == 2);", "var ordered = (slot[e] == 1);",
         check_write_history, "incorrect initial guard comparison"),
        ("proveLoop", "loopTurn(mode, remaining,", "loopTurn(mode, remaining * 0,",
         check_write_history, "incorrect loop proof"),
        ("bindBranches", "left, right, j, first, n, f);", "left, right, j, first, n, 1 + 0 * f);",
         check_edge_index, "incorrect state transfer"),
        ("bindBranches", "loopPlan(prior, loanCount[0],", "loopPlan(prior, loanCount[0] * 0,",
         check_write_history, "incomplete loop write summary"),
        ("checkStore", "regionCount[1, 1],", "regionCount[2, 1],",
         check_write_history, "incorrect direct store"),
        ("entryWitness", "projectEquations(a, b, 0, n)", "projectEquations(a, b, 2, n)",
         check_entry_witness, "incorrect equation pairs"),
        ("projectEquations", "var proof = (k == 2)", "var proof = (k == 0)",
         check_equation_projection, "incomplete affine basis"),
        ("projectEquations", "witnessProduct(bx, u)", "witnessProduct(-bx, u)",
         check_equation_projection, "incorrect determinant"),
        ("projectEquations", "var commit = (used == 1)", "var commit = (used != 1)",
         check_equation_projection, "unsupported range restriction"),
        ("matchCell", "rootMatch(identity[x], identity[y]", "rootMatch(identity[x], identity[x]",
         check_equation_projection, "incorrect refined index identity"),
        ("havocBlock", "argIndex, count[e]", "argIndex * 0, count[e]", check_write_history, "incorrect loop range"),
        ("havocBlock", "regionHistory[regionCount[0], 1]", "regionHistory[0 * regionCount[0], 1]",
         check_write_history, "incorrect loop range"),
        ("storedCell", "historyFirst(entry)", "historyFirst(entry + 1)",
         check_write_history, "incorrect history lookup"),
        ("checkBox", "var pivot = facts[2];", "var pivot = facts[1];",
         check_contract_import, "incorrect replay prefix"),
        ("identical", "child[(b * 8), 3]", "child[(a * 8), 3]",
         check_contract_import, "incorrect structural comparison"),
        ("identical", "count[b], slot[a], slot[b]", "count[b], slot[a], slot[a]",
         check_contract_import, "incorrect structural comparison"),
        ("readDeclaration", "intentLine[id, 1]", "intentLine[0 * id, 1]",
         check_declarations, "incorrect symbol registration"),
        ("graphProcs", "bufLine[b, 1]", "bufLine[0 * b, 1]",
         check_declarations, "incorrect symbol registration"),
        ("readClause", "parameter[(s * 8), 8]", "parameter[((s - 1) * 8), 8]",
         check_write_history, "incorrect write declaration"),
        ("graphFn", "var s = readDeclaration(1);", "var s = readDeclaration(0);",
         check_declarations, "incorrect declaration namespace"),
        ("guardedFactor", "guardChild(child[(e * 8), 3], e, kind, 1, test)",
         "guardChild(child[(e * 8), 3], e, kind, 1, -test)",
         check_contract_import, "incorrect zero hypothesis"),
        ("guardedFactor", "guardBranch(kind, test,", "guardBranch(kind, -test,",
         check_contract_import, "incorrect zero hypothesis"),
        ("isolate", "slot[basis], inputs[s]", "slot[basis], inputs[s] * 0",
         check_contract_import, "incorrect guarded cancellation"),
        ("guardedFactor", "identical(a, left) && identical(b, right)",
         "identical(a, left) && identical(a, right)", check_contract_import, "incorrect zero hypothesis"),
        ("isolate", "guardedFactor(pre[s], basis) < 0", "guardedFactor(pre[s], basis) <= 0",
         check_contract_import, "incorrect guarded cancellation"),
        ("symbolicCall", "symbolic(pre[s], base, 0)", "symbolic(pre[s], base, 1)",
         check_contract_import, "incorrect guard demand"),
        ("symbolic", "count[e]), demand) : 0", "count[e]), demand) : 1",
         check_contract_import, "incorrect guard demand"),
        ("compareValues", "demandEnd(last, priorFirst, (demand > 0)",
         "demandEnd(last, priorFirst, (demand < 0)", check_contract_import, "wrong comparison choice"),
        ("checkBox", "identical(eq, returned)", "identical(returned, returned)",
         check_contract_import, "incorrect definition shortcut"),
        ("checkPath", "proveUpdate(s);", "proveUpdate(s * 0);",
         check_contract_import, "missing result safety check"),
        ("procExpr", 'advanceTemp(next, (op[b] == "id"), target[b])',
         'advanceTemp(next, (op[b] == "id"), target[0 * b])',
         check_literal_layout, "incorrect temporary order"),
        ("procExpr", 'advanceTemp(left, (op[a] == "id"), target[a])',
         'advanceTemp(left, (op[a] == "id"), target[0 * a])',
         check_literal_layout, "incorrect temporary order"),
        ("bindFlow", "executable(after[i], statementAfter[after[i]])",
         "executable(after[i], statementAfter[i])", check_edge_index, "wrong flow continuation"),
        ("procExpr", "return showExpr(e, 2);", "return showExpr(e, 1);",
         check_expression_storage, "incorrect numeric literal forwarding"),
        ("showExpr", "showExpr(child[((e * 8) + j)], ((mode == 3) ? 2 : mode))", "showExpr(child[((e * 8) + 0 * j)], ((mode == 3) ? 2 : mode))",
         check_graph_expression, "incorrect graph expression serialization"),
        ("showExpr", f'showNumber(v, mode, "{pairs}")', f'showNumber(v, mode, "{pairs[:-1]}0")',
         check_graph_expression, "incorrect integer output mode or value"),
        ("memberPath", "memberStep(first, byte(name, i))", "memberStep(first, byte(name, i + 1))",
         check_token_storage, "incorrect member scan"),
        ("manifest", "memberPath(directory, readWord(-1), 1)", "memberPath(directory, readWord(-1), 0)",
         check_token_storage, "incorrect project member binding"),
        ("lex", "symbolWidth(c, byte(src, i), mode)", "symbolWidth(c, byte(src, i + 1), mode)",
         check_token_storage, "incorrect token scan"),
        ("readWord", "tokens[nextToken(cursor, currentToken)], request, used)",
         "tokens[nextToken(cursor, currentToken)], 0 * request, used)",
         check_token_storage, "incorrect token match or consumption"),
        ("readWord", "(value < 0)", "(value <= 0)", check_token_storage, "incorrect token match or consumption"),
        ("field", 'need(lead);', 'need(lead == 0 ? 1 : lead);', check_token_storage, "invalid syntax request"),
        ("measure", "slot[e] = textOp;", "slot[e] = textOp == 2 ? 1 : textOp;",
         check_unit_storage, "incorrect expression unit"),
        ("measure", "(textOp == 3)", "(textOp == 1)", check_unit_storage, "incorrect expression unit"),
        ("bounds", "paramUnit[p, 1], lowBound", "paramUnit[s, 1], lowBound", check_unit_storage, "incorrect declared interval"),
        ("dimension", 'readWord("*") ? 1', 'readWord("*") ? -1', check_unit_storage, "incorrect declared unit scale"),
        ("readRange", "readWord(0);", 'readWord("string");', check_token_storage, "incorrect unconditional token reads"),
        ("readWord", "nameStep(used, byte(tokenText(currentToken[0]), used), 1)",
         "nameStep(used, byte(tokenText(currentToken[0]), used), 0)",
         check_token_storage, "incorrect identifier validation"),
        ("lex", "nameStep(used, byte(src, i), 0)", "nameStep(used, byte(src, i), 1)",
         check_token_storage, "incorrect token scan"),
        ("parseFactors", "factorSign(text, factorState[3], scaleBy)", "factorSign(text, factorState[2], scaleBy)",
         check_unit_storage, "incorrect unit factor name or scale"),
        ("parseFactors", "exponent[j, 1]", "exponent[0 * j, 1]",
         check_unit_storage, "incorrect signed factor insertion"),
        ("readDeclaration", "readWord(-2)", "readWord(-1)", check_graph_expression, "incorrect word input mode"),
        ("integer", "quoteInteger(x)", "quoteInteger(x + 1)",
         check_graph_expression, "incorrect graph integer input"),
        ("integer", "decimalStep(x, byte(raw, i), neg)", "decimalStep(x, byte(raw, i + 1), neg)",
         check_graph_expression, "incorrect graph integer input"),
        ("integer", "return decimalValue(x, neg);", "return decimalValue(x, !(neg));",
         check_graph_expression, "incorrect graph integer input"),
        ("loadProgram", "integer(3)", "integer(0)", check_graph_expression, "incorrect integer input mode"),
        ("boundary", f'showNumber(lower[p], 2, "{pairs}")', f'showNumber(lower[p], 1, "{pairs}")',
         check_graph_expression, "incorrect integer output mode or value"),
        ("boundary", "entryOffset(1, j,", "entryOffset(1, (j + 1),",
         check_argument_layout, "incorrect argument guards"),
        ("showRange", f'showNumber(varHi[i], json, "{pairs}")', f'showNumber(varHi[i], !json, "{pairs}")',
         check_graph_expression, "incorrect integer output mode or value"),
        ("showSource", "((s * 16) + j)", "((s * 8) + j)",
         check_format_output, "inconsistent graph or source traversal"),
        ("bindBuffers", "loanTerms[(8 + j)] = shift;", "loanTerms[(7 + j)] = shift;",
         check_literal_layout, "incorrect slice arguments"),
        ("planGuards", "loanTerms[(8 + j)], leftWidth, rightWidth", "loanTerms[(8 + i)], leftWidth, rightWidth",
         check_literal_layout, "incorrect slice guards"),
        ("planGuards", "guardPairs[site, 1]", "guardPairs[e, 1]",
         check_literal_layout, "incorrect slice guards"),
        ("bodyKey", "[d] d = (d + 1);", "[edge,d] d = edge[d];",
         check_literal_layout, "incorrect string dependency traversal"),
        ("bodyKey", "(i <= lastGuard[f])", "(i < lastGuard[f])",
         check_literal_layout, "incorrect slice guard key"),
        ("contracts", "(right < mid)", "(right <= mid)", check_format_output, "incorrect sorted contract order"),
        ("summarize", "pending[tail, 1]", "pending[tail * 0, 1]",
         check_trace_storage, "wrong reachable dependency traversal"),
        ("summarize", "callMask(((key - 1) % 32))", "callMask((key % 32))",
         check_trace_storage, "wrong reachable dependency traversal"),
        ("enforce", "exempt[f]", "exempt[f * 0]", check_trace_storage, "wrong strict exemption gate"),
        ("enforce", "projectPolicy[1, 2]", "projectPolicy[0, 2]", check_trace_storage, "wrong baseline comparison"),
        ("enforce", "reportProcs(3);", "reportProcs(1);", check_trace_storage, "wrong baseline comparison"),
        ("emitModule", "isExempt(reached[i], i,", "isExempt(reached[i * 0], i,",
         check_trace_storage, "wrong module exemption gate"),
        ("showEffects", "traceCalls[j]", "traceCalls[0 * j]",
         check_trace_storage, "wrong reachable builtin or exemption list"),
        ("bindName", "orderedUse[f, 1]", "orderedUse[0 * f, 1]", check_edge_index, "incorrect reference or dependency"),
        ("bindName", "graphTag(k)), j, bits)", "graphTag(k)), bits, j)",
         check_edge_index, "incorrect operator typing"),
        ("bindName", "varHi[expected], indexUnit[d]", "varHi[d], indexUnit[d]",
         check_edge_index, "incorrect reference or dependency"),
        ("bindName", "referenceMark(ctx, (g != 0), slot[e])", "referenceMark(ctx, (g == 0), slot[e])",
         check_edge_index, "incorrect reference or dependency"),
        ("bindName", "referenceView(ctx, arity[f], slot[e], declSlot[slot[e]])",
         "referenceView(ctx, arity[f], slot[e], declSlot[0 * slot[e]])",
         check_edge_index, "incorrect reference or dependency"),
        ("bindName", "referenceScope(ctx, arity[f], nodeCount[f], flowScope[0],",
         "referenceScope(ctx, arity[f], nodeCount[f], 1 + flowScope[0],",
         check_edge_index, "incorrect reference or dependency"),
        ("has", "scanEdge(list, d, edge[d], name, seen[d], edgeWindow[owner])",
         "scanEdge(list, d, edge[d], name, seen[0], edgeWindow[owner])",
         check_edge_index, "incorrect dependency window"),
        ("has", "indexedEdge(edgeIndex[name], owner, list, edgeWindow, d, stop)",
         "indexedEdge(edgeIndex[name], owner, list, edgeWindow, d, stop + 1)",
         check_edge_index, "incorrect dependency window"),
        ("add", "sameTermOperand(a, b, -1)", "sameTermOperand(a, a + 0 * b, -1)",
         check_value_arguments, "incorrect symbolic value arguments"),
    ]:
        # The same value comparison appears in several procedures.
        start = compiler.index(f"unverified proc {owner}(")
        end = compiler.index("\n}", start)
        assert compiler.count(old, start, end) == 1, owner
        changed = compiler[:start] + compiler[start:end].replace(old, new) + compiler[end:]
        source.write_text(changed, encoding="utf-8")
        emitted, log = execute(CLC, "emit-c", source, "main", "--incremental", cache)
        assert "emitted=1 " in log and "emit " + owner in log, log
        altered = {}
        partition(emitted.replace(b"\r\n", b"\n"), altered)
        assert [k for k in original if altered[k] != original[k]] == ["z_" + owner]
        graph = json.loads(execute(CLC, "graph", source)[0])
        try:
            if audit in (check_expression_storage, check_token_storage, check_unit_storage):
                audit(graph["procedures"], dict(graph["buffers"]))
            elif audit in (check_argument_layout, check_trace_storage, check_product_evidence):
                audit(graph["procedures"], graph["functions"])
            else:
                audit(graph["procedures"])
        except ValueError as exc:
            assert owner + ": " + error in str(exc), exc
        else:
            raise AssertionError("accepted incorrect table index in " + owner)
        emit(compiler, [], [owner], "main")
    emit(compiler.replace("Optional suffix:", "Optional argument:"), [], ["main"], "main")
    assert cache.stat().st_size < 2 * 1024 * 1024


def verify_module_reuse(work):
    src, cache = work / "module.cl", work / "module.clcache"
    flags = ["--incremental", cache]
    module = [CLC, "emit-module", src, "c"]
    program = """intent A(x: 0..10) -> 0..10 { uses []; ensures result == x; }
unverified fn a implements A { return [x] = x; }
intent B(x: 0..10) -> 0..10 { uses []; allows result >= x; }
fn b implements B { return [x] = x; }
intent C(x: 0..10) -> 0..10 { uses [B]; allows result >= x; }
fn c implements C { return [b,x] = b(x); }"""
    src.write_text(program)
    execute(*module, *flags)
    assert execute(CLC, "run", src, "c", "4", *flags)[0].strip() == b"4"

    # Move B's result to its last possible slot and change its concrete
    # answer. C's proof must depend only on the unchanged relation.
    chain = "".join(f"let t{i} [t{i-1}] = t{i-1}; " for i in range(1, 31))
    expanded = program.replace("fn b implements B { return [x] = x;",
                               "fn b implements B { let t0 [x] = x; " + chain + "return [t30] = 10 - t30 * 0;")
    src.write_text(expanded)
    code, log = execute(*module, *flags)
    assert code == execute(*module)[0] and "verified=1 proof_hits=2 emitted=1 code_hits=1" in log, log
    assert "verify b" in log and "emit b" in log
    assert execute(CLC, "run", src, "c", "4", *flags)[0].strip() == b"10"

    # A becomes reachable through B. A normal check can cache this graph,
    # but a module must still reject it, even with all proofs cached.
    linked = expanded.replace("uses []; allows", "uses [A]; allows").replace(
        "let t0 [x] = x;", "let t0 [x,a] = a(x);")
    src.write_text(linked)
    cold, error = execute(*module, ok=False)
    assert not cold and "unverified-forbidden a" in error
    for expected in (["b"], []):
        stable = cache.read_bytes()
        code, log = execute(*module, *flags, ok=False)
        assert not code and "unverified-forbidden a" in log, log
        assert [s[7:] for s in log.splitlines() if s.startswith("verify ")] == expected, log
        assert cache.read_bytes() == stable
        if expected:
            assert "verified=1 proof_hits=2" in execute(CLC, "check", src, *flags)[1]


def verify_choice_reuse(work):
    src, cache = work / "choice.cl", work / "choice.clcache"
    run = [CLC, "run", src, "relay", "2", "5", "8"]
    warm = [*run, "--incremental", cache]
    program = """intent Pick(a: 0..9, b: 0..9, c: 0..9, d: 0..9) -> 0..9 {
    uses []; allows result == a || result == b || result == c;
}
fn pick implements Pick { return [a] = a; }
intent Relay(x: 0..9, y: 0..9, z: 0..9) -> 0..9 {
    uses [Pick]; allows result == x || result == y || result == z;
}
fn relay implements Relay { return [pick,x,y,z] = pick(x,y,z,0); }"""
    src.write_text(program)
    assert execute(*warm)[0].strip() == b"2"
    changed = program.replace("return [a] = a;", "return [c] = c;")
    src.write_text(changed)
    out, log = execute(*warm)
    assert out == execute(*run)[0] and out.strip() == b"8"
    assert "verify pick" in log and "verified=1 proof_hits=1" in log, log

    # The implementation still returns c, but the fourth option permits
    # a value outside Relay's set. Its cached proof is no longer valid.
    stable = cache.read_bytes()
    src.write_text(changed.replace("result == c;", "result == c || result == d;"))
    out, log = execute(*warm, ok=False)
    assert not out and "verify relay" in log and "proof-required Relay" in log, log
    assert cache.read_bytes() == stable
    src.write_text(changed)
    out, log = execute(*warm)
    assert out.strip() == b"8" and "proof_hits=2" in log and "cache=unchanged" in log, log

    # After collecting three symbolic rows, reduce a pair in reverse slot
    # order. Slot zero has no bound and must not enter the active prefix.
    pair = changed + """
intent High(x: 0..9, y: 0..9, z: 0..9) -> 0..9 {
    uses []; ensures result >= y && z <= result && (result == z || result == y);
}
fn high implements High { return [y,z] = y > z ? y : z; }"""
    src.write_text(pair)
    cold = [CLC, "run", src, "high", "9", "5", "8"]
    warm = [*cold, "--incremental", cache]
    assert execute(*cold)[0].strip() == b"8"
    out, log = execute(*warm)
    assert out.strip() == b"8" and "verified=1 proof_hits=2" in log, log
    stable = cache.read_bytes(), cache.stat().st_mtime_ns
    src.write_text(pair.replace("z <= result && ", ""))
    for command in (cold, warm):
        out, log = execute(*command, ok=False)
        assert not out and "intent-uniqueness-unproved High" in log, log
        if command == warm:
            assert [s for s in log.splitlines() if s.startswith("verify ")] == ["verify high"], log
    src.write_text(pair)
    out, log = execute(*warm)
    assert out.strip() == b"8" and "proof_hits=3" in log and "cache=unchanged" in log, log
    assert (cache.read_bytes(), cache.stat().st_mtime_ns) == stable


def check_entry_edits(work, entry, program, edits):
    src, cache = work / f"{entry}.cl", work / f"{entry}.clcache"
    cold = [CLC, "emit-c", src, entry, "--strict"]
    warm = [*cold, "--incremental", cache]
    src.write_text(program)
    expected = execute(*cold)[0]
    assert execute(*warm)[0] == expected
    stable = cache.read_bytes()
    for invalid, reason in edits:
        src.write_text(invalid)
        for command in (warm, cold):
            out, log = execute(*command, ok=False)
            assert not out and reason in log and cache.read_bytes() == stable, log
    src.write_text(program)
    out, log = execute(*warm)
    assert out == expected and "proof_hits=1 emitted=0 code_hits=1 cache=unchanged" in log, log


def verify_entry_witness(work):
    # The equations force (2, 4). The remaining guard still needs checking,
    # and a witness with z = 0 cannot restrict z or exclude a different arm.
    guard = "2*x + 3*y == 16 && 4*x + 5*y == 28 && x*y == 8"
    program = f"""intent Pair(x: 0..10, y: 0..10, z: 0..10) -> 0..0 {{
    uses []; requires {guard}; ensures result == 0;
}}
proc pair implements Pair {{
    [x,y] assert x*y > 0;
    [] return 0;
}}"""
    check_entry_edits(work, "pair", program, [
        (program.replace("x*y == 8", "x*y == 7"), "domain-unproved Pair"),
        (program.replace("[x,y] assert x*y > 0", "[z] assert z == 0"), "assertion"),
        (program.replace(guard, f"({guard}) || (x == 0 && y == 0)"), "assertion")])

    # A feasible digit is a witness for existence only. It cannot
    # eliminate the other numbers with the same low digit.
    digits = """intent Digit(x: 0..100) -> 0..100 {
    uses []; requires x % 10 == 5; ensures result == x;
}
fn digit implements Digit { return [x] = x; }"""
    check_entry_edits(work, "digit", digits, [
        (digits.replace("0..100", "0..4", 1), "empty-domain Digit"),
        (digits.replace("return [x] = x;", "return [] = 5;"), "proof-required Digit"),
        (digits.replace("x % 10 == 5", "x % 10 == 5 && x % 5 == 2"), "domain-unproved Digit")])


def verify_read_hints(work):
    # Fill all 1,024 snapshot slots, then read the final cell often
    # enough that a fresh full scan on every read would exceed the budget.
    src, cache = work / "hints.cl", work / "hints.clcache"
    args = [CLC, "check", src, "--strict"]
    warm = [*args, "--incremental", cache]
    prefix = """intent Tail(a[1024]: 0..99) -> 0..99 { uses []; ensures result == a[1023]; }
proc tail implements Tail {
    [a] var v = a[0];
""" + "".join(f"    [a] v = a[{i}];\n" for i in range(1, 1024))
    suffix = "    [v] return v;\n}\n"
    repeated = "    [a] v = a[1023];\n" * 512
    src.write_text(prefix + repeated + suffix)
    cold = execute(*args)[0]
    assert b"1 symbolic path" in cold
    assert execute(*warm)[0] == cold
    before = cache.read_bytes()
    assert "verified=0 proof_hits=1" in execute(*warm)[1]
    # The two positions map to the same bucket. Neither a cached proof
    # nor a hint from the final read can certify the changed body.
    src.write_text(prefix + repeated + "    [a] v = a[959];\n" + suffix)
    for command in (args, warm):
        out, log = execute(*command, ok=False)
        assert not out and "proof-required Tail" in log and cache.read_bytes() == before, log
    src.write_text(prefix + repeated + suffix)
    out, log = execute(*warm)
    assert out == cold and "verified=0 proof_hits=1" in log and cache.read_bytes() == before

    # Each unresolved read follows a fresh store. A complete scan of each
    # previous prefix on all paths would exhaust the million-step budget.
    first = """intent Versions(i: 0..3,j: 0..3) -> 0..9 {
    uses []; ensures result == (i == j ? 5 : 0);
}
proc versions implements Versions {
    [] var a[4]: 0..9 = 0;
    [a,i] a[i] = 5;
    [a,j] var saved = a[j];
"""
    again = "    [a,i,saved] a[i] = saved; [a,j] saved = a[j];\n"
    end = "    [a,i] a[i] = 7; [saved] return saved;\n}"
    full = first + again * 1023 + end
    src.write_text(full)
    cold = execute(*args)[0]
    assert execute(*warm)[0] == cold and "verified=0 proof_hits=1" in execute(*warm)[1]
    before = cache.read_bytes(), cache.stat().st_mtime_ns
    for text, error in ((full.replace("? 5", "? 7"), "postcondition Versions"),
                        (first + again * 1024 + end, "proof-required Versions")):
        src.write_text(text)
        for command in (args, warm):
            out, log = execute(*command, ok=False)
            assert not out and error in log, log
            assert (cache.read_bytes(), cache.stat().st_mtime_ns) == before


def verify_path_replay(work):
    # Each arm has a different solution. Changing only the last constant
    # moves the second solution from (3, 4) to (6, 2).
    program = """intent Branches(x: 0..100, y: 0..100) -> 0..0 {
    uses [];
    requires (2*x + 3*y == 13 && 5*x + 7*y == 31) || (2*x + 3*y == 18 && 5*x + 7*y == 43);
    ensures result == 0;
}
proc branches implements Branches {
    [x,y] assert (x == 2 && y == 3) || (x == 3 && y == 4);
    [] return 0;
}"""
    check_entry_edits(work, "branches", program, [
        (program.replace(" || (x == 3 && y == 4)", ""), "assertion"),
        (program.replace("== 43", "== 44"), "assertion")])


def verify_key_expressions(work):
    src, cache = work / "key.cl", work / "key.clcache"
    src.write_text("""intent V() -> -3..3 { uses []; ensures result == -1; }
fn choose implements V { return [] = -1; }
unverified proc main() uses [choose] { [choose] var x = choose(); [x] return x; }""")
    args = [CLC, "emit-c", src, "main"]
    program = json.loads(execute(CLC, "graph", src)[0])
    # Change only one key each time. A unary minus is a node of its own.
    # Identifiers, text and quoted graph integers may share a spelling.
    previous, _ = execute(*args, "--incremental", cache)
    program["functions"][0]["nodes"][0]["expr"] = ["-", 1]
    wide = "9007199254740992"
    for expr in ("x", ["text", "x"], ["text", wide], wide):
        program["procedures"][0]["body"][-1] = [["x"] if expr == "x" else [], "return", expr]
        src.write_text(json.dumps(program))
        code, log = execute(*args, "--incremental", cache)
        assert "emitted=1 code_hits=1" in log and previous != code == execute(*args)[0], log
        previous = code


def verify_raw_boundary(work):
    src, cache = work / "boundary.cl", work / "boundary.clcache"
    # A raw call always receives fresh boundary checks, even when both
    # function bodies are reused. Exclude just one extreme at a time.
    program = """intent First<i64>(items[2]: -9223372036854775808..9223372036854775807, key: -9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [];
    requires key != 0;
    ensures result == items[0];
}
proc first implements First {
    [items] return items[0];
}
buffer data[2];
unverified proc main() uses [num,first,data,arg,number] {
    [data,arg,number] data[1] = number(arg(1));
    [num,first,data,arg,number] num(first(data,number(arg(2))));
    [] return 0;
}"""
    command = [CLC, "emit-c", src, "main"]
    for index, (text, bad, key, error) in enumerate([
            (program, -(1 << 63), 1, None),
            (program.replace("-9223372036854775808", "-9223372036854775807", 1),
             -(1 << 63), 1, "argument-range"),
            (program.replace("..9223372036854775807", "..9223372036854775806", 1),
             (1 << 63) - 1, 1, "argument-range"),
            (program, (1 << 63) - 1, 0, "precondition"),
            (program.replace("key != 0", "key > 0"), 0, -1, "precondition")]):
        src.write_text(text)
        code, log = execute(*command, "--incremental", cache)
        assert code == execute(*command)[0], log
        assert "verified=1 " in log and (not index or "emitted=0 code_hits=2" in log), log
        assert (b"for(int j=0;j<2;++j)" in code) == (error == "argument-range")
        assert code.count(b'cl_stop("argument-range")') == int(error == "argument-range")
        assert code.count(b'cl_stop("precondition")') == 1
        native = work / "boundary.exe"
        unit = work / "boundary.c"
        unit.write_bytes(code)
        execute(GCC, "-std=c11", "-I", ROOT / "bootstrap", unit, "-o", native)
        out, log = execute(native, str(bad), str(key), ok=error is None)
        if error is None:
            assert out.strip() == b"0"
        else:
            assert not out and error in log, log
        assert execute(native, "0", "1")[0].strip() == b"0"


def verify_i64(work):
    src, graph, cache = work / "numbers.cl", work / "numbers.json", work / "numbers.clcache"
    # The final value fits i32. The intermediate value at the upper bound does not.
    wide = """intent Keep<i64>(x: 0..2147483647) -> 0..2147483647 { uses []; ensures result == x; }
fn keep implements Keep { return [x] = (x + 1) - 1; }
intent Top(x: 0..10) -> 0..10 { uses [Keep]; ensures result == x; }
fn top implements Top { return [x,keep] = keep(x); }"""
    args = [CLC, "emit-c", src, "top", "--strict", "--incremental", cache]
    src.write_text(wide)
    execute(*args)
    assert "proof_hits=2" in execute(*args)[1]
    before = cache.read_bytes()
    src.write_text(wide.replace("<i64>", ""))
    output, log = execute(*args, ok=False)
    assert not output and "overflow" in log and cache.read_bytes() == before, log
    # Changing just the arithmetic domain invalidates direct importers too.
    simple = wide.replace("(x + 1) - 1", "x")
    src.write_text(simple)
    execute(*args)
    src.write_text(simple.replace("<i64>", ""))
    assert "verified=2 proof_hits=0" in execute(*args)[1]

    def check_assertion(entry, valid, fragment, mutations):
        cold = [CLC, "emit-c", src, entry, "--strict"]
        warm = [*cold, "--incremental", cache]
        src.write_text(valid)
        expected = execute(*cold)[0]
        assert execute(*warm)[0] == expected
        output, log = execute(*warm)
        assert output == expected and "proof_hits=1" in log, log
        before = cache.read_bytes()
        for mutation in mutations:
            src.write_text(valid.replace(fragment, mutation))
            for command in (warm, cold):
                output, log = execute(*command, ok=False)
                assert not output and "assertion" in log and cache.read_bytes() == before, log
        src.write_text(valid)
        output, log = execute(*warm)
        assert output == expected and "proof_hits=1 emitted=0 code_hits=1 cache=unchanged" in log, log

    # Keep the body identical. Reversing one edge or allowing equality
    # on both edges invalidates the strict assertion.
    full = f"{-(2**63)}..{2**63 - 1}"
    chain = f"""intent Chain<i64>(x: {full}, y: {full}, z: {full}) -> 0..0 {{
    uses []; requires x < y && y < z; ensures result == 0;
}}
proc chain implements Chain {{
    [x,z] assert x < z;
    [] return 0;
}}"""
    check_assertion("chain", chain, "x < y && y < z", ("x < y && y > z", "x <= y && y <= z"))

    # Both operands have the same range. Only the assertion changes, with
    # identical dependency edges and no change to the executable statements.
    product = """intent Product<i64>(x: 0..1000000000, y: 0..1000000000) -> 0..0 {
    uses []; ensures result == 0;
}
proc product implements Product {
    [x,y] assert x * y == y * x;
    [] return 0;
}"""
    check_assertion("product", product, "y * x", ("y * y", "y + x"))

    # Reuse of a term is valid only when the *current* premise proves equality.
    congruent = """intent Congruent(x: 0..100, y: 0..100) -> 0..0 {
    uses []; requires x == y; ensures result == 0;
}
proc congruent implements Congruent {
    [x,y] assert (x+1) % 7 == (y+1) % 7;
    [] return 0;
}"""
    check_assertion("congruent", congruent, "x == y", ("x <= y", "x >= y"))

    # Even a client using binary64 JSON numbers must preserve every literal.
    values = [2**53 - 1, 2**53 + 1, -(2**53 + 1), 2**63 - 1, -(2**63)]
    src.write_text("\n".join(
        f"intent I{i}<i64>() -> {v}..{v} {{ uses []; ensures result == {v}; }} "
        f"fn f{i} implements I{i} {{ return [] = {v}; }}" for i, v in enumerate(values)))
    encoded = execute(CLC, "graph", src, "--strict")[0]
    data = json.loads(encoded, parse_int=lambda n: int(float(n)))
    assert len(data["functions"]) == len(values)
    for f, v in zip(data["functions"], values):
        literal = str(v) if abs(v) >= 2**53 else v
        assert list(f)[1:4] == ["intent", "arithmetic", "unverified"]
        assert f["arithmetic"] == "i64" and f["output"] == [literal, literal]
        assert f["ensures"] == ["==", "result", literal] and f["nodes"][0]["expr"] == literal
    graph.write_text(json.dumps(data))
    src.write_bytes(execute(CLC, "source", graph, "--strict")[0])
    assert execute(CLC, "graph", src, "--strict")[0] == encoded
    # The numeric value of a version or quoted magnitude may stay the
    # same while the spelling becomes illegal. Reject before cache reuse.
    warm = [CLC, "emit-c", graph, "f4", "--strict", "--incremental", cache]
    original = execute(*warm)[0]
    before = cache.read_bytes()
    for old, bad in [(b'"version":1', b'"version":01'), (b'"-9223372036854775808"', b'"-09223372036854775808"')]:
        assert old in encoded
        graph.write_bytes(encoded.replace(old, bad, 1))
        output, log = execute(*warm, ok=False)
        assert not output and "range" in log and cache.read_bytes() == before, log
    for bad in (b"// before\n" + encoded, encoded + b"// after", encoded.replace(b"{", b"{// hidden\n", 1)):
        graph.write_bytes(bad)
        output, log = execute(*warm, ok=False)
        assert not output and "syntax" in log and cache.read_bytes() == before, log
    graph.write_bytes(encoded)
    output, log = execute(*warm)
    assert output == original and "proof_hits=5" in log and "cache=unchanged" in log, log
    functions = data["functions"]
    for field, key in [(functions[1]["nodes"][0], "expr"), (functions[2]["output"], 0)]:
        literal = field[key]
        field[key] = int(literal)
        graph.write_text(json.dumps(data))
        field[key] = literal
        output, log = execute(CLC, "check", graph, "--strict", ok=False)
        assert not output and "range" in log, log


def verify_native(work):
    work = work.absolute()
    src, out = work / "source.cl", work / "demo.exe"
    args = [sys.executable, ROOT / "tools/build.py", "--clc", Path(shutil.which(CLC) or CLC).absolute(),
            "--cc", Path(shutil.which(GCC) or GCC).absolute(), src]
    def build(text, entry="checkout", ok=True):
        src.write_text(text, encoding="utf-8")
        return execute(*args, entry, "-o", out, ok=ok)[1]

    demo = (ROOT / "examples/checkout.cl").read_text(encoding="utf-8")
    assert "native compiled=3" in build(demo)
    stamp = out.stat().st_mtime_ns
    assert "native compiled=0 reused=3 linked=0" in build(demo)
    assert out.stat().st_mtime_ns == stamp
    assert execute(out, "80", "30")[0].strip() == b"50"
    edit = demo.replace("return [a, b] = a - b;", "return [a, b] = a + -b;")
    log = build(edit)
    assert "verified=1 proof_hits=1 emitted=1 code_hits=1" in log, log
    assert "compile f_sub" in log and "native compiled=1 reused=2 linked=1" in log, log
    assert execute(out, "80", "30")[0].strip() == b"50"
    strict = edit.replace("a >= b", "a > b")
    assert "native compiled=0 reused=3 linked=0" in build(strict)
    # A public precondition matters at the entry point even for a cached body.
    assert "native compiled=1 reused=2 linked=1" in build(strict, "sub")
    execute(out, "30", "30", ok=False)
    assert "native compiled=1 reused=2 linked=1" in build(edit, "sub")
    assert execute(out, "30", "30")[0].strip() == b"0"
    stable = {p.name: p.read_bytes() for p in work.iterdir() if p != src}
    assert "missing-dependency" in build(edit.replace("[a, b]", "[a]"), ok=False)
    assert stable == {p.name: p.read_bytes() for p in work.iterdir() if p != src}

    # On Windows the temporary object names must distinguish Foo and foo.
    names = """intent Leaf(x: 0..10) -> 0..10 { uses []; ensures result == x; }
fn Foo implements Leaf { return [x] = x; }
intent Top(x: 0..10) -> 0..10 { uses [Leaf]; ensures result == x; }
fn foo implements Top { return [x,Foo] = Foo(x); }"""
    build(names, "foo")
    assert execute(out, "9")[0].strip() == b"9"

    views = (ROOT / "examples/views.cl").read_text(encoding="utf-8")
    build(views, "relay")
    assert execute(out, "1", "2", "3", "4", "2")[0].strip() == b"3"
    assert "native compiled=0 reused=4 linked=0" in build(views, "relay")
    build(views.replace("[4 @Slot]", "[5 @Slot]"), "relay")
    execute(out, "1", "2", "3", "4", "2", ok=False)
    assert execute(out, "1", "2", "3", "4", "5", "3")[0].strip() == b"4"

    # Evaluate each operand once, in order. The last legal offset becomes
    # invalid after shrinking just the backing buffer. Its referencing
    # native unit must recompile even with a full C fragment cache hit.
    sliced = """intent Pick(x: 0..9, data[2]: 0..9, y: 0..9) -> 0..9 {
    uses []; requires x == 1 && y == 3; ensures result == data[0];
}
fn pick implements Pick { return [data] = data[0]; }
buffer slots[4]; buffer counter[1];
unverified proc tick() uses [counter] {
    // Neither the local v_b_slots nor this literal references b_slots.
    [] var b_slots = "b_slots";
    [counter] counter[0] = counter[0]+1;
    [counter] return counter[0];
}
unverified proc main() uses [slots,tick,num,pick,number,arg] {
    [num,pick,tick,slots,number,arg] num(pick(tick(),slots[tick()+number(arg(1)),2],tick()));
    [] return 0;
}"""
    build(sliced, "main")
    assert execute(out, "0")[0].strip() == b"0"
    assert "buffer bounds" in execute(out, "-3", ok=False)[1]
    log = build(sliced.replace("slots[4]", "slots[3]"), "main")
    assert "verified=0 proof_hits=1 emitted=0 code_hits=3" in log, log
    assert "compile z_main" in log and "native compiled=2 reused=3 linked=1" in log, log
    assert "buffer bounds" in execute(out, "0", ok=False)[1]

    # The whole first argument uses no temp. The two slice offsets
    # surround a scalar, and the final scalar must run before alias checks.
    readonly = """intent Use(seed[1]: 0..9, dst[2]: 0..9, tag: 0..9, src[3]: 0..9, end: 0..9) -> 0..9 {
    uses []; ensures result == tag;
}
proc use implements Use { [tag] return tag; }
buffer prefix[1]; buffer slots[6];
unverified proc echo(v) uses [num] { [num,v] num(v); [v] return v; }
unverified proc main() uses [prefix,slots,echo,use,number,arg,num] {
    [number,arg] var x = number(arg(1));
    [number,arg] var y = number(arg(2));
    [use,prefix,slots,echo,x,y] use(prefix,slots[echo(x),2],echo(7),slots[echo(y),3],echo(8));
    [num,slots,x] num(slots[x]);
    [] return 0;
}"""
    writable = readonly.replace("ensures", "updates dst[0] = tag; ensures").replace(
        "[tag] return", "[dst,tag] dst[0] = tag; [tag] return")
    build(readonly, "main")
    assert execute(out, "0", "1")[0] == b"07180"
    for program in (writable, readonly):
        log = build(program, "main")
        assert "emitted=2 code_hits=1" in log and "native compiled=3 reused=2" in log, log
        if program == writable:
            assert execute(out, "0", "2")[0] == b"07287"
            assert execute(out, "3", "0")[0] == b"37087"
            for x, y, trace, error in [("0", "1", b"0718", "update-alias"),
                                       ("2", "0", b"2708", "update-alias"),
                                       ("0", "4", b"074", "buffer bounds")]:
                output, log = execute(out, x, y, ok=False)
                assert output == trace and error in log, (output, log)
    assert execute(out, "0", "1")[0] == b"07180"

    # Nine procedures force native grouping. Each must see the same runtime
    # handle, and the skipped literal must not consume a handle.
    readers = [f"token{i}" for i in range(7)]
    literals = 'unverified proc prefix() uses [] { [] var marker = "initial"; [] return "shared"; }\n'
    literals += "".join(f'unverified proc {name}() uses [] {{ [] return 0 ? "skip" : "shared"; }}\n'
                        for name in readers)
    literals += f"unverified proc main() uses [num,put,prefix,{','.join(readers)}] {{\n"
    literals += "".join(f"[num,{name}] num({name}());\n" for name in ["prefix", *readers])
    literals += '[num] num("shared"); [num] num("after"); [put,token0] put(token0()); [] return 0; }'
    log = build(literals, "main")
    groups = sum(line.startswith("compile group") for line in log.splitlines())
    assert groups > 1, log
    assert execute(out)[0] == b"2" * 9 + b"3shared"

    # Shift the compiler's string IDs before all readers. Only prefix and
    # its native group should change. The runtime now sees shared fourth.
    edited = literals.replace('"initial";', '"first"; [] var a = "second"; [] var b = "third";')
    log = build(edited, "main")
    assert "emit prefix" in log and "emitted=1 code_hits=8" in log, log
    assert "compile group" in log and f"native compiled=1 reused={groups} linked=1" in log, log
    emit = [CLC, "emit-c", src, "main"]
    warm, log = execute(*emit, "--incremental", str(out) + ".clcache")
    assert warm == execute(*emit)[0] and "code_hits=9 cache=unchanged" in log, log
    assert execute(out)[0] == b"4" * 9 + b"5shared"

    seq = (ROOT / "examples/sequence.cl").read_text(encoding="utf-8")
    build(seq, "main")
    assert execute(out)[0].strip() == b"7"
    for n in range(2, 6):
        text = seq.replace("= i + 1;", f"= i + {n};", 1)
        log = build(text, "main")
        assert "compile z_main" in log and "native compiled=1 reused=3" in log, log
        assert int(execute(out)[0]) == sum(x for x in range(n, n+4) if x>=3)
        assert {p.name for p in work.iterdir()} == {"source.cl","demo.exe","demo.exe.clcache","demo.exe.clpack"}
    out.unlink()
    assert "native compiled=0 reused=4 linked=1" in build(text, "main")
    expected = execute(out)[0]
    pack = work / "demo.exe.clpack"
    pack.write_bytes(pack.read_bytes()[:-8])
    # Recompile every unit from a directory containing an unrelated runtime.
    # Returning to the original directory must reuse the same correct program.
    shadow = work / "cl_runtime.h"
    shadow.write_text("#error unexpected runtime from working directory\n", encoding="ascii")
    cold = subprocess.run([*args, "main", "-o", out], cwd=work, capture_output=True, timeout=30)
    assert cold.returncode == 0 and b"native compiled=4 reused=0 linked=1" in cold.stderr, cold.stderr
    assert execute(out)[0] == expected
    shadow.unlink()
    assert "native compiled=0 reused=4 linked=0" in build(text, "main")
    assert execute(out)[0] == expected
    assert len(list(work.iterdir())) == 4


def verify_stream(work):
    source = work / "raw.cl"
    source.write_bytes((ROOT / "examples/stream.cl").read_bytes())
    exe = work / "stream.exe"
    cache, pack = Path(str(exe) + ".clcache"), Path(str(exe) + ".clpack")
    cmd = [sys.executable, ROOT / "tools/build.py", "--clc", CLC, "--cc", GCC, source, "main", "-o", exe]
    execute(*cmd)
    expected = "name=\u5c0f\u6797🙂\n".encode()
    assert execute(exe, "\u5c0f\u6797🙂")[0].replace(b"\r\n", b"\n") == expected
    stable = tuple(p.stat().st_mtime_ns for p in (exe, cache, pack))
    log = execute(*cmd)[1]
    assert "native compiled=0" in log and "linked=0" in log, log
    assert tuple(p.stat().st_mtime_ns for p in (exe, cache, pack)) == stable
    source.write_bytes(source.read_bytes().replace(b"stream put(", b"put("))
    log = execute(*cmd)[1]
    assert "compile z_main" in log and "compile z_fieldLine" in log and "linked=1" in log, log
    assert "compile f_fieldLine" not in log and "compile w_fieldLine" not in log, log
    assert execute(exe, "\u5c0f\u6797🙂")[0].replace(b"\r\n", b"\n") == expected
    assert set(work.iterdir()) == {source, exe, cache, pack}


def verify_cc_identity(work):
    # Exercise output collisions only on local copies of the build inputs.
    for name in ("tools/build.py", "tools/audit_native.py", "tools/prove_runtime.py", "tools/prove_products.py",
                 "tools/prove_stream.py", "tools/prove_capture.py", "tools/prove_strings.py",
                 "tools/prove_capture_cache.py", "tools/prove_reference.py",
                 "tools/prove_cache_file.py", "tools/prove_cache_rows.py", "tools/prove_cache_commit.py",
                 "tools/prove_intern.py", "tools/translation.py", "bootstrap/native.json", "bootstrap/exemptions.json",
                 "bootstrap/cl_runtime.h", "bootstrap/local_cache.h", "bootstrap/utf8.rc",
                 "bootstrap/utf8.manifest", "examples/checkout.cl"):
        (work / name).parent.mkdir(exist_ok=True)
        shutil.copy2(ROOT / name, work / name)
    translator = shutil.copy2(CLC, work / "translator.exe")
    source = work / "examples/checkout.cl"
    contracts, effects = work / "contracts.json", work / "effects.json"
    contracts.write_bytes(execute(translator, "contracts", source)[0])
    effects.write_bytes(execute(translator, "effects", source)[0])
    project = work / "test.clproj"
    project.write_text('// project\nproject ["examples/checkout.cl"];\n'
                       'contracts "contracts.json"; effects "effects.json";', encoding="utf-8-sig")
    # Both revisions of the temporary driver delegate to the same GCC.
    driver = work / ("driver.cmd" if os.name == "nt" else "driver")
    script = (f'@rem v1\n@"{GCC}" %*\n' if os.name == "nt" else
              f'#!/bin/sh\n# v1\nexec {shlex.quote(GCC)} "$@"\n')
    driver.write_text(script, encoding="utf-8")
    driver.chmod(0o755)
    args = [sys.executable, work / "tools/build.py", "--clc", translator, "--cc", driver,
            project, "checkout", "-o", work / "checkout.exe"]
    assert "native compiled=3 reused=0" in execute(*args)[1]
    original = driver.stat().st_mtime_ns
    os.utime(driver, ns=(original, original - 4_000_000_000))
    changed = driver.stat().st_mtime_ns
    assert changed != original
    assert "native compiled=0 reused=3 linked=0" in execute(*args)[1]
    driver.write_text(script.replace("v1", "v2", 1), encoding="utf-8")
    os.utime(driver, ns=(changed, changed))
    assert driver.stat().st_mtime_ns == changed
    assert "native compiled=3 reused=0 linked=1" in execute(*args)[1]

    def reject(target, reason="output would overwrite"):
        before = {f: f.read_bytes() for f in work.rglob("*") if f.is_file()}
        assert reason in execute(*args[:-1], target, "--clean", ok=False)[1]
        assert before == {f: f.read_bytes() for f in work.rglob("*") if f.is_file()}

    reject(driver)
    reject(translator)
    reject(work / "tools/translation.py")
    (work / "unit.obj").write_bytes(b"existing object")
    reject(work / "unit.obj")
    target = work / "probe.exe"
    for item, suffix in [(source, ""), (contracts, ".clcache"), (effects, ".clpack"),
                         (work / "bootstrap/cl_runtime.h", ""), (driver, ".clpack"),
                         (work / "bootstrap/native.json", ".clcache"),
                         (work / "bootstrap/exemptions.json", ".clpack"),
                         (work / "bootstrap/utf8.rc", ".clpack"),
                         (work / "bootstrap/utf8.manifest", ".clcache"),
                         (work / "tools/prove_runtime.py", ".clcache"),
                         (work / "tools/prove_reference.py", ".clpack"),
                         (work / "tools/prove_products.py", ".clpack"),
                         (work / "tools/prove_stream.py", ".clpack"),
                         (work / "tools/prove_capture.py", ".clcache"),
                         (work / "tools/prove_strings.py", ".clpack"),
                         (work / "tools/prove_capture_cache.py", ".clcache"),
                         (work / "tools/prove_cache_file.py", ".clpack"),
                         (work / "tools/prove_cache_rows.py", ".clcache"),
                         (work / "tools/prove_cache_commit.py", ".clpack"),
                         (work / "tools/prove_intern.py", ".clpack")]:
        alias = Path(str(target) + suffix)
        os.link(item, alias)
        reject(target)
        alias.unlink()
    target.write_bytes(b"existing program")
    os.link(target, work / "probe.exe.clpack")
    reject(target, "output and caches must be distinct")
    verify_checker_update(work, translator)


def verify_checker_update(work, translator):
    # Only compiler builds run the second audit. A changed checker must
    # be applied exactly once even when the generated C is identical.
    shutil.copytree(ROOT / "compiler", work / "compiler")
    exe = work / "bin/compiler.exe"
    cache, pack = Path(str(exe) + ".clcache"), Path(str(exe) + ".clpack")
    command = [sys.executable, work / "tools/build.py", "--clc", translator, "--cc", GCC,
               work / "compiler/compiler.cl", "main", "-o", exe]
    checker = work / "tools/prove_products.py"
    original = checker.read_bytes()
    audited = b"Checked compiler dispatch"
    assert audited in execute(*command)[0]
    assert execute(exe, "run", ROOT / "examples/strings.cl", "welcome", "\u4e2d\u6587🙂", "--strict")[0].strip() == "\u4e2d\u6587🙂".encode()

    def snapshot():
        return [(f.read_bytes(), f.stat().st_mtime_ns) for f in (exe, cache, pack)]

    before = snapshot()
    limits = work / "bootstrap/exemptions.json"
    reviewed = limits.read_bytes()
    for key in ("statements", "expressions", "dependencySlots"):
        for delta, reason in ((-1, "exemption grew"), (1, "lower " + key + " limit")):
            changed = json.loads(reviewed)
            changed["procedures"]["entryWitness"][key] += delta
            limits.write_text(json.dumps(changed), encoding="utf-8")
            assert "entryWitness: " + reason in execute(*command, ok=False)[1]
            assert snapshot() == before
    limits.write_bytes(reviewed)
    checker.write_bytes(original.replace(b"6_074_000_999", b"6_074_001_000"))
    assert "largest span" in execute(*command, ok=False)[1]
    assert snapshot() == before
    checker.write_bytes(original + b"\n# Checker revision with identical output.\n")
    out, log = execute(*command)
    assert audited in out and "native compiled=0 reused=9 linked=0" in log, log
    after = snapshot()
    assert after[:2] == before[:2] and after[2][0] != before[2][0]
    out, log = execute(*command)
    assert audited not in out and "native compiled=0 reused=9 linked=0" in log, log
    assert snapshot() == after and set(exe.parent.iterdir()) == {exe, cache, pack}

    # A different clc driver must rerun the compiler graph audit. GCC
    # still receives identical C, so retain the native objects and image.
    wrapper = work / ("clc.cmd" if os.name == "nt" else "clc")
    wrapper.write_text(f'@"{translator}" %*\n' if os.name == "nt" else
                       f'#!/bin/sh\nexec {shlex.quote(str(translator))} "$@"\n', encoding="utf-8")
    wrapper.chmod(0o755)
    command[command.index(translator)] = wrapper
    out, log = execute(*command)
    assert audited in out and "native compiled=0 reused=9 linked=0" in log, log
    switched = snapshot()
    assert switched[:2] == after[:2] and switched[2][0] != after[2][0]
    assert audited not in execute(*command)[0] and snapshot() == switched


def verify_project(work):
    # The executable, proof store and object pack must not grow in number
    # when members change. Keep the same identity across source moves.
    (work / "lib").mkdir()
    manifest = work / "test.clproj"
    src = work / "lib" / "leaf.cl"
    entry = work / "main.cl"
    contract = work / "api.cl"
    out = work / "project.exe"
    cache = work / "project.exe.clcache"
    pack = work / "project.exe.clpack"
    args = [sys.executable, ROOT / "tools/build.py", "--clc", CLC, "--cc", GCC,
            manifest, "main", "-o", out]
    listing = 'project ["main.cl","lib/leaf.cl","api.cl"];'
    manifest.write_text(listing)
    caller = """intent Top(x: 0..10) -> 0..10 { uses [Leaf]; ensures result == x; }
fn top implements Top { return [x,leaf] = leaf(x); }
unverified proc main() uses [top,num,data] {
    [top,data] data[0] = top(8);
    [data,num] num(data[0]);
    [] return 0;
}
"""
    public = "intent Leaf(x: 0..10) -> 0..10 { uses []; ensures result == x; }\nbuffer data[1];"
    impl = "fn leaf implements Leaf {\n    return [x] = x;\n}"
    entry.write_text(caller)
    contract.write_text(public)
    src.write_text(impl)
    log = execute(*args)[1]
    assert "native compiled=5 reused=0 linked=1" in log, log
    assert "compile f_leaf" in log and "compile z_leaf" not in log, log
    assert "compile f_top" in log and "compile z_top" in log, log
    assert execute(out)[0] == b"8"
    assert "native compiled=0 reused=5 linked=0" in execute(*args)[1]

    def context(name):
        return json.loads(execute(CLC, "context", manifest, name)[0])

    leaf = context("leaf")
    assert Path(leaf["symbol"]["location"]["file"]).resolve() == src.resolve()
    assert Path(leaf["symbol"]["intentLocation"]["file"]).resolve() == contract.resolve()
    assert [d["name"] for d in leaf["dependents"]] == ["top"]
    assert [d["name"] for d in context("top")["dependencies"]] == ["leaf"]
    buf = context("data")
    assert [d["name"] for d in buf["dependents"]] == ["main"]
    assert Path(buf["symbol"]["location"]["file"]).resolve() == contract.resolve()
    assert buf["symbol"]["location"]["line"] == 2
    assert [d["kind"] for d in context("main")["dependencies"]] == ["fn", "builtin", "buffer"]
    # Top calls Leaf, and the first file contains both Top and raw main.
    # Use definition order within each group, independent of proof order.
    listing_data = context("--locals")
    assert [f["function"] for f in listing_data["functions"]] == ["top", "leaf", "main"]
    assert "output would overwrite" in execute(*args[:-1], src, ok=False)[1]
    src.write_text(impl.replace("= x;", "= x + 0;"))
    log = execute(*args)[1]
    assert "verified=1 proof_hits=1 emitted=1 code_hits=2" in log, log
    assert "compile f_leaf" in log and "native compiled=1 reused=4" in log, log
    contract.write_text(public.replace("result == x;", "result == x + 0;"))
    log = execute(*args)[1]
    assert "verified=2 proof_hits=0 emitted=0 code_hits=3" in log, log
    assert "native compiled=0 reused=5 linked=0" in log, log
    # Only users of the buffer declaration and its storage see its new size.
    contract.write_text(public.replace("data[1]", "data[2]"))
    log = execute(*args)[1]
    assert "compile z_main" in log and "compile entry" in log, log
    assert "native compiled=2 reused=3 linked=1" in log, log
    assert execute(out)[0] == b"8"
    stable = [f.read_bytes() for f in (out, cache, pack)]
    for file, text, error in [
            (contract, public.splitlines()[0] + "\n\n\n" + public, "api.cl:4: duplicate Leaf"),
            (contract, public.splitlines()[0] + "\n\n\n" + impl, "api.cl:4: duplicate leaf"),
            (contract, public + "\n\n\nbuffer data[4];", "api.cl:5: duplicate data"),
            (src, impl.replace("[x]", "[]"), "leaf.cl:2: missing-dependency"),
            (src, impl.replace("x;", "0;"), "unused-dependency"),
            (contract, public.replace("ensures", "requires x < 10; ensures"), "main.cl:2: precondition"),
            (entry, caller.replace("[top,num,data]", "[top,num]"), "missing-dependency"),
            (manifest, 'project ["../other.cl"];', "source-path"),
            (manifest, 'project ["lib//leaf.cl"];', "source-path"),
            (manifest, 'project ["lib/.leaf.cl"];', "source-path"),
            (manifest, 'project ["lib/leaf.json"];', "source-path"),
            (manifest, listing + ' contracts "lib/leaf.cl";', "source-path"),
            (manifest, listing + ' effects "lib/.json";', "source-path"),
            (manifest, 'project ["main.cl","main.cl"];', "duplicate-source"),
            (manifest, 'project ["main.cl","api.cl"];', "missing-implementation")]:
        old = file.read_bytes()
        file.write_text(text)
        log = execute(*args, ok=False)[1]
        assert error in log, log
        assert stable == [f.read_bytes() for f in (out, cache, pack)]
        file.write_bytes(old)
    src.rename(work / "lib" / "renamed.cl")
    manifest.write_text(listing.replace("leaf.cl", "renamed.cl"))
    log = execute(*args)[1]
    assert "cache=unchanged" in log and "native compiled=0 reused=5 linked=0" in log
    assert "renamed.cl" in context("leaf")["symbol"]["location"]["file"]
    assert set(work.iterdir()) == {work / "lib", manifest, entry, contract, out, pack, cache}


def verify_member_order(work):
    project, cache = work / "order.clproj", work / "order.clcache"
    first, second = work / "first.cl", work / "second.cl"
    first.write_text("""intent First(x: 0..10) -> 0..10 { uses []; ensures result == x; }
fn first implements First { return [x] = x; }""")
    second.write_text("""intent Second() -> 0..2 { uses []; ensures result == 1; }
fn second implements Second { return [] = 1; }""")
    project.write_text('project ["first.cl","second.cl"];')
    flags = ["--incremental", cache]
    emit = [CLC, "emit-c", project, "first"]
    assert "cache=updated" in execute(*emit, *flags)[1]
    saved = cache.read_bytes(), cache.stat().st_mtime_ns
    project.write_text('project ["second.cl","first.cl"];')
    for command in ([CLC, "context", project, "first", "x"], emit):
        result, log = execute(*command, *flags)
        assert result == execute(*command)[0] and "cache=unchanged" in log, log
        assert "proof_hits=2" in log and (cache.read_bytes(), cache.stat().st_mtime_ns) == saved
    assert "code_hits=2" in log
    # A different value with the exact same byte length is a real change.
    second.write_text(second.read_text().replace("= 1;", "= 2;"))
    result, log = execute(*emit, *flags)
    assert result == execute(*emit)[0] and "cache=updated" in log and "verify second" in log, log
    project.write_text('project ["first.cl"];')
    result, log = execute(*emit, *flags)
    assert result == execute(*emit)[0] and "cache=updated" in log, log


def verify_local_context(work):
    project, cache = work / "view.clproj", work / "view.clcache"
    api, impl, main = (work / name for name in ("api.cl", "impl.cl", "main.cl"))
    project.write_text('project ["api.cl","impl.cl","main.cl","tail.cl"];')
    # Binding happens after parsing this unrelated last member.
    (work / "tail.cl").write_text("// tail\n" * 9)
    api.write_text("""intent Keep(
    x: 0..10,
    y: 0..10
) -> 0..10 { uses []; ensures result == x; }""")
    impl.write_text("""proc keep implements Keep {
    [x] var copy = x;
    [copy] return copy;
}""")
    main.write_text("""unverified proc main() uses [keep] {
    [keep] var answer = keep(2,3);
    [answer] return answer;
}""")
    flags = ["--incremental", cache]
    emit = [CLC, "emit-c", project, "main", *flags]
    code = execute(*emit)[0]
    before = cache.read_bytes()

    def context(*selection):
        args = [CLC, "context", project, *selection]
        warm, log = execute(*args, *flags)
        assert "verified=0 proof_hits=1" in log and "cache=unchanged" in log, log
        assert warm == execute(*args)[0]
        return json.loads(warm)

    def query(owner, selector, *extra):
        data = context(owner, selector, *extra)
        assert data["function"] == owner and data["unverified"] == (owner == "main")
        assert data["variable"] == (None if selector in ("--locals", "--links") else selector)
        return data

    def at(item, file, line):
        loc = item["location"]
        return Path(loc["file"]).resolve() == file.resolve() and loc["line"] == line

    # A proof hit must retain current declaration and use locations.
    moved = work / "moved.cl"
    moved.write_text("\n\n" + impl.read_text())
    project.write_text(project.read_text().replace("impl.cl", "moved.cl"))
    locals_ = query("keep", "--locals")
    assert context("--locals") == {"version": 1, "functions": [locals_, query("main", "--locals")]}
    assert cache.read_bytes() == before
    bindings = {b["name"]: b for b in locals_["bindings"]}
    assert at(bindings["x"], api, 2) and at(bindings["copy"], moved, 4)
    x, y, copy = bindings["x"]["id"], bindings["y"]["id"], bindings["copy"]["id"]
    assert any(at(s, moved, 4) and x in s["reads"] for s in locals_["sites"])
    selected = query("keep", "copy")
    assert selected["matches"] == [copy]
    assert any(at(s, moved, 5) and copy in s["reads"] for s in selected["sites"])
    caller = query("main", "answer")
    assert any(at(s, main, 2) and s["calls"] == ["keep"] for s in caller["sites"])

    # The initial a+b fixes the legacy read order. Swapping the same two
    # calls leaves that whole view unchanged but reverses the actuals.
    original = main.read_text()
    files, stamp = set(work.iterdir()), cache.stat().st_mtime_ns
    linked_keep = query("keep", "--links")
    for first, second in (("a,b", "b,a"), ("b,a", "a,b")):
        main.write_text(f"""unverified proc main() uses [keep] {{
    [] var a = 2;
    [] var b = 3;
    [a,b,keep] var answer = a+b+keep({first})
        - keep({second});
    [answer] return answer;
}}""")
        legacy = query("main", "--locals")
        view = query("main", "--links")
        assert context("--links") == {"version": 2, "functions": [linked_keep, view]}
        assert {**view, "sites": [{k: v for k, v in s.items() if k != "links"}
                                   for s in view["sites"]]} == legacy
        bindings = {b["name"]: b["id"] for b in view["bindings"]}
        assert query("main", "answer", "--links") == {
            **view, "variable": "answer", "matches": [bindings["answer"]], "sites": view["sites"][2:]}
        links = view["sites"][2]["links"]
        nodes = {node["id"]: node for node in links["nodes"]}
        calls = [n for n in links["nodes"] if n["op"] == "call"]
        left, right = nodes[links["value"]]["inputs"]
        assert [nodes[left]["inputs"][-1], right] == [n["id"] for n in calls]
        assert [(n["callee"], n["builtin"], n["line"]) for n in calls] == [
            ("keep", False, 4), ("keep", False, 5)]
        assert all(n["parameters"] == [{"binding": x, "name": "x", "access": "read"},
                                       {"binding": y, "name": "y", "access": "read"}]
                   for n in calls)
        assert [[nodes[i]["binding"] for i in n["inputs"]] for n in calls] == [
            [bindings[key] for key in args.split(",")] for args in (first, second)]
        if first == "a,b":
            old_legacy, old_links = legacy, links
        else:
            assert legacy == old_legacy and links != old_links
    main.write_text(original)
    assert set(work.iterdir()) == files and cache.read_bytes() == before and cache.stat().st_mtime_ns == stamp

    for file, old, new, name in [
        (api, "y:", "x:", "x"),
        (moved, "[copy] return copy;", "[] var copy = 0; [copy] return copy;", "copy"),
        (main, "[answer] return answer;", "[] var answer = 0; [answer] return answer;", "answer"),
    ]:
        original = file.read_text()
        file.write_text(original.replace(old, new))
        error = json.loads(execute(CLC, "diagnose", project, *flags, ok=False)[0])
        assert error["code"] == "duplicate" and error["detail"] == name, error
        assert at(error, file, 5 if file == moved else 3) and cache.read_bytes() == before, error
        file.write_text(original)

    # A failed proof must not publish even the start of the combined JSON.
    original = moved.read_text()
    moved.write_text(original.replace("copy = x;", "copy = x + 1;"))
    for mode in ("--locals", "--links"):
        out, log = execute(CLC, "context", project, mode, *flags, ok=False)
        assert not out and "output-range keep" in log and cache.read_bytes() == before, log
    # Create a pending proof change so committing a failed lookup is observable.
    moved.write_text(original.replace("copy = x;", "copy = x + 0;"))
    for *selection, error in [("keep", "absent", "unknown-variable"),
                              ("absent", "--locals", "unknown-symbol"),
                              ("keep", "absent", "--links", "unknown-variable"),
                              ("absent", "--links", "unknown-symbol"),
                              ("--links", "--strict", "unverified-forbidden")]:
        out, log = execute(CLC, "context", project, *selection, *flags, ok=False)
        assert not out and error in log and cache.read_bytes() == before, log
    moved.write_text(original)
    output, log = execute(*emit)
    assert output == code and "emitted=0 code_hits=2 cache=unchanged" in log, log


def reject_duplicate_baseline(command, kind, src, reviewed):
    # A second flag must never replace the reviewed baseline, even with
    # a candidate generated from the changed program.
    flag = "--require-" + kind
    candidate = reviewed.with_name("candidate.json")
    candidate.write_bytes(execute(CLC, kind, src)[0])
    for extra in ([flag, reviewed], [f"{flag}={candidate}"]):
        log = execute(*command, *extra, ok=False)[1]
        assert f"duplicate {flag}" in log, log


def verify_policy(work):
    src = work / "identity.cl"
    out = work / "identity.exe"
    cache = work / "identity.exe.clcache"
    lock = work / "reviewed.json"
    source = """intent Identity(x: 0..10) -> 0..10 { uses []; ensures result == x; }
fn identity implements Identity { return [x] = x; }"""
    src.write_text(source)
    lock.write_bytes(execute(CLC, "contracts", src, "--strict")[0])
    command = [sys.executable, ROOT / "tools/build.py", "--clc", CLC, "--cc", GCC,
               src, "identity", "-o", out, "--require-contracts", lock, "--strict"]
    execute(*command)
    assert "native compiled=0" in execute(*command)[1]
    assert execute(out, "7")[0].strip() == b"7"
    # The alternative is consistent in isolation. Cache it, then demand
    # the original contract and require failure even on a proof hit.
    src.write_text(source.replace("== x;", "== 10 - x;").replace("] = x;", "] = 10 - x;"))
    execute(CLC, "emit-c", src, "identity", "--incremental", cache)
    assert "proof_hits=1" in execute(CLC, "check", src, "--incremental", cache)[1]
    reject_duplicate_baseline(command, "contracts", src, lock)
    stable = {p: p.read_bytes() for p in work.iterdir() if p != src}
    for extra in ([], ["--clean"]):
        log = execute(*command, *extra, ok=False)[1]
        assert "contract-mismatch" in log, log
        assert stable == {p: p.read_bytes() for p in work.iterdir() if p != src}
    src.write_text(source.replace("fn identity", "unverified fn identity"))
    execute(CLC, "check", src, "--incremental", cache)
    log = execute(*command, ok=False)[1]
    assert "unverified-forbidden" in log, log
    assert execute(out, "7")[0].strip() == b"7"


def verify_manifest_policy(work):
    project, src = work / "app.clproj", work / "identity.cl"
    cache = work / "latest.clcache"
    policy = {"contracts": work / "reviewed.json", "effects": work / "effects.json"}
    project.write_text('project ["identity.cl"]; strict; contracts "reviewed.json"; effects "effects.json";')
    spec = "intent Identity(x: 0..10) -> 0..10 { uses []; ensures result == x; }\n"
    original = spec + "fn identity implements Identity { return [x] = x; }"
    src.write_text(original)
    for kind, path in policy.items():
        path.write_bytes(execute(CLC, kind, src)[0])
    invoke = [CLC, "emit-c", project, "identity", "--incremental", cache]
    assert execute(*invoke)[0] == execute(CLC, "emit-c", src, "identity")[0]
    assert "proof_hits=1" in execute(*invoke)[1]
    # The command may fail after verification and both baseline checks.
    before = cache.read_bytes()
    src.write_text(original.replace("= x;", "= x + 0;"))
    out, log = execute(CLC, "run", project, "identity", "--incremental", cache, ok=False)
    assert not out and "verify identity" in log and "cache=" not in log and cache.read_bytes() == before, log
    src.write_text(original)
    assert "cache=unchanged" in execute(*invoke)[1]
    stored = [path.read_bytes() for path in policy.values()]
    for text, expected in [
        (original.replace("= x;", "= 10 - x;"), "contract-mismatch"),
        (spec + "proc identity implements Identity { [] var a[1]: 0..10 = 0; "
         "[a,x] a[0] = x; [a] return a[0]; }", "effect-mismatch"),
        (original.replace("fn identity", "unverified fn identity"), "unverified-forbidden"),
        (original.replace("ensures", "allows"), "unique-intent-required"),
    ]:
        src.write_text(text)
        # Warm the cache outside the manifest and supply matching alternative
        # baselines. Neither must relax any of the project's three requirements.
        execute(CLC, "emit-c", src, "identity", "--incremental", cache)
        before = cache.read_bytes()
        extra = []
        for kind in policy:
            candidate = work / ("new-" + kind + ".json")
            candidate.write_bytes(execute(CLC, kind, src)[0])
            extra.extend(["--require-" + kind, candidate])
            if expected.endswith("-mismatch"):
                preview = [CLC, "preview-" + kind, project]
                assert execute(*preview)[0] == candidate.read_bytes()
                assert not execute(*preview, "--incremental", cache, ok=False)[0]
        for flags in ([], extra):
            output, log = execute(*invoke, *flags, ok=False)
            assert not output and expected in log and "verify identity" not in log, log
        if expected == "contract-mismatch":
            output, log = execute(CLC, "context", project, "--locals", "--incremental", cache, ok=False)
            assert not output and expected in log and "verify identity" not in log, log
        output, log = execute(CLC, "context", project, "--links", "--incremental", cache, *extra, ok=False)
        assert not output and expected in log and "verify identity" not in log, log
        if expected == "contract-mismatch":
            # Leave a newly proved body pending when the project lock fails.
            src.write_text(text.replace("] = 10 - x;", "] = 10 - x + 0;"))
            output, log = execute(CLC, "context", project, "identity", "x", "--links",
                                  "--strict", "--incremental", cache, ok=False)
            assert not output and expected in log and "verify identity" in log, log
        assert cache.read_bytes() == before
        assert [path.read_bytes() for path in policy.values()] == stored

    # The explicit pair must still be checked in preview mode and after
    # a complete cache hit with both project baselines matching.
    src.write_text(original)
    before = cache.read_bytes(), cache.stat().st_mtime_ns
    for kind, preview, mismatch in (("contracts", "effects", "contract-mismatch"),
                                    ("effects", "contracts", "effect-mismatch")):
        bad = work / ("other-" + kind + ".json")
        bad.write_bytes(b"{}")
        for cmd in (invoke, [CLC, "preview-" + preview, project]):
            output, log = execute(*cmd, "--require-" + kind, bad, ok=False)
            assert not output and mismatch in log and bad.name in log, log
    assert (cache.read_bytes(), cache.stat().st_mtime_ns) == before

    # When the same path is explicitly required the project check is
    # deferred to the command-line pair, preserving the first diagnostic.
    for path in policy.values():
        path.write_bytes(b"{}")
    for flags, mismatch in (([], "contract-mismatch"),
                            (["--require-contracts", policy["contracts"]], "effect-mismatch"),
                            (["--require-effects", policy["effects"]], "contract-mismatch"),
                            (["--require-contracts", policy["contracts"],
                              "--require-effects", policy["effects"]], "contract-mismatch")):
        output, log = execute(*invoke, *flags, ok=False)
        assert not output and mismatch in log, log
    assert (cache.read_bytes(), cache.stat().st_mtime_ns) == before

    # Preview does not bypass strict mode. Diagnostics refer to the
    # implementation for an exemption and the intent for a non-unique post.
    multiple = original.replace("ensures", "allows")
    for text, expected in ((multiple.replace("fn identity", "unverified fn identity"),
                            ":2: unverified-forbidden identity"),
                           (multiple + "\nunverified proc tail() uses [] { [] return 0; }",
                            ":1: unique-intent-required Identity")):
        src.write_text(text)
        output, log = execute(CLC, "preview-effects", project, ok=False)
        assert not output and expected in log, log


def verify_large_output(work):
    src, cache, lock = work / "large.cl", work / "latest.clcache", work / "reviewed.json"
    tail = "unverified proc tail() uses [] { [] return 0; }"
    src.write_text(tail)
    execute(CLC, "emit-c", src, "tail", "--incremental", cache)
    before = cache.read_bytes()
    # A compact expression can exceed the source byte limit when serialized.
    name = "x" * 63

    def sum_tree(n):
        if n == 1:
            return name
        return "(" + sum_tree(n // 2) + "+" + sum_tree(n - n // 2) + ")"

    src.write_text(f"intent T({name}:0..0)->0..0 {{uses [];ensures result=={sum_tree(15000)};}}"
                   "fn f implements T {return [] = 0;}")
    lock.write_bytes(execute(CLC, "contracts", src, "--strict")[0])
    assert src.stat().st_size < 1024 * 1024 < lock.stat().st_size
    # The proof pair stores this large contract once and still preserves
    # the prior C snapshot used below.
    args = [CLC, "check", src, "--require-contracts", lock, "--incremental", cache]
    output, log = execute(*args)
    assert "verified=1 proof_hits=0" in log and "cache=updated" in log and cache.read_bytes() != before, log
    before = cache.read_bytes()
    stamp = cache.stat().st_mtime_ns
    again, log = execute(*args)
    assert output == again and "verified=0 proof_hits=1" in log and "cache=unchanged" in log, log
    assert (cache.read_bytes(), cache.stat().st_mtime_ns) == (before, stamp)

    # A matching body alone cannot restore a proof after an interface edit.
    src.write_text(src.read_text().replace("result==", "result==1+"))
    output, log = execute(CLC, "check", src, "--incremental", cache, ok=False)
    assert not output and "postcondition T" in log, log
    assert (cache.read_bytes(), cache.stat().st_mtime_ns) == (before, stamp)

    # A single C body can exceed even the 4 MiB ordinary capture limit.
    # The cached next body must still be emitted exactly once after streaming.
    add = "[] a = " + "+".join(["1"] * 32) + ";\n"
    lines = "".join(f'[put] put("{i:04d}{"?" * 4090}\\n");\n' for i in range(245))
    src.write_bytes(("unverified proc main() uses [put] {\n[] var a = 0;\n" +
                     add * 450 + lines + "[] return 0;\n}\n" + tail).encode())
    args = [CLC, "emit-c", src, "main"]
    cold, _ = execute(*args)
    output, log = execute(*args, "--incremental", cache)
    assert len(cold) > 4 * 1024 * 1024 and output == cold, log
    assert "emitted=1 code_hits=1 cache=not-saved" in log, log
    assert cache.read_bytes() == before and set(work.iterdir()) == {src, cache, lock}


def verify_equality_paths(work):
    src, cache = work / "select.cl", work / "select.clcache"
    code = (ROOT / "examples/lookup.cl").read_text(encoding="utf-8")
    cold = [CLC, "check", src, "--strict"]
    warm = [*cold, "--incremental", cache]
    src.write_text(code)
    expected = execute(*cold)[0]
    assert b"(13 symbolic paths)" in expected
    assert execute(*warm)[0] == expected
    before = cache.read_bytes()
    out, log = execute(*warm)
    assert out == expected and "verified=0 proof_hits=1" in log and cache.read_bytes() == before
    # The last success and the all-different exit must both be checked
    # again after a body edit, even when the interface is identical.
    for old, new in (("return 11;", "return 10;"), ("return -1;", "return 11;")):
        src.write_text(code.replace(old, new))
        for command in (warm, cold):
            out, log = execute(*command, ok=False)
            assert not out and "proof-required Lookup" in log and cache.read_bytes() == before, log
    src.write_text(code.replace("key == names[11]) {", "!(names[11] != key)) {"))
    out, log = execute(*warm)
    assert out == expected == execute(*cold)[0] and "verified=1 proof_hits=0" in log, log
    assert "verified=0 proof_hits=1" in execute(*warm)[1]
    assert set(work.iterdir()) == {src, cache}


def verify_exclusion_probe(work):
    src, cache = work / "offset.cl", work / "offset.clcache"
    code = """intent Offset(a[3]: 0..9, k: 0..1, j: 0..1) -> 0..9 {
    uses []; requires a[k+1] != a[j+1];
    updates a[k+1] = 1; updates a[j+1] = 2; ensures result == 0;
}
proc offset implements Offset {
    [a,k] a[k+1] = 1; [a,j] a[j+1] = 2; [] return 0;
}
"""
    cold = [CLC, "emit-c", src, "offset", "--strict"]
    warm = [*cold, "--incremental", cache]
    src.write_text(code)
    assert execute(*warm)[0] == execute(*cold)[0]
    hit = "verified=0 proof_hits=1 emitted=0 code_hits=1 cache=unchanged"
    assert hit in execute(*warm)[1]

    # Reversed evidence requires a new proof, but the C body is unchanged.
    reverse = code.replace("a[k+1] != a[j+1]", "a[j+1] != a[k+1]")
    src.write_text(reverse)
    out, log = execute(*warm)
    assert out == execute(*cold)[0] and "verified=1 proof_hits=0 emitted=0 code_hits=1" in log, log
    previous = cache.read_bytes(), cache.stat().st_mtime_ns
    src.write_text(reverse.replace("!=", "<="))
    for cmd in (warm, cold):
        out, log = execute(*cmd, ok=False)
        assert not out and "update-overlap a" in log, log
        assert previous == (cache.read_bytes(), cache.stat().st_mtime_ns)
    src.write_text(reverse)
    assert hit in execute(*warm)[1] and previous == (cache.read_bytes(), cache.stat().st_mtime_ns)
    assert set(work.iterdir()) == {src, cache}


def verify_step_budget(work):
    src, cache = work / "steps.cl", work / "steps.clcache"
    args = [CLC, "check", src, "--strict"]
    warm = [*args, "--incremental", cache]

    def pad(index, width):
        params = ", ".join(f"x{i}: 0..1" for i in range(width))
        names = ",".join(f"x{i}" for i in range(width))
        value = " + ".join(f"(x{i} == 0 ? 0 : 0)" for i in range(width))
        return (f"intent Pad{index}({params}) -> 0..0 {{ uses []; ensures result == 0; }}\n"
                f"fn pad{index} implements Pad{index} {{ return [{names}] = {value}; }}\n")

    # 49 * 19,968 + 3,392 = 981,824 steps. The final inequality leaves
    # less than the worst case for a search, but enough for this proof.
    padding = "".join(pad(i, 8) for i in range(49)) + pad(49, 6)
    goal = """intent Goal(x: 0..100, y: 0..100) -> 0..0 {
    uses []; requires x == y; ensures result == 0;
}
proc goal implements Goal {
    [x,y] assert (x+1) % 7 == (y+1) % 7;
    [] return 0;
}
"""
    src.write_text(goal + padding)
    assert "verified=51 proof_hits=0" in execute(*warm)[1]
    before = cache.read_bytes()
    src.write_text(padding + goal)
    out, log = execute(*warm)
    assert "verified=0 proof_hits=51" in log and "cache=unchanged" in log, log
    assert out == execute(*args)[0] and cache.read_bytes() == before

    # Recompute the last proof after earlier hits. Its cost is local.
    src.write_text(padding + goal.replace("+1", "+2"))
    out, log = execute(*warm)
    assert "verified=1 proof_hits=50" in log and "verify goal" in log, log
    assert out == execute(*args)[0]
    before = cache.read_bytes()

    # A single new proof at the start pushes a later hit over budget.
    # The same sum must fail during fresh verification as well.
    src.write_text(pad(50, 8) + src.read_text())
    for command in (warm, args):
        out, log = execute(*command, ok=False)
        assert not out and "proof-budget" in log and cache.read_bytes() == before, log
        if command is warm:
            assert [s for s in log.splitlines() if s.startswith("verify ")] == ["verify pad50"], log

    # Earlier paths of the *same* proof must not decide whether to look
    # for equality on a later path. The actual global limit still applies.
    guards = "".join(f"[{v}] if ({v} == 0) {{ [] assert 1 == 1; }}\n" for v in "abcdef")
    repeated = goal.replace("y: 0..100", "y: 0..100," + ",".join(v + ":0..1" for v in "abcdef"))
    def load_paths(n):
        src.write_text(repeated.replace("[x,y] assert", guards + "[] assert 1 == 1;\n"*n + "[x,y] assert"))

    load_paths(5100)
    out, log = execute(*warm)
    # The entry equality has one viable sign. Six binary choices remain.
    assert b"64 symbolic paths" in out and out == execute(*args)[0], log
    assert "verified=0 proof_hits=1" in execute(*warm)[1]
    before = cache.read_bytes()
    load_paths(5200)
    for command in (warm, args):
        out, log = execute(*command, ok=False)
        assert not out and "proof-budget" in log and cache.read_bytes() == before, log


def verify_capacity(work):
    # The last hit can restore all 1,024 paths and exactly one million
    # steps. A changed import discards even an unaffordable old proof.
    for used, imports, expected in [
        (0, 0, b"1 1024 1000000 1024 1"),
        (1, 0, b"-1 0 1 1023 0"),
        (1, -1, b"0 0 1 1023 1"),
    ]:
        output, _ = execute(CLC, "run", ROOT / "compiler/core.cl", "restoreProof",
                            "0", str(used), "1023", "0", "1", str(imports), "1025001024", "--strict")
        assert output.strip() == expected, output

    # A check may retain 1024 old C bodies alongside 1024 new proof pairs.
    # The following emit replaces both C groups and reuses all 1024 proofs.
    src, cache = work / "table.cl", work / "latest.clcache"
    procs = [f"unverified proc p{i}() uses [] {{ [] return 0; }}" for i in range(1024)]
    functions = [f"intent I{i}() -> 0..0 {{ uses []; ensures result == 0; }} "
                 f"fn f{i} implements I{i} {{ return [] = 0; }}" for i in range(1024)]

    def build(declarations, entry, proofs):
        src.write_text("\n".join(declarations))
        args = [CLC, "emit-c", src, entry, "--incremental", cache]
        first, log = execute(*args)
        assert "damaged" not in log and "cache=not-saved" not in log, log[-300:]
        assert f"proof_hits={proofs} " in log and first == execute(*args[:-2])[0], log[-300:]
        second, log = execute(*args)
        assert first == second and "cache=unchanged" in log, log[-300:]
        assert f"proof_hits={proofs} emitted=0 code_hits=1024 " in log, log[-300:]
        assert cache.stat().st_size < 2 * 1024 * 1024

    build(procs, "p0", 0)
    src.write_text("\n".join(functions))
    graph = execute(CLC, "graph", src)[0].ljust(1024 * 1024, b" ")
    src.write_bytes(graph)
    check = [CLC, "check", src, "--incremental", cache]
    assert "cache=updated" in execute(*check)[1]
    before = cache.read_bytes()
    src.write_bytes(graph + b"\n")
    assert "1 MiB" in execute(*check, ok=False)[1] and cache.read_bytes() == before
    build(functions, "f0", 1024)
    before = cache.read_bytes()
    # The largest merge copies 512 names. A matching baseline and the
    # command itself must use the same sorted index after reordering.
    reviewed = work / "reviewed.json"
    ordered = execute(CLC, "contracts", src)[0]
    names = [row["fn"] for row in json.loads(ordered)["contracts"]]
    assert names == sorted(f"f{i}" for i in range(1024))
    reviewed.write_bytes(ordered)
    build(list(reversed(functions)), "f0", 1024)
    output, log = execute(CLC, "contracts", src, "--require-contracts", reviewed, "--incremental", cache)
    assert output == ordered and "proof_hits=1024 " in log and "cache=unchanged" in log, log[-300:]
    reviewed.unlink()
    assert cache.read_bytes() == before
    build(functions[:128] + procs[:896], "p0", 128)
    build(procs, "p0", 0)
    assert len(list(work.iterdir())) == 2


def verify_statement_shift(work):
    src, cache = work / "shift.cl", work / "shift.clcache"
    args = (CLC, "emit-c", src, "mixed", "--strict")
    warm = (*args, "--incremental", cache)
    mixed = """intent Mixed(items[2]: 0..9, x: 0..9) -> 0..9 {
    uses []; updates items[0] = x; ensures result == items[1];
}
proc mixed implements Mixed {
    [] var buf[3]: 0..9 = 0;
    [items] var old = items[1];
    [buf,old] buf[2] = old;
    [items,x] items[0] = x;
    [buf] return buf[2];
}
"""

    # Split proof-only padding to stay within the per-procedure row budget.
    # With two returns before mixed, buf moves from statement 3 to 8216,
    # exactly the old descriptor of parameter zero in the third intent.
    def pad(name, count):
        return (f"intent {name}() -> 0..0 {{ uses []; ensures result == 0; }}\n"
                f"proc {name.lower()} implements {name} {{ " + "[]assert 0<1;" * count + "[] return 0; }\n")

    src.write_text(pad("Pad", 0) + pad("Fill", 0) + mixed)
    original, _ = execute(*warm)
    shifted = pad("Pad", 4096) + pad("Fill", 8216 - 3 - 4096) + mixed
    src.write_text(shifted)
    code, log = execute(*warm)
    assert code == original == execute(*args)[0]
    assert "verified=2 proof_hits=1 emitted=0 code_hits=3" in log and "verify mixed" not in log, log
    output, log = execute(CLC, "run", src, "mixed", "4", "7", "2", "--strict", "--incremental", cache)
    assert output.strip() == b"7 2 7" and "proof_hits=3" in log, (output, log)

    saved = cache.read_bytes(), cache.stat().st_mtime_ns
    src.write_text(shifted.replace("var old = items[1]", "var old = items[0]"))
    output, log = execute(*warm, ok=False)
    assert not output and "proof-required Mixed" in log, log
    assert (cache.read_bytes(), cache.stat().st_mtime_ns) == saved
    src.write_text(shifted)
    code, log = execute(*warm)
    assert code == original and "proof_hits=3 emitted=0 code_hits=3 cache=unchanged" in log, log
    assert set(work.iterdir()) == {src, cache}


def verify_uniqueness(work):
    # A proof cache hit must still reconstruct the child's public solution
    # in this parse. The expression indices change when the caller moves.
    source = work / "batches.cl"
    cache = work / "batches.clcache"
    original = (ROOT / "examples/batches.cl").read_text(encoding="utf-8")
    args = [CLC, "emit-c", source, "batch", "--strict"]
    warm = [*args, "--incremental", cache]

    def emit(text, verified):
        source.write_text(text, encoding="utf-8")
        code, log = execute(*warm)
        assert code == execute(*args)[0]
        assert [s[7:] for s in log.splitlines() if s.startswith("verify ")] == verified, log
        return log

    emit(original, ["perBox", "batch"])
    pivot = original.index("intent Batch")
    moved = original[pivot:] + "\n" + original[:pivot]
    assert "cache=unchanged" in emit(moved, [])
    changed = moved.replace("quantity * boxes;", "boxes * quantity;")
    emit(changed, ["batch"])
    stable = cache.read_bytes()
    for invalid, reason in [
        (changed.replace("boxes > 0", "boxes >= 0"), "intent-uniqueness-unproved PerBox"),
        (changed.replace("boxes * quantity;", "boxes * (quantity / 2);"), "proof-required Batch"),
    ]:
        source.write_text(invalid, encoding="utf-8")
        code, log = execute(*warm, ok=False)
        assert not code and reason in log and cache.read_bytes() == stable, log
    assert "cache=unchanged" in emit(changed, [])

    # A guarded solution must also be reconstructed on a cache hit.
    signed = (ROOT / "examples/net_change.cl").read_text(encoding="utf-8")
    args[3] = "netChange"
    warm = [*args, "--incremental", cache]
    emit(signed, ["perChange", "netChange"])
    pivot = signed.index("intent NetChange")
    moved = signed[pivot:] + "\n" + signed[:pivot]
    assert "cache=unchanged" in emit(moved, [])
    caller = moved.replace("quantity * (after - before);", "(after - before) * quantity;")
    emit(caller, ["netChange"])
    updated = caller.replace("after != before", "after < before || after > before")
    emit(updated, ["perChange", "netChange"])
    stable = cache.read_bytes(), cache.stat().st_mtime_ns
    for broken, reason in [
        (updated.replace("after < before", "after <= before"), "intent-uniqueness-unproved PerChange"),
        (updated.replace("after < before", "after <= before", 1), "precondition PerChange"),
        (updated.replace("(after - before) * quantity;", "(before - after) * quantity;"), "proof-required NetChange")
    ]:
        source.write_text(broken, encoding="utf-8")
        for command in (warm, args):
            code, log = execute(*command, ok=False)
            assert not code and reason in log and (cache.read_bytes(), cache.stat().st_mtime_ns) == stable, log
    assert "cache=unchanged" in emit(updated, [])

    # Changing the public square must invalidate the unchanged caller.
    square = """intent Root(x:0..9) -> 0..9 { uses []; ensures result*result == 4*4; }
fn root implements Root { return [] = 4; }
intent Caller(x:0..9) -> 0..9 { uses [Root]; ensures result == 4; }
fn caller implements Caller { return [x,root] = root(x); }
"""
    args[3] = "caller"
    warm = [*args, "--incremental", cache]
    emit(square, ["root", "caller"])
    assert "cache=unchanged" in emit(square, [])
    stable = cache.read_bytes()
    source.write_text(square.replace("4*4", "5*5").replace("[] = 4", "[] = 5"), encoding="utf-8")
    for command in (warm, args):
        code, log = execute(*command, ok=False)
        assert not code and "postcondition Caller" in log and cache.read_bytes() == stable, log
    assert "cache=unchanged" in emit(square, [])


def verify_product_bounds(work):
    source, cache = work / "pairs.cl", work / "pairs.clcache"
    program = (ROOT / "examples/cross_pairs.cl").read_text(encoding="utf-8")
    args = [CLC, "emit-c", source, "crossPairs", "--strict"]
    warm = [*args, "--incremental", cache]
    source.write_text(program, encoding="utf-8")
    expected = execute(*args)[0]
    assert execute(*warm)[0] == expected
    before = cache.read_bytes(), cache.stat().st_mtime_ns
    # Keep the declared names and the contract intact. Halving the slope
    # loses the fixed sum and overflows at the right endpoint.
    for change, reason in [("6000000000 - left / 2", "overflow"),
                           ("6000000000 - left + 1", "output-range")]:
        source.write_text(program.replace("= 6000000000 - left;", "= " + change + ";"), encoding="utf-8")
        for command in (warm, args):
            code, log = execute(*command, ok=False)
            assert not code and reason in log, log
            assert (cache.read_bytes(), cache.stat().st_mtime_ns) == before
    source.write_text(program, encoding="utf-8")
    code, log = execute(*warm)
    assert code == expected and "verified=0 proof_hits=1 emitted=0 code_hits=1 cache=unchanged" in log, log
    assert set(work.iterdir()) == {source, cache}


    # Keep the same names while changing the guard or the required bound.
    # A non-strict comparison admits the rounded product itself.
    signed = """intent Signed<i64>(x: -9223372036854775808..9223372036854775807, d: -4..-2) -> 16..100 {
    uses []; requires x < 15/d && x >= 100/d; ensures result == d*x;
}
fn crossPairs implements Signed { return [x,d] = d*x; }
"""
    source.write_text(signed, encoding="utf-8")
    expected = execute(*args)[0]
    assert execute(*warm)[0] == expected
    before = cache.read_bytes(), cache.stat().st_mtime_ns
    for invalid in [signed.replace("x < 15/d", "x <= 15/d"), signed.replace("16..100", "17..100")]:
        source.write_text(invalid, encoding="utf-8")
        for cmd in (warm, args):
            code, log = execute(*cmd, ok=False)
            assert not code and "output-range" in log, log
            assert (cache.read_bytes(), cache.stat().st_mtime_ns) == before
    source.write_text(signed, encoding="utf-8")
    code, log = execute(*warm)
    assert code == expected and "verified=0 proof_hits=1 emitted=0 code_hits=1 cache=unchanged" in log, log
    assert set(work.iterdir()) == {source, cache}


def verify_withdrawal(work):
    source, cache = work / "withdrawal.cl", work / "withdrawal.clcache"
    valid = (ROOT / "examples/withdrawal.cl").read_text(encoding="utf-8")
    args = [CLC, "emit-c", source, "withdrawn", "--strict"]
    warm = [*args, "--incremental", cache]
    source.write_text(valid)
    original = execute(*args)[0]
    assert execute(*warm)[0] == original
    assert execute(CLC, "run", source, "withdrawn", "103", "96", "7", "--strict")[0].strip() == b"7"
    before = cache.read_bytes(), cache.stat().st_mtime_ns
    for altered, why in [
            (valid.replace("opening-quantity;", "opening-quantity && opening == 0;"), "empty-domain"),
            (valid.replace("-> 1..100", "-> 2..100"), "output-range"),
            (valid.replace("-> 1..100", "-> 1..99"), "output-range"),
            (valid.replace("remaining ==", "remaining <="), "output-range")]:
        source.write_text(altered)
        for cmd in (warm, args):
            code, log = execute(*cmd, ok=False)
            assert not code and why in log, log
            assert (cache.read_bytes(), cache.stat().st_mtime_ns) == before
    source.write_text(valid)
    code, log = execute(*warm)
    assert code == original and "verified=0 proof_hits=1 emitted=0 code_hits=1 cache=unchanged" in log, log
    assert set(work.iterdir()) == {source, cache}


def verify_affine_orders(work):
    src, cache = work / "fits.cl", work / "fits.clcache"
    code = (ROOT / "examples/fits.cl").read_text(encoding="utf-8")
    src.write_text(code)
    cold = [CLC, "emit-c", src, "fits", "--strict"]
    warm = [*cold, "--incremental", cache]
    original, log = execute(*warm)
    assert original == execute(*cold)[0] and "verified=1 proof_hits=0" in log, log
    before = cache.read_bytes(), cache.stat().st_mtime_ns
    for expression in ("header + payload + 1", "2 * header + payload", "payload - header"):
        src.write_text(code.replace("header + payload;", expression + ";"))
        bad, log = execute(*warm, ok=False)
        assert not bad and "proof-required Fits" in log and (cache.read_bytes(), cache.stat().st_mtime_ns) == before, log
    src.write_text(code)
    restored, log = execute(*warm)
    assert restored == original and "proof_hits=1 emitted=0 code_hits=1 cache=unchanged" in log, log
    src.write_text(code.replace("header + payload;", "2 * header + payload - header;"))
    changed, log = execute(*warm)
    assert changed == execute(*cold)[0] and "verified=1 proof_hits=0 emitted=1" in log, log
    assert set(work.iterdir()) == {src, cache}


def verify_step_order(work):
    src, cache = work / "step.cl", work / "step.clcache"
    code = (ROOT / "examples/count_wide.cl").read_text(encoding="utf-8")
    src.write_text(code)
    cold = [CLC, "emit-c", src, "countWide", "--strict"]
    warm = [*cold, "--incremental", cache]
    original, log = execute(*warm)
    assert original == execute(*cold)[0] and "verified=1 proof_hits=0" in log, log
    before = cache.read_bytes(), cache.stat().st_mtime_ns
    for statement, error in (("i + 0", "loop-decreases"), ("i + 2", "overflow"), ("1 - i", "local-range")):
        src.write_text(code.replace("1 + i", statement))
        bad, log = execute(*warm, ok=False)
        assert not bad and error in log and (cache.read_bytes(), cache.stat().st_mtime_ns) == before, log
    src.write_text(code)
    restored, log = execute(*warm)
    assert restored == original and "proof_hits=1 emitted=0 code_hits=1 cache=unchanged" in log, log
    src.write_text(code.replace("1 + i", "i + 1"))
    changed, log = execute(*warm)
    assert changed == execute(*cold)[0] and "verified=1 proof_hits=0 emitted=1" in log, log
    assert set(work.iterdir()) == {src, cache}


def verify_direct_return(work):
    src, cache = work / "total.cl", work / "total.clcache"
    terms = [f"v[{i}]" for i in range(128)]
    while len(terms) > 1:
        terms = [f"({x}+{y})" for x, y in zip(terms[::2], terms[1::2])]
    expr = terms[0]
    code = f"""intent Total<i64>(v[128]:0..100) -> 0..12800 {{ uses []; ensures result == {expr}; }}
proc total implements Total {{ [v] return {expr}; }}"""
    src.write_text(code)
    cold = [CLC, "emit-c", src, "total", "--strict"]
    warm = [*cold, "--incremental", cache]
    original = execute(*cold)[0]
    assert execute(*warm)[0] == original
    before = cache.read_bytes(), cache.stat().st_mtime_ns
    # Keep the result contract, then change just the final operand or add
    # a preceding statement. A matching return cannot skip an earlier error.
    for wrong, error in [
            (code.replace("return " + expr, "return " + expr.replace("v[127]", "v[126]")), "proof-required Total"),
            (code.replace("v[127]", "v[128]"), "index-range v"),
            (code.replace("..12800", "..12799"), "output-range total"),
            (code.replace("[v] return", "[] assert 1 == 2; [v] return"), "assertion")]:
        src.write_text(wrong)
        for cmd in (warm, cold):
            output, log = execute(*cmd, ok=False)
            assert not output and error in log and (cache.read_bytes(), cache.stat().st_mtime_ns) == before, log
    src.write_text(code)
    output, log = execute(*warm)
    assert output == original and "proof_hits=1 emitted=0 code_hits=1 cache=unchanged" in log, log
    src.write_text(code.replace("result == " + expr, expr + " == result"))
    output, log = execute(*warm)
    assert output == original and "verified=1 proof_hits=0" in log, log
    assert set(work.iterdir()) == {src, cache}


def verify_call_peaks(work):
    src, cache = work / "frames.cl", work / "frames.clcache"
    # A and B share a leaf. Each declaration order exercises a different
    # first visit. Updating the leaf changes every peak, but only its proof.
    def frame(name, width, children):
        inputs = ",".join(children)
        calls = ",".join(k.lower() for k in children)
        value = " + ".join(k.lower() + "()" for k in children) or "0"
        return (f"intent {name}() -> 0..0 {{ uses [{inputs}]; ensures result == 0; }}\n"
                f"proc {name.lower()} implements {name} {{ [] var scratch[{width}] = 0; [{calls}] return {value}; }}\n")

    args = [CLC, "effects", src, "--strict"]
    warm = [*args, "--incremental", cache]
    for order, width, hits in [("RABL", 7, 0), ("LBAR", 7, 4), ("RBAL", 12, 3)]:
        bodies = {"R": frame("R", 3, "AB"), "A": frame("A", 4, "L"),
                  "B": frame("B", 9, "L"), "L": frame("L", width, "")}
        src.write_text("".join(bodies[k] for k in order))
        data, log = execute(*warm)
        assert f"proof_hits={hits} " in log and data == execute(*args)[0], log
        peaks = {row["name"]: row["peakCells"] for row in json.loads(data)["functions"]}
        assert peaks == {"r": width+12, "a": width+4, "b": width+9, "l": width}, peaks
    assert set(work.iterdir()) == {src, cache}


def verify_elapsed(work):
    src, cache = work / "elapsed.cl", work / "elapsed.clcache"
    valid = (ROOT / "examples/elapsed.cl").read_text(encoding="utf-8")
    cold = [CLC, "emit-c", src, "elapsed", "--strict"]
    warm = [*cold, "--incremental", cache]
    src.write_text(valid)
    original = execute(*cold)[0]
    assert execute(*warm)[0] == original
    before = cache.read_bytes(), cache.stat().st_mtime_ns
    # Equality at tick 50 is legal. Either wider guard permits a negative duration.
    for changed in (valid.replace("last > 49", "last > 48"), valid.replace("first < 51", "first < 52")):
        src.write_text(changed)
        for command in (warm, cold):
            code, log = execute(*command, ok=False)
            assert not code and "output-range elapsed" in log, log
            assert (cache.read_bytes(), cache.stat().st_mtime_ns) == before
    src.write_text(valid)
    code, log = execute(*warm)
    assert code == original and "verified=0 proof_hits=1 emitted=0 code_hits=1 cache=unchanged" in log, log
    assert set(work.iterdir()) == {src, cache}


def verify_capacity_bounds(work):
    source, cache = work / "capacity.cl", work / "capacity.clcache"
    valid = (ROOT / "examples/capacity.cl").read_text(encoding="utf-8")
    args = [CLC, "emit-c", source, "totalUnits", "--strict"]
    warm = [*args, "--incremental", cache]
    source.write_text(valid, encoding="utf-8")
    original = execute(*args)[0]
    assert execute(*warm)[0] == original
    before = cache.read_bytes(), cache.stat().st_mtime_ns
    # The old proof must not cover a stricter claim or weakened guard.
    for invalid, reason in [(valid.replace("result <= capacity", "result < capacity"), "proof-required"),
                            (valid.replace("<= capacity-stored", "<= capacity"), "overflow")]:
        source.write_text(invalid, encoding="utf-8")
        for command in (args, warm):
            code, log = execute(*command, ok=False)
            assert not code and reason in log, log
            assert (cache.read_bytes(), cache.stat().st_mtime_ns) == before
    source.write_text(valid, encoding="utf-8")
    code, log = execute(*warm)
    assert code == original and "verified=0 proof_hits=1 emitted=0 code_hits=1 cache=unchanged" in log, log
    assert set(work.iterdir()) == {source, cache}


def verify_strings(work):
    src, cache = work / "types.cl", work / "types.clcache"
    # A proof-only join adds the translation-unit helper. The function
    # still computes the same number from the same parameter.
    measure = """intent Length(x: string) -> 0..4096 { uses []; ensures result == #x; }
fn length implements Length { return [x] = #x; }"""
    call = [CLC, "emit-c", src, "length", "--strict"]
    for index, program in enumerate((measure, measure.replace("#x;", '#x && result == #(x+"");', 1), measure)):
        src.write_text(program, encoding="utf-8")
        code, log = execute(*call, "--incremental", cache)
        assert code == execute(*call)[0] and (b"cl_text_join(" in code) == (index == 1)
        assert "verified=1 proof_hits=0" in log and f"code_hits={int(index > 0)}" in log, log

    # Same graph shape. Only the return type of the direct callee changes.
    # This changes the inferred let storage and selects content comparison.
    pattern = """intent Value() -> TYPE { uses []; ensures result == LITERAL; }
fn value implements Value { return [] = LITERAL; }
intent Same() -> 0..1 { uses [Value]; ensures result == 1; }
fn same implements Same {
    let x [value] = value();
    return [x] = x == x ? 1 : 0;
}
"""
    args = (CLC, "emit-c", src, "same", "--strict")
    for kind, literal in (("0..1", "1"), ("string", '"\u5b57"'), ("string", '"\u503c"'), ("0..1", "0")):
        src.write_text(pattern.replace("TYPE", kind).replace("LITERAL", literal), encoding="utf-8")
        cold = execute(*args)[0]
        assert (b"cl_text_different(" in cold) == (kind == "string")
        assert execute(*args, "--incremental", cache)[0] == cold
        code, log = execute(*args, "--incremental", cache)
        assert code == cold and "verified=0 proof_hits=2 emitted=0 code_hits=2 cache=unchanged" in log, log
    assert set(work.iterdir()) == {src, cache}

    # Reversing concatenation preserves all lengths and dependencies.
    # No invalid certificate or body may be installed under the old key.
    joined = (ROOT / "examples/join.cl").read_text(encoding="utf-8")
    args = (CLC, "emit-c", src, "atBoundary", "--strict")
    src.write_text(joined, encoding="utf-8")
    cold = execute(*args)[0]
    assert execute(*args, "--incremental", cache)[0] == cold
    before = cache.read_bytes()
    for wrong, reason in ((joined.replace("[a,b] = a + b", "[a,b] = b + a"), "proof-required"),
                          (joined.replace("result[0:#a] == a", "result[0:#a] == b"), "proof-required"),
                          (joined.replace("result[#a:#result]", "result[#a:#result+1]"), "slice-range"),
                          (joined.replace("4096", "4097"), "string-length")):
        src.write_text(wrong, encoding="utf-8")
        output, log = execute(*args, "--incremental", cache, ok=False)
        assert reason in log and not output and cache.read_bytes() == before, log
    src.write_text(joined, encoding="utf-8")
    warm, log = execute(*args, "--incremental", cache)
    assert warm == cold and "verified=0 proof_hits=2 emitted=0 code_hits=2 cache=unchanged" in log, log
    assert set(work.iterdir()) == {src, cache}

    # The cached proof must include both relative endpoints, even if
    # the dependency set and the total size of the joined text stay put.
    segment = (ROOT / "examples/message_segment.cl").read_text(encoding="utf-8")
    args = (CLC, "emit-c", src, "segment", "--strict")
    src.write_text(segment, encoding="utf-8")
    cold = execute(*args)[0]
    assert execute(*args, "--incremental", cache)[0] == cold
    before = cache.read_bytes()
    for changed in ("#tag+end:#tag+begin", "#tag+begin:#tag+end+1"):
        src.write_text(segment.replace("#tag+begin:#tag+end", changed), encoding="utf-8")
        output, log = execute(*args, "--incremental", cache, ok=False)
        assert "slice-range joined" in log and not output and cache.read_bytes() == before, log
    src.write_text(segment, encoding="utf-8")
    warm, log = execute(*args, "--incremental", cache)
    assert warm == cold and "verified=0 proof_hits=2 emitted=0 code_hits=2 cache=unchanged" in log, log
    assert set(work.iterdir()) == {src, cache}

    # A length comparison or a reversed predicate cannot reuse byte-order
    # evidence. A rejected edit must leave the single snapshot intact.
    code = (ROOT / "examples/text_order.cl").read_text(encoding="utf-8")
    args = (CLC, "emit-c", src, "compareText", "--strict")
    src.write_text(code, encoding="utf-8")
    cold = execute(*args)[0]
    assert execute(*args, "--incremental", cache)[0] == cold
    before = cache.read_bytes()
    for wrong in ("a <= b", "#b <= #a"):
        src.write_text(code.replace("b <= a", wrong), encoding="utf-8")
        result, log = execute(*args, "--incremental", cache, ok=False)
        assert not result and "proof-required CompareText" in log and cache.read_bytes() == before, log
    src.write_text(code, encoding="utf-8")
    warm, log = execute(*args, "--incremental", cache)
    assert warm == cold and "verified=0 proof_hits=2 emitted=0 code_hits=2 cache=unchanged" in log, log
    assert set(work.iterdir()) == {src, cache}

    # Length and byte access are part of the expression and proof keys.
    # A weakened condition cannot reuse an accepted proof.
    code = (ROOT / "examples/bytes.cl").read_text(encoding="utf-8")
    args = (CLC, "emit-c", src, "lastByte", "--strict")
    for spelling in (code, code.replace("#text == 0", 'text == ""'),
                     code.replace("#text == 0", "0 == #text")):
        src.write_text(spelling, encoding="utf-8")
        cold = execute(*args)[0]
        assert execute(*args, "--incremental", cache)[0] == cold
        warm, log = execute(*args, "--incremental", cache)
        assert warm == cold and "verified=0 proof_hits=3 emitted=0 code_hits=3 cache=unchanged" in log, log
    before = cache.read_bytes()
    src.write_text(code.replace("index < #text", "index <= #text"), encoding="utf-8")
    result, log = execute(*args, "--incremental", cache, ok=False)
    assert not result and "index-range" in log and cache.read_bytes() == before
    assert set(work.iterdir()) == {src, cache}

    # The native driver must split, link and reuse pointer-valued functions.
    exe = work / "greet.exe"
    build = [sys.executable, ROOT / "tools/build.py", "--clc", CLC, "--cc", GCC, "--strict",
             ROOT / "examples/strings.cl", "welcome", "-o", exe]
    execute(*build)
    before = set(work.iterdir())
    assert "linked=0" in execute(*build)[1] and set(work.iterdir()) == before
    for arg in ("", "\u4e2d\u6587🙂", "42"):
        assert execute(exe, arg)[0].strip() == (arg or "Guest").encode()


def verify_effects(work):
    src, exe, lock = work / "main.cl", work / "main.exe", work / "effects.json"
    program = """buffer data[1];
unverified proc main() uses [data] { [data] return data[0]; }
"""
    src.write_text(program, encoding="utf-8")
    lock.write_bytes(execute(CLC, "effects", src)[0])
    args = [sys.executable, ROOT / "tools/build.py", "--clc", CLC, "--cc", GCC,
            src, "main", "-o", exe, "--require-effects", lock]
    execute(*args)
    src.write_text(program.replace("return data[0];", "data[0] = 1; [] return 0;"), encoding="utf-8")
    cache = work / "main.exe.clcache"
    execute(CLC, "emit-c", src, "main", "--incremental", cache)
    reject_duplicate_baseline(args, "effects", src, lock)
    stable = {p: p.read_bytes() for p in work.iterdir()}
    for extra in ([], ["--clean"]):
        assert "effect-mismatch" in execute(*args, *extra, ok=False)[1]
        assert stable == {p: p.read_bytes() for p in work.iterdir()}


for check in (verify_store_protocol, verify_cache, verify_choice_order, verify_module_reuse, verify_choice_reuse,
              verify_entry_witness, verify_read_hints, verify_path_replay, verify_equality_paths, verify_exclusion_probe, verify_step_order,
              verify_affine_orders,
              verify_direct_return, verify_call_peaks, verify_elapsed,
              verify_product_bounds, verify_capacity_bounds, verify_withdrawal,
              verify_key_expressions, verify_raw_boundary, verify_strings, verify_i64, verify_native, verify_stream, verify_cc_identity, verify_project,
              verify_uniqueness, verify_member_order, verify_local_context, verify_policy, verify_manifest_policy,
              verify_effects, verify_step_budget, verify_capacity, verify_statement_shift, verify_large_output):
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as directory:
        check(Path(directory))
