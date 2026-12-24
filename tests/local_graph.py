"""Independently reconstruct the compiler's direct binding graph from JSON.

Run one graph export and one batch of local contexts. Optionally compare
every context against its individual query. No cache or extra files.
"""
import argparse
from functools import lru_cache
import json
from pathlib import Path
import re
import subprocess

PROJECT = Path(__file__).resolve().parents[1] / "compiler/compiler.cl"


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def clauses(definition):
    updates = definition.get("updates")
    if updates is None:
        return []
    return updates if isinstance(updates[0], list) else [updates]


def source_index():
    """Locate declarations in manifest order, ignoring comments and quoted code."""
    manifest = PROJECT.read_text(encoding="utf-8-sig")
    modules = json.loads(re.search(r"\bproject\s*(\[[^]]*])", manifest).group(1))
    token = re.compile(r'//.*|"(?:\\.|[^"\\])*"|\w+|\S')
    contracts, functions, buffers = {}, {}, {}
    for module in modules:
        path = (PROJECT.parent / module).resolve()
        words, locations = [], []
        for line, text in enumerate(path.read_text(encoding="utf-8-sig").splitlines(), 1):
            for word in token.findall(text):
                if not word.startswith("//"):
                    words.append(word)
                    locations.append((path, line))
        pos = 0
        while pos < len(words):
            exempt = words[pos] == "unverified"
            pos += int(exempt)
            kind, name = words[pos:pos+2]
            if kind == "buffer":
                require(name not in buffers, f"duplicate buffer {name}")
                buffers[name] = locations[pos+1]
                pos = words.index(";", pos) + 1
                continue
            require(kind in ("fn", "proc", "intent"), f"declaration at {locations[pos]}")
            block = words.index("{", pos)
            end, depth = block + 1, 1
            while depth:
                depth += (words[end] == "{") - (words[end] == "}")
                end += 1
            table = contracts if kind == "intent" else functions
            require(name not in table, f"duplicate definition {name}")
            table[name] = (words[pos:end], locations[pos:end], exempt)
            pos = end
    return contracts, functions, buffers


def anchors(definition, source):
    """Binding IDs follow declarations. Dataflow sites follow graph order."""
    contracts, functions, buffers = source
    name = definition.get("fn", definition.get("proc"))
    body, lines, exempt = functions[name]
    contracted = "fn" in definition
    require(exempt is definition["unverified"] and (body[0] == "fn") == ("nodes" in definition),
            f"{name}: implementation kind")
    if contracted:
        require(body[2:4] == ["implements", definition["intent"]], f"{name}: intent")
        header, where, _ = contracts[definition["intent"]]
    else:
        header, where = body, lines
    first = header.index("(")
    last = header.index(")", first)
    bindings = [(header[i], "parameter", where[i]) for i in range(first+1, last)
                if header[i-1] in ("(", ",")]
    params = [p[0] for p in definition["inputs"]] if contracted else definition["args"]
    require([b[0] for b in bindings] == params, f"{name}: parameters")

    def edges(words, start):
        stop = words.index("]", start)
        return words[start+1:stop:2], stop + 1

    uses, end = edges(header, header.index("uses", last) + 1)
    require(uses == definition["uses"], f"{name}: declared uses")
    sites = []
    if contracted:
        for i in range(end+1, len(header)-1):
            if header[i-1] == ";":
                sites.append((where[i], []))
        if "body" in definition:
            bindings.append(("result", "result", where[1]))
    else:
        bindings.extend((b, "buffer", buffers[b]) for b in uses if b in buffers)
    start = body.index("{") + 1
    if "nodes" in definition:
        nodes = {}
        split = None
        for i in range(start, len(body)-1):
            if body[i-1] not in ("{", ";"):
                continue
            kind = body[i]
            if kind == "split":
                split = lines[i+1]
            elif kind in ("let", "return"):
                key = body[i+1] if kind == "let" else "result"
                bindings.append((key, "let" if kind == "let" else "result",
                                 lines[i+1] if kind == "let" else lines[i]))
                nodes[key] = (lines[i], edges(body, body.index("[", i))[0])
        ordered = [n["id"] for n in definition["nodes"]]
        require(len(nodes) == len(ordered) and set(nodes) == set(ordered), f"{name}: nodes")
        sites.extend(nodes[key] for key in ordered)
        require((split is not None) == ("split" in definition), f"{name}: split declaration")
        if split is not None:
            sites.append((split, []))
    else:
        # Only a statement or a loop proof starts a dependency list.
        # Array subscripts and type declarations never start a statement.
        for i in range(start, len(body)-1):
            if body[i] != "[":
                continue
            proof = body[i-1] in ("invariant", "decreases") and body[i-2] in (")", ";")
            if not proof and body[i-1] not in ("{", "}", ";"):
                continue
            deps, first = edges(body, i)
            sites.append((lines[i-1 if proof else i], deps))
            if body[first] == "var":
                bindings.append((body[first+1], "local", lines[first+1]))
    return bindings, sites


@lru_cache(maxsize=None)
def resolved(path):
    return Path(path).resolve()


def location(item):
    loc = item["location"]
    require(type(loc["line"]) is int, f"invalid location {loc}")
    return resolved(loc["file"]), loc["line"]


def inspect(definition, view, updates, source, intents):
    name = definition.get("fn", definition.get("proc"))
    contracted = "fn" in definition
    require(view["function"] == name and view["unverified"] is definition["unverified"]
            and view["variable"] is None, name)
    bindings = view["bindings"]
    expected, positions = anchors(definition, source)
    ids = list(range(1, len(expected)+1))
    require(len(bindings) == len(expected) and view["matches"] == ids
            and all(type(i) is int for i in view["matches"]), f"{name}: binding IDs")
    require(len(view["sites"]) == len(positions), f"{name}: site count")
    sites = iter(enumerate(view["sites"], 1))
    # Independent of the compiler's slot numbers. Seed parameters, buffers
    # and dataflow nodes, but introduce block locals only after their RHS.
    known = {}
    used = set()
    for i, (key, kind, at) in enumerate(expected, 1):
        b = bindings[i-1]
        require(type(b["id"]) is int and (b["id"], b["name"], b["kind"], location(b)) ==
                (i, key, kind, at), f"{name}: declaration {i} expected {key} at {at}, got {b}")
        if kind != "local":
            known[key] = i
    declared = iter(b for b in bindings if b["kind"] == "local")

    def check(kind, scope, exprs, *, targets=(), writes=(), deps=(), parent=0, arm="body", store=None):
        index, site = next(sites)
        at, listed = positions[index-1]
        require(type(site["id"]) is int and site["id"] == index and type(site["parent"]) is int,
                f"{name}: site ID {index}")
        require(location(site) == at and listed == list(deps) == site["depends"],
                f"{name}: site {index} expected {at} and {listed}, got {site}")
        actual = (site["kind"], site["parent"], site["arm"])
        require(actual == (kind, parent, arm), f"{name}: unexpected parent or kind {site}")
        reads, write, calls = set(), set(writes), set()

        def visit(expr):
            if isinstance(expr, str) and expr.isidentifier():
                require(expr in scope, f"{name}: unknown binding {expr}")
                reads.add(scope[expr])
            if not isinstance(expr, list) or expr[0] == "text":
                return
            op, *args = expr
            if op == "call":
                callee, *args = args
                calls.add(callee)
                for j in updates.get(callee, ()):
                    arg = args[j]
                    write.add(scope[arg[1] if isinstance(arg, list) and arg[0] == "slice" else arg])
            for arg in args:
                visit(arg)

        for expr in exprs:
            visit(expr)
        # The declared list names what is consumed. A scalar assignment
        # only writes its destination, whereas an indexed store names the
        # array in the list even when its old value is never read.
        if arm != "contract" and kind != "split":
            names = {expected[i-1][0] for i in reads.union(targets)} | calls
            if store is not None:
                names.add(store)
            require(len(deps) == len(names) and set(deps) == names,
                    f"{name}: site {index} dependencies {deps} do not describe {names}")
        used.update(intents[c] if contracted else c for c in calls)
        used.update(expected[i-1][0] for i in reads | write if expected[i-1][1] == "buffer")
        for key, want in dict(reads=reads, writes=write, targets=targets, calls=calls).items():
            got = site[key]
            item_type = str if key == "calls" else int
            require(isinstance(got, list) and all(type(v) is item_type for v in got)
                    and len(got) == len(want) and set(got) == set(want),
                    f"{name}: site {site['id']} {key} expected {want}, got {got}")
        return site["id"]

    def block(statements, scope, parent=0, arm="body"):
        for deps, kind, *args in statements:
            writes, targets, exprs = [], [], [args[-1]]
            store = None
            if kind == "var":
                local = next(declared)
                require(local["name"] == args[0], f"{name}: declaration order {local}")
                writes.append(local["id"])
                if contracted and isinstance(args[1][0], str):
                    exprs.append(args[1][0])  # Dynamic length.
            elif kind == "set":
                lhs = args[0]
                if isinstance(lhs, list):
                    _, lhs, index = lhs
                    store = lhs
                    exprs.append(index)
                writes.append(scope[lhs])
            elif kind == "return" and contracted:
                writes.append(known["result"])
            elif kind in ("seal", "release"):
                targets, exprs = [scope[args[0]]], []
            elif kind in ("if", "while"):
                exprs = [args[0]]
            index = check(kind, scope, exprs, targets=targets, writes=writes,
                          deps=deps, parent=parent, arm=arm, store=store)
            if kind == "var":
                scope[args[0]] = local["id"]
            elif kind == "if":
                block(args[1], scope.copy(), index, "then")
                block(args[2], scope.copy(), index, "else")
            elif kind == "while":
                if contracted:
                    inv, test, rank, measure = args[1]
                    check("invariant", scope, [test], deps=inv, parent=index, arm="proof")
                    check("decreases", scope, [measure], deps=rank, parent=index, arm="proof")
                block(args[-1], scope.copy(), index, "body")

    if contracted:
        if definition["requires"] is not None:
            check("requires", known, [definition["requires"]], arm="contract")
        for target, *exprs in clauses(definition):
            check("updates", known, exprs, targets=[known[target]], arm="contract")
        kind = "ensures" if "ensures" in definition else "allows"
        check(kind, known, [definition[kind]], arm="contract")
    for node in definition.get("nodes", []):
        kind = "return" if node["id"] == "result" else "let"
        check(kind, known, [node["expr"]], writes=[known[node["id"]]], deps=node["depends"])
    if "split" in definition:
        check("split", known, [definition["split"][0]], arm="proof")
    block(definition.get("body", []), known.copy())
    require(next(sites, None) is None and next(declared, None) is None, f"{name}: extra entries")
    require(len(used) == len(definition["uses"]) and used == set(definition["uses"]),
            f"{name}: actual uses {used} differ from the declaration")


def audit(graph, batch, individual=None):
    require(type(batch["version"]) is int and batch["version"] == 1
            and isinstance(batch["functions"], list), "unexpected local context format")
    source = source_index()
    contracts, functions, buffers = source
    # The graph schedules contracts topologically. The batch instead
    # follows definition order, with contracted implementations first.
    names = [n for n, (tokens, _, _) in functions.items() if tokens[2] == "implements"]
    raw = [n for n, (tokens, _, _) in functions.items() if tokens[2] != "implements"]
    intents = {f["fn"]: f["intent"] for f in graph["functions"]}
    require(len(graph["functions"]) == len(names) == len(contracts)
            and set(intents) == set(names) and set(intents.values()) == set(contracts),
            "contract coverage differs from source")
    require([f["proc"] for f in graph["procedures"]] == raw, "procedure coverage differs from source")
    require([b[0] for b in graph["buffers"]] == list(buffers), "buffer coverage differs from source")
    require([v["function"] for v in batch["functions"]] == names + raw,
            "missing, repeated or out-of-order local contexts")
    definitions = {f.get("fn", f.get("proc")): f for f in graph["functions"] + graph["procedures"]}
    updates = {f["fn"]: {[p[0] for p in f["inputs"]].index(target) for target, *_ in clauses(f)}
               for f in graph["functions"] if "updates" in f}
    binding_count = site_count = 0
    for view in batch["functions"]:
        name = view["function"]
        inspect(definitions[name], view, updates, source, intents)
        if individual is not None:
            require(view == individual(name), f"{name}: batch and individual contexts differ")
        binding_count += len(view["bindings"])
        site_count += len(view["sites"])
    print(f"Matched {len(definitions)} definitions, {binding_count} bindings and {site_count} sites.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("clc", type=Path)
    parser.add_argument("--compare-individual", action="store_true",
                        help="also compare each batched definition with a separate --locals query")
    cli = parser.parse_args()

    def invoke(command, *args):
        run = subprocess.run([cli.clc.resolve(), command, PROJECT, *args],
                             capture_output=True, timeout=30)
        require(run.returncode == 0, run.stderr.decode(errors="replace"))
        return json.loads(run.stdout)

    def individual(name):
        return invoke("context", name, "--locals")

    audit(invoke("graph"), invoke("context", "--locals"),
          individual if cli.compare_individual else None)


if __name__ == "__main__":
    main()

