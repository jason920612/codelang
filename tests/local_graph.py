"""Independently reconstruct the compiler's direct binding graph from JSON.

Check both batched local contexts, waves, cross-file declarations and a full reference list.
Optionally compare every local context against its individual query.
"""
import argparse
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path
import re
import subprocess
import tempfile

PROJECT = Path(__file__).resolve().parents[1] / "compiler/compiler.cl"


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def same_json(a, b):
    """JSON booleans must never stand in for integer IDs or literals."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(same_json(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(same_json(x, y) for x, y in zip(a, b))
    return a == b


def clauses(definition):
    updates = definition.get("updates")
    if updates is None:
        return []
    return updates if isinstance(updates[0], list) else [updates]


def signature(definition):
    """Parameter IDs precede all other declarations in the target function."""
    names = [p[0] for p in definition["inputs"]] if "fn" in definition else definition["args"]
    changed = {target for target, *_ in clauses(definition)}
    require(changed <= set(names), "unknown update target")
    return [dict(binding=i, name=name, access="readwrite" if name in changed else "read")
            for i, name in enumerate(names, 1)]


def source_index():
    """Locate declarations in manifest order, ignoring comments and quoted code."""
    manifest = PROJECT.read_text(encoding="utf-8-sig")
    modules = json.loads(re.search(r"\bproject\s*(\[[^]]*])", manifest).group(1))
    token = re.compile(r'//.*|"(?:\\.|[^"\\])*"|\w+|\S')
    contracts, functions, buffers, line_counts = {}, {}, {}, {}
    for module in modules:
        path = (PROJECT.parent / module).resolve()
        words, locations = [], []
        lines = path.read_text(encoding="utf-8-sig").splitlines()
        line_counts[path] = len(lines)
        for line, text in enumerate(lines, 1):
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
    return contracts, functions, buffers, line_counts


def dataflow(name, nodes):
    """Rebuild the schedule solely from source declarations and edge lists."""
    require("result" in nodes, f"{name}: missing result")
    lets = nodes.keys() - {"result"}
    active, levels, order = set(), {}, []

    def visit(key):
        require(key not in active, f"{name}: cycle at {key}")
        if key not in levels:
            active.add(key)
            # Only lets have a local producer. Parameters and calls
            # introduce no scheduling edge within this function.
            level = 0
            for dep in nodes[key][1]:
                if dep in lets:
                    level = max(level, 1 + visit(dep))
            active.remove(key)
            levels[key] = level
            order.append(key)
        return levels[key]

    depth = visit("result")
    require(len(order) == len(nodes), f"{name}: unreachable nodes {nodes.keys() - levels.keys()}")
    # Within a parallel wave, declarations retain source order.
    waves = [[] for _ in range(depth + 1)]
    for key in nodes:
        waves[levels[key]].append(key)
    return order, waves


def anchors(definition, source):
    """Binding IDs follow declarations. Pure sites follow source-derived DFS."""
    contracts, functions, buffers, _ = source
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
    sites, waves = [], []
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
                require(key not in nodes, f"{name}: duplicate node {key}")
                bindings.append((key, "let" if kind == "let" else "result",
                                 lines[i+1] if kind == "let" else lines[i]))
                nodes[key] = (lines[i], edges(body, body.index("[", i))[0])
        order, waves = dataflow(name, nodes)
        want = [(key, nodes[key][1]) for key in order]
        got = [(node["id"], node["depends"]) for node in definition["nodes"]]
        require(got == want, f"{name}: expected DFS and edges {want}, got {got}")
        sites.extend(nodes[key] for key in order)
        require((split is not None) == ("split" in definition), f"{name}: split declaration")
        if split is not None:
            sites.append((split, []))
    else:
        # Only a statement or a loop proof starts a dependency list.
        # Array subscripts and type declarations never start a statement.
        split = None
        for i in range(start, len(body)-1):
            if body[i-1:i+1] == ["{", "split"] and i >= 2 and body[i-2] == "proof":
                require(contracted and split is None, f"{name}: unexpected procedure split")
                split = lines[i+1]
            if body[i] != "[":
                continue
            proof = body[i-1] in ("invariant", "decreases") and body[i-2] in (")", ";")
            if not proof and body[i-1] not in ("{", "}", ";"):
                continue
            deps, first = edges(body, i)
            sites.append((lines[i-1 if proof else i], deps))
            if body[first] == "var":
                bindings.append((body[first+1], "local", lines[first+1]))
        require((split is not None) == ("split" in definition), f"{name}: procedure split declaration")
        if split is not None:
            sites.append((split, []))
    return bindings, sites, waves


@lru_cache(maxsize=None)
def resolved(path):
    return Path(path).resolve()


def location(item):
    loc = item["location"]
    require(type(loc["line"]) is int, f"invalid location {loc}")
    return resolved(loc["file"]), loc["line"]


def inspect(definition, view, signatures, source, intents, totals):
    name = definition.get("fn", definition.get("proc"))
    contracted = "fn" in definition
    line_counts = source[3]
    require(view["function"] == name and view["unverified"] is definition["unverified"]
            and view["variable"] is None, name)
    bindings = view["bindings"]
    expected, positions, waves = anchors(definition, source)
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

    def check(kind, scope, value=None, *, targets=(), defines=0, destination=None,
              update_index=None, length=0, split=0, deps=(), parent=0, arm="body"):
        index, site = next(sites)
        at, listed = positions[index-1]
        require(type(site["id"]) is int and site["id"] == index and type(site["parent"]) is int,
                f"{name}: site ID {index}")
        require(location(site) == at and listed == list(deps) == site["depends"],
                f"{name}: site {index} expected {at} and {listed}, got {site}")
        actual = (site["kind"], site["parent"], site["arm"])
        require(actual == (kind, parent, arm), f"{name}: unexpected parent or kind {site}")
        label = f"{name}: site {index}"
        links = site["links"]
        require(isinstance(links["nodes"], list), f"{label} missing expression nodes")
        nodes = iter(links["nodes"])
        seen = set()
        # One first-touch order per site. A write destination later read
        # on the RHS keeps its original position in both projections.
        references, calls = {}, {}
        if length or split:
            references[length or split] = {"read"}

        def visit(expr, access="read"):
            # Traverse the exported program graph, not the links. Consume one
            # node after all of its children. Unique IDs, exact input lists
            # and the roots below suffice to reconstruct this site's forest.
            if expr is None:
                return 0
            if isinstance(expr, list):
                op, *args = expr
                if op == "-" and len(args) == 1:
                    op = "neg"
            elif isinstance(expr, str) and expr.isidentifier():
                op, args = "id", [expr]
            else:
                op, args = "num", [expr]
            extra, params = {}, []
            if op in ("id", "at", "slice", "span"):
                require(op != "span" or access == "read", f"{label} non-read access for {op}")
                require(not (access == "write" and op == "slice" or access == "readwrite" and op == "at"),
                        f"{label} unexpected {access} for {op}")
                key, *args = args
                require(key in scope, f"{label} unknown binding {key}")
                binding = scope[key]
                extra = dict(binding=binding, access=access)
                references.setdefault(binding, set()).add(access)
            else:
                require(access == "read", f"{label} invalid write to {expr}")
                if op in ("num", "text"):
                    literal, = args
                    extra, args = dict(value=literal), []
                elif op == "call":
                    callee, *args = args
                    calls[callee] = None
                    builtin = callee not in signatures
                    params = signatures.get(callee, [])
                    require(builtin or len(args) == len(params), f"{label} arity of {callee}")
                    extra = dict(callee=callee, builtin=builtin, parameters=params)
                    totals["calls"] += 1
                    totals["parameters"] += len(params)
            # A writable slice still reads its offset and its width.
            children = [visit(arg, params[j]["access"] if params else "read")
                        for j, arg in enumerate(args)]
            node = next(nodes, None)
            require(isinstance(node, dict), f"{label} missing {op} node")
            ident, line = node["id"], node["line"]
            require(type(ident) is int and 1 <= ident <= 131071 and ident not in seen,
                    f"{label} repeated or invalid node ID {ident}")
            require(type(line) is int and 1 <= line <= line_counts[at[0]], f"{label} node line {line}")
            seen.add(ident)
            expected_node = dict(id=ident, op=op, line=line, inputs=children, **extra)
            require(same_json(node, expected_node), f"{label} expected {expected_node}, got {node}")
            return ident

        dest = visit(destination, "write")
        subscript = visit(update_index)
        root = visit(value)
        if defines:
            references.setdefault(defines, set()).add("write")
        reads = [i for i, modes in references.items() if modes != {"write"}]
        writes = [i for i, modes in references.items() if modes != {"read"}]
        totals["nodes"] += len(seen)
        require(len(seen) == len(links["nodes"]), f"{label} extra expression nodes")
        roots = dict(value=root, destination=dest, index=subscript, length=length, defines=defines)
        require(same_json({k: v for k, v in links.items() if k != "nodes"}, roots),
                f"{label} expected links {roots}")
        # The declared list names what is consumed. A scalar assignment
        # only writes its destination, whereas an indexed store names the
        # array in the list even when its old value is never read.
        if arm != "contract" and kind != "split":
            names = {expected[i-1][0] for i in (*reads, *targets)} | calls.keys()
            if isinstance(destination, list):
                names.add(destination[1])
            require(len(deps) == len(names) and set(deps) == names,
                    f"{name}: site {index} dependencies {deps} do not describe {names}")
        used.update(intents[c] if contracted else c for c in calls)
        used.update(expected[i-1][0] for i in references if expected[i-1][1] == "buffer")
        for key, want in dict(reads=reads, writes=writes, targets=list(targets), calls=list(calls)).items():
            got = site[key]
            require(same_json(got, want),
                    f"{name}: site {site['id']} {key} expected {want}, got {got}")
        return site["id"]

    def block(statements, scope, parent=0, arm="body"):
        for deps, kind, *args in statements:
            defines = length = 0
            targets, value, destination = [], args[-1], None
            if kind == "var":
                local = next(declared)
                require(local["name"] == args[0], f"{name}: declaration order {local}")
                defines = local["id"]
                if contracted and isinstance(args[1][0], str):
                    length = scope[args[1][0]]
            elif kind == "set":
                destination = args[0]
            elif kind == "return" and contracted:
                defines = known["result"]
            elif kind in ("seal", "release"):
                targets, value = [scope[args[0]]], None
            elif kind in ("if", "while"):
                value = args[0]
            index = check(kind, scope, value, targets=targets, defines=defines, destination=destination,
                          length=length, deps=deps, parent=parent, arm=arm)
            if kind == "var":
                scope[args[0]] = local["id"]
            elif kind == "if":
                block(args[1], scope.copy(), index, "then")
                block(args[2], scope.copy(), index, "else")
            elif kind == "while":
                if contracted:
                    inv, test, rank, measure = args[1]
                    check("invariant", scope, test, deps=inv, parent=index, arm="proof")
                    check("decreases", scope, measure, deps=rank, parent=index, arm="proof")
                block(args[-1], scope.copy(), index, "body")

    if contracted:
        # A postcondition sees the inputs and result. Forward lets are
        # visible to the implementation alone, and result is write-only there.
        inputs = {p[0]: known[p[0]] for p in definition["inputs"]}
        if definition["requires"] is not None:
            check("requires", inputs, definition["requires"], arm="contract")
        for target, index, value in clauses(definition):
            check("updates", inputs, value, update_index=index, targets=[inputs[target]], arm="contract")
        kind = "ensures" if "ensures" in definition else "allows"
        check(kind, dict(inputs, result=known["result"]), definition[kind], arm="contract")
    # Declarations assign IDs up front. An expression may read a let
    # only after the producer has run in the independently checked order.
    scope = inputs.copy() if contracted else known.copy()
    for node in definition.get("nodes", []):
        kind = "return" if node["id"] == "result" else "let"
        check(kind, scope, node["expr"], defines=known[node["id"]], deps=node["depends"])
        if kind == "let":
            scope[node["id"]] = known[node["id"]]
    block(definition.get("body", []), scope)
    if "split" in definition:
        check("split", inputs, split=inputs[definition["split"][0]], arm="proof")
    require(next(sites, None) is None and next(declared, None) is None, f"{name}: extra entries")
    require(len(used) == len(definition["uses"]) and used == set(definition["uses"]),
            f"{name}: actual uses {used} differ from the declaration")
    return waves


def audit(graph, batch, linked, individual=None, context=None):
    for version, data in ((1, batch), (2, linked)):
        require(type(data["version"]) is int and data["version"] == version
                and isinstance(data["functions"], list), f"unexpected v{version} context format")
    source = source_index()
    contracts, functions, buffers, _ = source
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
    for data in (batch, linked):
        require([v["function"] for v in data["functions"]] == names + raw,
                "missing, repeated or out-of-order local contexts")
    definitions = {f.get("fn", f.get("proc")): f for f in graph["functions"] + graph["procedures"]}
    signatures = {name: signature(f) for name, f in definitions.items()}
    totals = Counter()
    schedules = {}
    binding_count = site_count = 0
    for plain, view in zip(batch["functions"], linked["functions"]):
        name = view["function"]
        projected = dict(view, sites=[{k: v for k, v in site.items() if k != "links"}
                                      for site in view["sites"]])
        require(same_json(plain, projected), f"{name}: --links changed the --locals context")
        waves = inspect(definitions[name], view, signatures, source, intents, totals)
        if len(waves) > 1:
            schedules[name] = waves
        if individual is not None:
            for flag, expected in (("--locals", plain), ("--links", view)):
                require(same_json(expected, individual(name, flag)),
                        f"{name}: batch and individual {flag} contexts differ")
        binding_count += len(view["bindings"])
        site_count += len(view["sites"])
    # The batch formats omit waves. Query only the largest nontrivial DAG.
    if context is not None and schedules:
        name = max(schedules, key=lambda n: sum(map(len, schedules[n])))
        result = context(name)
        require(same_json(result["definition"], definitions[name]), f"{name}: context definition")
        require(same_json(result["waves"], schedules[name]),
                f"{name}: expected waves {schedules[name]}, got {result['waves']}")
    print(f"Matched {len(definitions)} definitions, {binding_count} bindings, {site_count} sites, "
          f"{totals['nodes']} nodes, {totals['calls']} calls and {totals['parameters']} parameters.")


def check_binding_locations(invoke):
    # Intents and implementations have opposite orders. Both branches
    # reuse the result slot, and the next procedure reuses the name.
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory).resolve()
        api, impl, project, wire = (root / name for name in ("api.cl", "impl.cl", "unit.clproj", "graph.json"))
        project.write_text('project ["api.cl","impl.cl"];')
        api.write_text("""intent Other(
    temp: 0..1) -> 0..1 { uses []; ensures result == temp; }
intent Echo(
    x: 0..1) -> 0..1 { uses []; ensures result == x; }
""")
        impl.write_text("""proc echo implements Echo {
    [x] if (x == 0) {
        [x] var
            temp = x;
        [temp] return temp;
    } else {
        [x] var
            temp = x;
        [temp] return temp;
    }
}
proc other implements Other { [temp] return temp; }
""")
        text = json.dumps(invoke("graph", source=project), indent=2)
        wire.write_text(text)
        # The binding points at the name, one line after "var" in both
        # inputs. In graph mode positions belong to the JSON file itself.
        rows = [(wire, i+1) for i, line in enumerate(text.splitlines(), 1) if line.strip() == '"var",']
        # Both local records now have identical names, categories and
        # source positions. Their statement links must still be distinct.
        compact = root / "inline.json"
        compact.write_text(json.dumps(json.loads(text)))
        for path, locals_ in ((project, [(impl, 4), (impl, 8)]), (wire, rows), (compact, [(compact, 1)] * 2)):
            echo, other = invoke("context", "--links", source=path)["functions"]
            if path == project:
                require([location(b) for b in echo["bindings"][:2] + other["bindings"]] ==
                        [(api, 4), (api, 3), (api, 2), (api, 1)], "incorrect intent declaration locations")
            require([location(b) for b in echo["bindings"][2:]] == locals_, f"{path}: sibling declarations")
            filtered = invoke("context", "echo", "temp", "--links", source=path)
            require(same_json(filtered, dict(echo, variable="temp", matches=[3, 4], sites=echo["sites"][2:])),
                    f"{path}: filtered sibling bindings")
            left, first, right, second = filtered["sites"]
            accesses = [left["writes"], first["reads"], right["writes"], second["reads"], other["sites"][-1]["reads"]]
            require(other["bindings"][0]["name"] == "temp" and same_json(accesses, [[3], [3], [4], [4], [1]]),
                    f"{path}: stale binding")


def check_filtered_access(invoke):
    # The first two sites are hidden by a query for b. Both touch x. A
    # stale mode would suppress x, and a stale call bit would suppress empty.
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        source, wire = root / "access.cl", root / "access.json"
        source.write_text("""intent Sized(seed: 0..1, n: 1..3) -> 0..1 { uses []; ensures result == seed; }
proc sized implements Sized {
    [seed] var x: 0..1 = seed;
    [n] var a[n]: 0..1 = 0;
    [x] return x;
}
unverified proc empty() uses [] { [] return 0; }
unverified proc tracked(a,b) uses [empty] {
    [a] var x = a;
    [x,empty] x = x+empty();
    [x,b,empty] x = x+b+empty();
    [b,x] return b+x;
}
""")
        wire.write_text(json.dumps(invoke("graph", source=source)))
        for path in (source, wire):
            for flag in ("--locals", "--links"):
                empty = invoke("context", "empty", flag, source=path)
                require(empty["variable"] is None and empty["unverified"] is True
                        and empty["bindings"] == empty["matches"] == [], f"{path}: empty dictionary")
                suffix = ("--links",) if flag == "--links" else ()
                invoke("context", "empty", "missing", *suffix, source=path, error="unknown-variable missing")
                # The hidden initializer reads seed, not the length n. The first
                # recorded access must belong to this site before defining a.
                sized = invoke("context", "sized", "n", *suffix, source=path)
                site, = sized["sites"]
                require(same_json([site["reads"], site["writes"]], [[2], [5]])
                        and (not suffix or same_json([site["links"]["length"], site["links"]["defines"]], [2, 5])),
                        f"{path}: stale length binding after a filtered declaration")
                named = invoke("context", "tracked", "b", *suffix, source=path)
                actual = [[s["id"], s["reads"], s["writes"], s["calls"]] for s in named["sites"]]
                require(named["variable"] == "b" and same_json(named["matches"], [2])
                        and same_json(actual, [[3, [3, 2], [3], ["empty"]], [4, [2, 3], [], []]]),
                        f"{path}: leaked access mode or call, or wrong read/write order")


def check_body_boundaries(invoke):
    # The graph reader and source reader must agree across definitions
    # with no statement rows, including both ends of the raw section.
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / "ordered.cl"
        wire = source.with_suffix(".json")
        prefix = """intent Echo(len: 0..2) -> 0..2 { uses []; ensures result == len; }
proc echo implements Echo {
    [len] if (len == 0) {
        [len] var put = len;
        [put] return put;
    } else {
        [len] var later = len;
        [later] return later;
    }
    proof { split len at 1; }
}
intent Zero() -> 0..0 { uses []; ensures result == 0; }
fn zero implements Zero { return [] = 0; }
"""
        tail = """unverified proc later() uses [] { [] var firstRaw = 1; [firstRaw] return firstRaw; }
unverified proc last() uses [] { [] var lastRaw = 2; [lastRaw] return lastRaw; }
"""
        # Without raw declarations there is no late builtin reservation.
        source.write_text(prefix)
        invoke("graph", source=source)
        for row, key, new in ((4, "put", "left"), (7, "later", "right"), (1, "len", "x")):
            source.write_text(prefix + tail)
            invoke("context", "--links", source=source, error=f":{row}: reserved {key}")
            prefix = prefix.replace(key, new)
        source.write_text(prefix + tail)
        wire.write_text(json.dumps(invoke("graph", source=source)))
        for path in (source, wire):
            views = invoke("context", "--links", source=path)["functions"]
            sites = views[0]["sites"]
            require([s["id"] for s in sites if s["kind"] == "split"] == [len(sites)]
                    and sites[-1]["parent"] == 0 and sites[-1]["reads"] == [1],
                    f"{path}: split must be last, once, outside both arms")
            require([[b["name"] for b in v["bindings"]] for v in views] ==
                    [["x", "result", "left", "right"], ["result"], ["firstRaw"], ["lastRaw"]],
                    f"{path}: declarations crossed a body boundary")


def check_reference_capacity(invoke):
    buffers = [f"b{i}" for i in range(512)]
    locals_ = [f"x{i}" for i in range(64)]

    def balanced(terms):
        if len(terms) == 1:
            return terms[0]
        mid = len(terms) // 2
        return f"({balanced(terms[:mid])}+{balanced(terms[mid:])})"

    # The destination registers x0 as write-only. All 576 rows are in
    # use before its first read, then a repeated read must reuse that row.
    terms = locals_[1:] + [f"{b}[0]" for b in buffers] + ["x0", "x0"]
    program = ("".join(f"buffer {b}[1];\n" for b in buffers)
               + f"unverified proc full() uses [{','.join(buffers)}] {{\n"
               + "".join(f"[] var {x} = 0;\n" for x in locals_)
               + f"[{','.join(locals_ + buffers)}] x0 = {balanced(terms)};\n"
               + "[x0] return x0;\n}\n")
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / "full.cl"
        source.write_text(program, encoding="utf-8")
        view = invoke("context", "full", "--locals", source=source)
    store, result = view["sites"][-2:]
    expected = [*range(513, 577), *range(1, 513)]
    require(same_json(store["reads"], expected) and same_json(store["writes"], [513]),
            "full: repeated access lost or reordered at reference capacity")
    require(same_json(result["reads"], [513]) and same_json(result["writes"], []),
            "full: stale access after a full reference list")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("clc", type=Path)
    parser.add_argument("--compare-individual", action="store_true",
                        help="also compare separate --locals and --links queries for every function")
    cli = parser.parse_args()

    def invoke(command, *args, source=PROJECT, error=None):
        run = subprocess.run([cli.clc.resolve(), command, source, *args],
                             capture_output=True, timeout=30)
        if error is not None:
            require(run.returncode == 1 and not run.stdout and run.stderr.strip().endswith(error.encode()),
                    f"{source}: expected {error}, got {run.stderr!r}")
            return
        require(run.returncode == 0, run.stderr.decode(errors="replace"))
        return json.loads(run.stdout)

    def individual(name, flag):
        return invoke("context", name, flag)

    audit(invoke("graph"), invoke("context", "--locals"), invoke("context", "--links"),
          individual if cli.compare_individual else None, context=lambda name: invoke("context", name))
    check_binding_locations(invoke)
    check_filtered_access(invoke)
    check_body_boundaries(invoke)
    check_reference_capacity(invoke)


if __name__ == "__main__":
    main()

