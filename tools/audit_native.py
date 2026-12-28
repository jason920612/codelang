"""Check direct dependencies and explicit proof exemptions in handwritten C.

The generated seed is compared byte-for-byte to clc output separately.
This checker inspects C syntax, not object code or pointer aliasing.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
sys.dont_write_bytecode = True

from prove_strings import TEXT_HEADER

ROOT = Path(__file__).resolve().parents[1]
RECORD = ROOT / "bootstrap/native.json"
EXEMPTIONS = ROOT / "bootstrap/exemptions.json"
# C-only builds may reuse exactly this checked graph. A changed graph
# requires the AST checker, even when the C file fingerprints match.
AUDITED_GRAPH = "78863e613cd5af013244e7bfa07daf3c7c82e35c21364b06144388fc0da27a96"
RUNTIME = ["bootstrap/cl_runtime.h", "bootstrap/local_cache.h"]
REFERENCE = ["src/cl.h", *sorted(p.relative_to(ROOT).as_posix() for p in (ROOT / "src").glob("*.c"))]

# System headers are opaque. Give the parser just their type names. The C
# compiler independently type-checks the real headers when building.
PRELUDE = """
typedef long long int64_t;
typedef int int32_t;
typedef unsigned long long size_t;
typedef int FILE;
typedef int bool;
typedef int va_list;
typedef int wchar_t;
typedef unsigned long DWORD;
typedef void *HANDLE;
typedef void *COMPRESSOR_HANDLE;
typedef void *DECOMPRESSOR_HANDLE;
typedef struct { DWORD cbData; unsigned char *pbData; } DATA_BLOB;
"""


def source(name):
    return (ROOT / name).read_text(encoding="utf-8")


def fingerprint(name):
    return hashlib.sha256(source(name).encode()).hexdigest()


def check_sources(files, cc):
    text = RECORD.read_text(encoding="utf-8")
    recorded = json.loads(text)
    for name in files:
        if recorded.get(name, {}).get("sha256") != fingerprint(name):
            raise ValueError(f"{name}: native source differs from the reviewed dependency graph")
    if hashlib.sha256(text.encode()).hexdigest() != AUDITED_GRAPH:
        audit(cc, False)


def syntax(cc, name, defines=()):
    from pycparser import c_parser
    text = source(name)
    if name.startswith("src/") and name.endswith(".c"):
        text = source("src/cl.h") + "\n" + text
    if name == "bootstrap/local_cache.h":
        text = "typedef long long V;\n" + text
    if name == RUNTIME[0] and "CLC_LOCAL_CACHE" in defines:
        # Exercise the included implementation under the same macros as
        # its caller, including the Windows-only configuration on other hosts.
        text, included = re.subn(r'(?m)^[ \t]*#\s*include\s*"local_cache\.h"[ \t]*$',
                                 lambda _: source(RUNTIME[1]), text)
        if included != 1:
            raise ValueError("expected one local cache include in cl_runtime.h")
    text = re.sub(r'(?m)^\s*#include[^\n]*', '', text)
    result = subprocess.run([cc, "-E", "-P", "-std=c11", *("-D" + d for d in defines), "-x", "c", "-"],
                            input=text.encode(), stdout=subprocess.PIPE, check=True)
    return c_parser.CParser().parse(PRELUDE + result.stdout.decode().replace("\r", ""), filename=name)


def refs(node):
    """Names read in an expression, including calls, array subscripts and guards."""
    from pycparser import c_ast as c
    if node is None:
        return set()
    if isinstance(node, c.ID):
        return {node.name}
    if isinstance(node, c.StructRef):
        return refs(node.name)
    if isinstance(node, c.NamedInitializer):
        return refs(node.expr)
    if isinstance(node, c.Decl):
        return refs(node.init) | refs(node.type)
    return set().union(*(refs(child) for _, child in node.children()))


TEXT_ACCESS = {"cl_intern", "cl_ptr", "z_len", "z_byte", "z_part"}
# Public operations callable from raw procedures. Cross-checked against
# both the C headers and the compiler's complete name-to-arity dispatch.
BUILTINS = {"capture": 0, "finish": 0, "cacheCommit": 0, "cacheOpen": 1, "matchFile": 1,
            "cacheGet": 3, "cachePut": 4, "nargs": 0, "arg": 1, "len": 1, "number": 1,
            "read": 1, "quote": 1, "decode": 1, "put": 1, "num": 1, "warn": 1,
            "warnNum": 1, "byte": 2, "part": 3, "failAt": 3}
CACHE_STUBS = {"z_cacheOpen", "z_cacheGet", "z_cachePut", "z_cacheCommit"}


DISPATCH_FUNCTIONS = ("installNames", "builtin", "mathOp", "globalName", "rawOperation")
BUILTIN_KEYS = {"graphProcs": "name", "checkProcExpr": "name", "checkProcs": ["at", "fnName", "f"]}
DISPATCH_PROCEDURES = ("main", "procExpr", *BUILTIN_KEYS, "checkBlock")


def builtin_lookup(key):
    return call("builtin", key, call("len", key), "builtinNames")


def global_lookup(key):
    return call("globalName", at("bufIndex", key), at("fnIndex", key), builtin_lookup(key))


def check_dispatch_tables(graph):
    """Tie strict decisions to the actual runtime names and every raw call."""
    from prove_runtime import ARITH, require
    procedures, functions = graph["procedures"], graph["functions"]
    raw = {p["proc"]: p["body"] for p in procedures}
    specs = {f["fn"]: f for f in functions}
    require(len(raw) == len(procedures) and set(DISPATCH_PROCEDURES) <= raw.keys()
            and len(specs) == len(functions) and set(DISPATCH_FUNCTIONS) <= specs.keys()
            and set(DISPATCH_FUNCTIONS).isdisjoint(raw), "missing or repeated compiler dispatch")
    require(dict(graph["buffers"]).get("builtinNames") == len(BUILTINS) == 21,
            "incorrect builtin table extent")

    def contract(name, inputs, output, answer, body, pre=None, updates=None, uses=()):
        f = specs[name]
        require(f.get("unverified") is False and f["uses"] == list(uses) and f["inputs"] == inputs
                and f["output"] == output and f.get("requires") == pre and f.get("updates") == updates
                and f.get("ensures") == ["==", "result", answer] and operations(f["body"]) == body,
                name + ": wrong dispatch contract or implementation")

    # Each handle is installed in exactly one fresh cell before the first
    # lookup. The order within a length group is immaterial if both the
    # contract and the implementation use the installed index.
    handle = [1, 65535]
    width = ["width", [0, 2147483647]]
    args = list("abcdefg")
    updates = [["names", i, arg] for i, arg in enumerate(args)]
    pre = ["==", at("names"), 0]
    for i in range(1, 7):
        pre = ["&&", pre, ["==", at("names", i), 0]]
    contract("installNames", [["names", [0, 65535], [7]], *[[x, handle] for x in args]],
             [7, 7], 7, [["set", at(n, i), x] for n, i, x in updates] + [["return", 7]], pre, updates)
    names = []
    prefix = operations(raw["main"][:3])
    for statement in prefix:
        require(statement[0] == "do" and statement[1][:3] ==
                call("installNames", ["slice", "builtinNames", len(names), 7])
                and len(statement[1]) == 10, "incorrect builtin table initialization")
        for literal in statement[1][3:]:
            require(isinstance(literal, list) and len(literal) == 2 and literal[0] == "text"
                    and literal[1] in BUILTINS, "unknown builtin name")
            names.append(literal[1])
    require(len(names) == len(set(names)) == len(BUILTINS), "duplicate or missing builtin name")

    # Reconstruct arities from the runtime prototypes, including misses.
    def leaf(value):
        return value, [["return", value]]

    def decide(arms, default):
        answer, body = leaf(default)
        for condition, (value, branch) in reversed(arms):
            answer = ["?:", condition, value, answer]
            body.insert(0, ["if", condition, branch, []])
        return answer, body

    groups = []
    for size in sorted({len(n) for n in names}):
        cases = [(["==", "key", at("names", i)], leaf(BUILTINS[n]))
                 for i, n in enumerate(names) if len(n) == size]
        groups.append((["==", "width", size], decide(cases, -1)))
    contract("builtin", [["key", [0, 65535]], width, ["names", handle, [21]]], [-1, 4],
             *decide(groups, -1))

    # Local declarations use the very same arity lookup. In particular
    # a builtin taking no arguments is still a reserved name.
    buffers = dict(graph["buffers"])
    require(all(buffers.get(k) == 65536 for k in ("bufIndex", "fnIndex")),
            "incorrect global name table size")
    taken = ["||", ["!=", "bufferId", 0], ["!=", "functionId", 0]]
    answer = ["?:", ["||", taken, [">=", "builtinArity", 0]], 1, 0]
    contract("globalName", [["bufferId", [0, 512]], ["functionId", [0, 1408]], ["builtinArity", [-1, 4]]],
             [0, 1], answer, [["return", answer]])

    require(tuple(ARITH.values()) == tuple("+-*/%"), "incorrect arithmetic helpers")
    cases = [(["==", "kind", ["text", "neg"]], leaf(2))]
    cases.extend((["==", "kind", ["text", op]], leaf(i)) for i, op in enumerate(ARITH.values(), 1))
    contract("mathOp", [["kind", ["string"]]], [0, 5], *decide(cases, 0))

    # Every operation prefix is a complete C spelling. Match both the
    # contract on source opcodes and its mapping through mathOp.
    wrap = ["?:", ["==", "direct", 1], ["text", "w_"], ["text", "z_"]]
    prefixes = [("!", ["text", "(!"]), ("neg", ["text", "cl_sub(0,"]),
                ("at", ["+", ["+", ["text", "AT(b_"], "name"], ["text", ","]]),
                ("slice", ["text", "cl_index("]), ("call", ["+", ["+", wrap, "name"], ["text", "("]])]
    answer = cooked = ["text", ""]
    for i, (name, op) in reversed(list(enumerate(ARITH.items(), 1))):
        target = ["text", name + "("]
        answer = ["?:", ["==", "kind", ["text", op]], target, answer]
        cooked = ["?:", ["==", "code", i], target, cooked]
    answer, body = decide([(["==", "kind", ["text", k]], leaf(v)) for k, v in prefixes], answer)
    body[-1:] = [["var", "code", [0, 0, 5], call("mathOp", "kind")],
                 ["return", cooked]]
    other = ["&&", ["&&", ["!=", "kind", ["text", "call"]], ["!=", "kind", ["text", "at"]]],
             ["!=", "kind", ["text", "slice"]]]
    pre = ["&&", ["&&", ["&&", [">", ["#", "kind"], 0], ["<=", ["#", "kind"], 5]], ["<=", ["#", "name"], 63]],
           ["||", other, [">", ["#", "name"], 0]]]
    contract("rawOperation", [["kind", ["string"]], ["name", ["string"]], ["direct", [0, 1]]], ["string"],
             answer, body, pre, uses=["MathOp"])

    # Scan each operand once. Literal text is data, never a buffer
    # reference. Reject extra reads, aliases, calls or subsequent writes.
    def accesses(expr):
        if not isinstance(expr, list):
            if expr == "builtinNames":
                yield expr
        elif expr and expr[0] != "text":
            if expr[0] == "call" and expr[1] in DISPATCH_FUNCTIONS:
                yield expr
            for node in expr[1:]:
                yield from accesses(node)

    expected = {"main": [item for _, init in prefix for item in (init, "builtinNames")],
                "sameTermOperand": [call("mathOp", ["at", "formKind", "x"])],
                "applyValue": [call("mathOp", "k")], "evaluateGuard": [call("mathOp", "k")],
                "procExpr": [call("rawOperation", "k", at("val", "e"), flag) for flag in (0, at("slot", "e"))]}
    for owner, key in BUILTIN_KEYS.items():
        expected[owner] = [builtin_lookup(key), "builtinNames"]
    for owner, key in (("checkBlock", at("variable", "i")),
                       ("checkProcs", at("variable", "i")), ("checkProcs", "key")):
        expected.setdefault(owner, []).extend((global_lookup(key), builtin_lookup(key), "builtinNames"))
    for owner, body in raw.items():
        found = [ref for s in graph_statements(body) for expr in (s[2:3] if s[1] in ("if", "while") else s[2:])
                 for ref in accesses(expr)]
        require(found == expected.get(owner, []), owner + ": incorrect dispatch operands")


# A warm native build reuses this check only for the same concrete
# accessors and the same effects (including all readers and writers).
FRAME_PROCEDURES = ("evaluateGuard", "confirmEntry", "runPure", "applyValue", "stepFlow",
                    "nextRoot", "invoke", "checkPath")
CONTRACT_PROCEDURES = ("symbolicCall", "importBounds", "guardedFactor", "compareReads",
                       "collectChoices", "symbolic", "proveUnique", "checkBox", "checkPath", "proveBlock",
                       "compareValues", "reuseProof", "verify", "reducedFormula",
                       "identical", "isolate", "bindUpdate", "resolve", "refineOrder", "bindName", "bindFlow")
TRACE_RECORDS = ("bodyStop", "traceRoot", "traceDeclare", "traceKind", "traceMatch", "traceSlot",
                 "encodeToken", "tokenText", "tokenKind", "tokenPosition")
POLICY_RULES = ("strictViolation", "admission", "baselinePath")
TRACE_REFERENCES = (*POLICY_RULES, "traceInputMode", "traceRef", "mergeUse", "takeAccess", "accessPrefix", "reportLimit",
                    "reportSize", "reportMember", "reportLabel", "startTrace", *TRACE_RECORDS)
TRACE_PROCEDURES = ("localGraph", "traceEmit",
                    "traceBindings", "traceExpr", "traceBlock", "traceNodes", "bindUpdate",
                    "main", "context", "reportProcs", "effectRecord", "showEffects", "enforce", "emitModule", "traceDictionary")
TERM_PROCEDURES = ("interval", "copyVal", "sameTermOperand", "arithmeticTerm", "unpackDigit",
                   "rejoinParts", "symbolic", "divide")
PRODUCT_PROCEDURES = ("multiply", "add", "offsetEvidence")
EDGE_PROCEDURES = ("sortFn", "effectRecord", "edges", "has", "context", "visit", "resolve", "link",
                   "bindName", "checkProcs", "checkBlock", "bindFlow",
                   "checkProcExpr", "readProcs", "graphProcs",
                   "bindBuffers", "summarize",
                   "traceBlock", "verifyOne", "emitWaves", "showC", "bindBranches",
                   "stepFlow", "nextRoot", "showBlock", "emitFlow")
ENTRY_PROCEDURES = ("separateIndices", "entryWitness", "evaluateGuard", "verifyOne",
                    "confirmEntry", "checkPath")
EQUATION_PROCEDURES = ("projectEquations", "checkPath", "matchCell")


def graph_statements(body):
    for stmt in body:
        yield stmt
        if stmt[1] in ("if", "while"):
            for branch in stmt[3:]:
                yield from graph_statements(branch)


def operations(block):
    """Strip validated dependencies, retaining control flow and exact operands."""
    return [[s[1], s[2], *(operations(b) for b in s[3:])] if s[1] in ("if", "while") else s[1:]
            for s in block]


def at(table, index=0):
    return ["at", table, index]


def cell(table, index=0):
    return ["slice", table, index, 1]


def call(name, *args):
    return ["call", name, *args]


# Every cold proof debit must use the same one-cell meter as a restored
# cost. Keep the two propagation passes separate and in traversal order.
STEP_COSTS = {
    "inRange": ["remaining"], "symbolic": [1], "projectEquations": [["?:", "proof", 33, ["+", "n", 1]]],
    "knownOrder": [at("orderCount")], "compareValues": [1], "refineOrder": ["pos"],
    "propagateEntry": [["*", ["*", 2, "edgesLeft"], at("orderCount")], ["*", 2, at("orderCount")], 4],
    "storedCell": [1], "snapshotCell": [1], "evaluateGuard": [1], "readCell": [1, 1],
    "separateIndices": [["+", ["*", "n", ["+", ["+", "n", "n"], 1]], 121]],
    "entryWitness": [["*", at("facts"), ["+", ["*", 4, "n"], 1]], ["*", "pos", ["+", "n", 1]],
                     ["*", ["+", "spanRows", 1], ["+", ["+", ["*", 2, "terms"], 3], at("orderCount")]]],
}


def debit(cost, variable="charged", reason="proof-budget"):
    return [["var", variable, call("chargeSteps", "steps", cost)],
            ["if", ["!", variable], [["do", call("error", ["text", reason])]], []]]


def history_debit():
    return [["set", "window", call("walkStep", "steps", "window", "regionCount", "i")],
            ["if", ["<", "window", 0], [["do", call("error", ["text", "proof-budget"])]], []]]


def snapshot_debit():
    return [["var", "nextRead", call("probeRead", "steps", "j", "readCount")],
            ["if", ["!", "nextRead"], [["do", call("error", ["text", "proof-budget"])]], []]]


# Index every readWord call in graph order, including probes and zero reads.
# A quoted word (-1) or identifier (-2) must stay at its exact grammar site.
WORD_INPUTS = {
    "edges": [(1, -2)], "primary": [(3, -2)], "readDeclaration": [(0, -2)],
    "procBlock": [(0, -1), (3, -2)], "readProcs": [(2, -2)],
    "field": [(0, -1)], "graphExpr": [(0, -2), (2, -1), (3, -1), (4, -2)],
    "readParams": [(2, -2)], "readFn": [(1, -2)],
    "graphFn": [(1, -1), (7, -1), (10, -2), (12, -2)], "readRange": [(2, -2)],
    "readClause": [(1, -2)], "dimension": [(1, -1), (3, -2)],
    "graphProcs": [(2, -2)],
    "manifest": [(0, -1), (5, -1)],
}
INTEGER_INPUTS = {
    "primary": [1, 0], "graphProcs": [0], "graphExpr": [2], "bounds": [2, 2],
    "graphFn": [2], "readRange": [0, 2, 2], "loadProgram": [3],
}
# Each listed pair is a value and the requested spelling mode. Include
# every writer in incremental compiler auditing, even on a warm cache.
INTEGER_OUTPUTS = {
    "showRange": [(at(k, "i"), "json") for k in ("varLo", "varHi")],
    "showExpr": [("v", "mode")],
    "showContract": [(at(k, "s"), "json") for k in ("outLo", "outHi")],
    "showSource": [(at("cut", "f"), "json")],
    "diagnosticError": [(at("low", "j"), 1)],
    "boundary": [(at(k, "p"), 2) for k in ("lower", "upper")],
}
# Each root has a fixed reader and depth. Shared clauses normalize
# graph format versions to 1 so version 2 does not lose a nesting level.
GRAPH_ROOTS = {"graphFn": (1, "json"), "graphBlock": (2, "json"),
               "readIntent": (1, "json"), "readFn": (1, "json"), "procBlock": (3, "json"),
               "readClause": (2, "json")}
EXPRESSION_PROCEDURES = ("make", "readOperands", "parseExpr",
                         "integer", "procExpr", *WORD_INPUTS, *INTEGER_INPUTS, *INTEGER_OUTPUTS, *GRAPH_ROOTS)


def trace_operand(node="e", position="j", total=None):
    return call("traceOperand", ["slice", "child", ["*", node, 8], 8], node, position, total or at("count", node))


def guard_child(position):
    return call("guardChild", ["slice", "child", ["*", "e", 8], 3], "e", "kind", position, "test" if position else 0)


# Statement zero is reserved. Each signature, including the unused
# signature zero, has eight parameter descriptors after the local rows.
STATEMENT_ROWS = 16384
LAST_STATEMENT = STATEMENT_ROWS - 1
FORMAL_ROWS = STATEMENT_ROWS + 1409 * 8
DECLARATION_ROWS = FORMAL_ROWS + 513
LAST_BINDING = LAST_STATEMENT + 8 + 512 + 1
LAST_SITE = LAST_STATEMENT * 3 + 18


def parameter_row(position):
    return call("parameterRow", position)


def check_definition_storage(buffers):
    """Every row includes a sentinel unless it uses a zero-based frame offset."""
    from prove_runtime import require
    rows, globals_, frames = 1408 + 1, 512 + 1, 1024
    layout = {
        rows: ("fnName fnLine arity uses body lastGuard scratch literalCount wide intentName intentLine "
               "impl spec contract exempt inputs outLo outHi pre post multiResult nodeCount split splitSlot "
               "cut splitLine preLine postLine state visitParent schedule orderedUse paths solution cellsUsed "
               "viewCells updateSize writeCount outUnit peakCells reached pending stepId returnPoint "
               "callParent interfaceMatch byName"),
        globals_: "bufName bufLine size traceGlobal listedMode",
        rows * 8: "argLine parameter lower upper updateCount paramUnit",
        STATEMENT_ROWS: ("action stLine deps lhs rhs yes no after variable varLine guardPairs typed "
                         "varSlot memOffset invDeps invExpr rankDeps rankExpr scopeAt invLine rankLine "
                         "statementAfter havocTag loopKind traceVar"),
        LAST_BINDING + 1: "traceRows traceMode",
        DECLARATION_ROWS: "varLo varHi extent lengthName lengthSlot lastStore varUnit indexUnit",
        rows * 16: "updateParam updateIndex updateValue updateLine",
        rows * 32: "nodeName nodeLine nodeExpr nodeDeps nodeIdLine order wave declaredUnit nodeUnit",
        rows * 64: "local",
        frames * 64: "env edge edgeMode edgeIndex seen",
        frames * 1024: "flowMemory",
        1024: "entryMemory readOwner readHead readIndex readValue mergedNames",
        1: "scheduled stTop traceSite flowScope writeRoot",
        3: "readCount",
        4: "cliFlags",
        96: "termOp termA termB termValue termBase termOffset termTrial termChain",
        64: "traceSlots readHint declSlot",
        64 + 512 + 2: "traceRefs",
        1025 + 32: "traceCalls",
        (65535 + 31) // 32: "traceBits",
    }
    for size, names in layout.items():
        for name in names.split():
            require(buffers.get(name) == size, f"{name}: incorrect capacity")


def check_expression_storage(procedures, buffers):
    """Check the raw callers of the verified postorder allocation and edge operations."""
    from prove_runtime import require
    layout = dict.fromkeys(("op", "val", "loc", "height", "count"), 131072)
    layout.update(eTop=1, child=131072 * 8, pendingArgs=64 * 8)
    # Later phases write their own per-expression tables. The syntax
    # ownership checks below apply only to the parser's layout.
    require(all(buffers.get(k) == 131072 for k in ("slot", "target", "parentEdge"))
            and buffers.get("evalValue") == 262144,
            "incorrect bound expression table capacity")
    guards = dict(loanTerms=16, guardPairs=STATEMENT_ROWS, lastGuard=1409, writeSite=131072)
    require(all(buffers.get(k) == n for k, n in guards.items()), "incorrect guard table capacity")
    require(all(buffers.get(k) == n for k, n in layout.items()), "incorrect expression table capacity")
    owners = {p["proc"]: p for p in procedures}
    require(set(EXPRESSION_PROCEDURES) <= owners.keys(), "missing expression procedure")
    reserve = [["var", "i", call("storeRow", "stTop", LAST_STATEMENT)],
               ["if", ["!", "i"], [["do", call("error", ["text", "limit"])]], []]]
    require(operations(owners["procBlock"]["body"])[1:3] == reserve, "procBlock: incorrect statement reservation")
    loops = [st for st in operations(owners["graphBlock"]["body"]) if st[0] == "while"]
    require(len(loops) == 1 and loops[0][2][:3] == [
        ["var", "i", call("procBlock", "safe", "json")],
        ["if", "tail", [["set", at("after", "tail"), "i"]], [["set", "first", "i"]]],
        ["set", "tail", "i"]], "graphBlock: incorrect statement linkage")

    def check(name, args, body):
        proc = owners[name]
        require(proc["args"] == args.split() and operations(proc["body"]) == body,
                name + ": incorrect expression construction")

    def text(s):
        return ["text", s]

    def guard(condition, *actions):
        return ["if", condition, list(actions), []]

    def fail(position, code, detail):
        return ["do", call("issue", position, text(code), detail)]

    def take(s):
        return call("readWord", text(s))

    def need(s):
        return ["do", call("need", text(s))]

    def strength(name):
        return call("prec", call("byte", name, 0), call("byte", name, 1))

    top, position = at("eTop"), ["var", "at", call("row", "currentToken")]
    full = text("too many arguments")
    tall = text("expression height")
    check("make", "k v at", [
        ["var", "e", call("nextIndex", top, 131072)],
        guard(["!", "e"], fail("at", "limit", text("expressions"))),
        ["return", call("newExpression", "eTop", cell("op", "e"), cell("val", "e"),
                        cell("loc", "e"), cell("height", "e"),
                        call("markResult", "k", "v", text("id"), text("at"), text("span"), text("result")), "v", "at")]])

    # Nested parses use a deeper frame. Completed prefix/infix operands
    # claim the same slots without reading any more input. Only this loop
    # commits children, in order, after the parent has been allocated.
    depth, level = ["+", "depth", 1], ["+", "level", 1]
    subexpr = call("parseExpr", 1, depth, level)
    source = "nameOrFirst"
    graph = [">", "form", 0]

    def pending(index, width=1):
        return ["slice", "pendingArgs", call("pendingSlot", "level", index), width]

    direct = [["set", "n", call("saveDirect", pending(0, 3), source, "depth", "form", top)],
              ["set", source, 0]]
    close = ["?:", "form", ["?:", ["==", "form", -8], text(")"), text("]")], call("error", text("operator"))]
    arm = ["?:", graph, call("graphExpr", depth), subexpr]
    colon = ["&&", ["&&", ["==", "form", -9], ["==", "n", 1]], take(":")]
    invalid = call("issue", "at", ["?:", "tag", text("slice-length"), text("arity")], ["?:", "tag", source, "k"])
    collect = [
        ["var", "close", close],
        ["var", "more", ["?:", graph, take(","), ["!=", call("peek", "currentToken", text("$string")), "close"]]],
        ["while", "more", [
            guard([">=", "n", 8], fail("at", "arity", full)),
            ["set", "n", call("saveOperand", pending("n"), "n", arm, top)],
            ["if", colon, [["set", "k", text("span")], ["set", "form", -10], ["set", "more", 1]],
             [["set", "more", take(",")]]]]],
        ["do", call("need", "close")],
        ["var", "width", at("pendingArgs", call("pendingSlot", "level", 1))],
        ["var", "tag", call("readyTag", "k", "form", "n", ["==", at("op", "width"), text("num")],
                            at("val", "width"), text("neg"), text("slice"))],
        ["set", "k", ["?:", [">", "tag", 0], "tag", invalid]]]
    check("readOperands", "k nameOrFirst at depth level form", [
        ["var", "n", 0], ["if", ["<", source, 0], direct, collect],
        ["var", "e", call("make", "k", source, "at")], ["var", "j", 0],
        ["while", ["<", "j", "n"], [
            ["var", "a", call("takeOperand", pending("j"), "e")],
            ["var", "edgeId", call("childEdge", "e", "j")],
            ["var", "attached", call("attachOperand", cell("count", "e"), cell("height", "e"),
                                     cell("child", "edgeId"), "e", top, "a", at("height", "a"), "edgeId")],
            guard(["!", "attached"], fail("at", "limit", tall)), ["set", "j", ["+", "j", 1]]]],
        ["return", "e"]])

    def leaf(kind, payload):
        return ["return", call("make", text(kind), payload, "at")]

    def operator(kind, first, second=0, third=0):
        return call("readOperands", kind, ["-", first], "at", second, "level", third)

    token = at("currentToken")
    kind = call("tokenKind", token)
    inner = call("parseExpr", 8, depth, level)
    check("primary", "depth level", [
        position,
        guard(take("("), ["var", "sub", call("parseExpr", 1, depth, "level")], need(")"), ["return", "sub"]),
        ["var", "prefix", call("peek", "currentToken", text("$string"))],
        ["var", "family", call("operatorClass", call("byte", "prefix", 0), call("byte", "prefix", 1))],
        guard([">=", "family", 5], ["do", call("readWord", 0)],
              guard(["&&", ["==", "family", 6], ["==", kind, 2]], leaf("num", call("integer", 1))),
              ["return", operator(["?:", ["==", "family", 6], text("neg"), "prefix"], inner)]),
        ["var", "category", kind],
        guard(["==", "category", 2], leaf("num", call("integer", 0))),
        guard(["==", "category", 3], leaf("text", call("readWord", 0))),
        ["var", "name", call("readWord", -2)],
        guard(take("["), ["return", call("readOperands", text("at"), "name", "at", "depth", "level", -9)]),
        guard(take("("), ["return", call("readOperands", text("call"), "name", "at", "depth", "level", -8)]),
        leaf("id", "name")])
    step = call("operandFloor", strength("look"), "p", ["==", "look", text("?")])
    conditional = guard(["==", "right", 1], need(":"), ["var", "z", subexpr],
                        ["return", operator(text("?:"), "x", "y", "z")])
    consume = guard("right", position, ["var", "k", call("readWord", 0)],
                    ["var", "y", call("parseExpr", "right", depth, level)],
                    conditional, ["set", "x", operator("k", "x", "y")])
    check("parseExpr", "p depth level", [
        guard([">=", "level", 64], fail(call("row", "currentToken"), "limit", tall)),
        guard([">", "depth", 128], ["do", call("error", text("limit"))]),
        ["var", "x", call("primary", "depth", "level")], ["var", "right", 1],
        ["while", "right", [
            ["var", "look", call("peek", "currentToken", text("$string"))],
            ["set", "right", step], consume]],
        ["return", "x"]])
    named = [">=", "form", 8]
    check("graphExpr", "depth", [
        guard(["!", "depth"], ["return", call("parseExpr", 1, 0, 0)]),
        position, guard([">", "depth", 64], fail("at", "limit", tall)),
        guard(["&&", ["==", kind, 3], call("alpha", call("byte", call("tokenText", token), 0))],
              leaf("id", call("readWord", -2))),
        guard(["!", take("[")], leaf("num", call("integer", 2))),
        ["var", "k", call("readWord", -1)], ["var", "form", call("graphTag", "k")],
        guard(named, need(",")),
        guard(["==", "form", 11], ["var", "value", call("readWord", -1)], need("]"), leaf("text", "value")),
        ["return", call("readOperands", "k", ["?:", named, call("readWord", -2), 0],
                        "at", "depth", ["-", "depth", 1], "form")]])

    # Outside these bodies, only indexed reads are needed. Inspect whole
    # arrays and slices as well as assignment targets and nested calls.
    roots = {}
    internal = {"make", "primary", "parseExpr", "readOperands"}
    views = {"traceExpr": [trace_operand(total="operands")], "isolate": [trace_operand("basis", 0)],
             "havocBlock": [trace_operand("e", ["-", "p", ["*", "s", 8]]), trace_operand("e", "argIndex")],
             "guardedFactor": [trace_operand("subject", 0), trace_operand("multiplier", 0),
                               trace_operand("multiplier", 1), *(guard_child(i) for i in range(3))]}

    def inspect(expr):
        if not isinstance(expr, list) or expr[0] == "text":
            return
        if expr[0] == "call":
            require(expr[1] not in internal, owner + ": unexpected expression constructor")
            if expr[1] == "extendMatch":
                edges = [["slice", "child", ["*", cursor, 8], 3] for cursor in ("a", "b")]
                shape = [at(field, row) for field in ("count", "slot") for row in ("a", "b")]
                require(owner == "identical" and expr == call("extendMatch", "a", "b", *shape, *edges),
                        owner + ": incorrect operand match windows")
                return
            if expr[1] in ("traceOperand", "guardChild"):
                require(expr in views.get(owner, ()), owner + ": incorrect operand view")
                return
            if expr[1] == "graphExpr":
                require(owner in GRAPH_ROOTS and expr == call("graphExpr", GRAPH_ROOTS[owner][1]),
                        owner + ": incorrect graph root depth")
                roots[owner] = roots.get(owner, 0) + 1
            require(not any(isinstance(a, str) and a in layout for a in expr[2:]),
                    owner + ": unexpected expression table argument")
        if expr[0] == "slice":
            require(expr[1] not in layout, owner + ": unexpected expression table slice")
        for arg in expr[1:]:
            inspect(arg)

    for owner, proc in owners.items():
        if owner in internal or owner == "graphExpr":
            continue
        for stmt in graph_statements(proc["body"]):
            if stmt[1] == "set" and isinstance(stmt[2], list):
                require(stmt[2][1] not in layout, owner + ": unexpected expression table write")
            for expr in stmt[2:] if stmt[1] in ("var", "set") else stmt[2:3]:
                inspect(expr)
    require(roots == {name: spec[0] for name, spec in GRAPH_ROOTS.items()}, "incorrect external expression roots")
    check_graph_expression(procedures)


def call_close():
    # A graph edge never consults target. A C call borrows .data only
    # when its result is a string and the enclosing expression borrows.
    borrowed = ["&&", ["==", "mode", 2],
                ["==", at("outUnit", at("spec", at("target", "e"))), ["text", "$string"]]]
    return ["return", call("put", ["?:", ["==", "mode", 1], ["text", "]"],
                                  ["?:", borrowed, ["text", ").data"], ["text", ")"]]])]


def check_graph_expression(procedures):
    """Bind serialized proof and C keys to the complete ordered expression tree."""
    from prove_runtime import require
    owners = {p["proc"]: p for p in procedures}
    require("showExpr" in owners, "missing graph expression serializer")

    def put(s):
        return ["do", call("put", ["text", s])]

    def guard(condition, *body):
        return ["if", condition, list(body), []]

    def tag(name):
        return ["==", "k", ["text", name]]

    # Keep the cursor on the same spelling through the final range check.
    # Mode 3 is required because wire[0] is still zero when reading it.
    reader = owners.get("integer", {})
    current = at("currentToken")
    invalid = ["do", call("error", ["text", "range"])]
    select = call("integerToken", "mode", "json", "minus", call("tokenKind", current), call("byte", "raw", 0))
    digit = call("byte", "raw", "i")
    head = call("integerHead", "json", "neg", ["-", "end", "i"], digit)
    require(reader.get("args") == ["mode"] and operations(reader["body"]) == [
        ["var", "minus", ["&&", ["==", "mode", 2], call("readWord", ["text", "-"])]],
        ["var", "json", ["||", ["==", "mode", 3], ["!=", at("wire"), 0]]],
        ["var", "raw", call("tokenText", current)], ["var", "form", select],
        guard(["!", "form"], ["do", call("error", ["text", "expected-integer"])]),
        ["var", "neg", ["||", ["==", "form", 2], ["==", "form", 4]]],
        ["var", "i", ["==", "form", 4]], ["var", "end", call("len", "raw")],
        guard(["!", head], invalid), ["var", "x", 0],
        ["while", ["<", "i", "end"], [["set", "x", call("decimalStep", "x", digit, "neg")],
                                      guard([">", "x", 0], invalid), ["set", "i", ["+", "i", 1]]]],
        guard(["&&", "json", ["!=", call("quoteInteger", "x"), [">", "form", 2]]], invalid),
        ["do", call("readWord", 0)], ["return", call("decimalValue", "x", "neg")]],
        "integer: incorrect graph integer input")

    def calls(node, target):
        if isinstance(node, list):
            if node[:2] == ["call", target]:
                yield node
            for child in node:
                yield from calls(child, target)

    readers = {n: p for n, p in owners.items() if "readWord" in p["uses"]}
    require(WORD_INPUTS.keys() <= readers.keys(), "missing word input procedure")
    for name, proc in readers.items():
        reads = calls(proc["body"], "readWord")
        sites = [(i, request) for i, request in enumerate(reads)
                 if len(request) != 3 or isinstance(request[2], int) and request[2] < 0]
        require(not sites or name in WORD_INPUTS, "unexpected word input procedure")
        require(sites == [(i, call("readWord", mode)) for i, mode in WORD_INPUTS.get(name, ())],
                name + ": incorrect word input mode")

    require({n for n, p in owners.items() if "integer" in p["uses"]} == INTEGER_INPUTS.keys(),
            "unexpected integer input procedure")
    for name, modes in INTEGER_INPUTS.items():
        require(list(calls(owners[name]["body"], "integer")) == [call("integer", mode) for mode in modes],
                name + ": incorrect integer input mode")

    require({n for n, p in owners.items() if "showNumber" in p["uses"]} == INTEGER_OUTPUTS.keys(),
            "unexpected integer output procedure")
    for name, sites in INTEGER_OUTPUTS.items():
        require(list(calls(owners[name]["body"], "showNumber")) == [call("showNumber", *args, ["text", SIGNED_PAIRS]) for args in sites],
                name + ": incorrect integer output mode or value")

    raw = operations(owners["procExpr"]["body"])
    require(raw[4:5] == [guard(tag("num"), ["return", call("showExpr", "e", 2)])],
            "procExpr: incorrect numeric literal forwarding")

    # Each mode-1 path returns within this prefix. Unary minus and binary
    # subtraction share a tag but have distinct operand counts.
    graph, native = ["==", "mode", 1], "native"
    owns = ["==", "mode", 3]
    nested = ["?:", owns, 2, "mode"]
    named = [">=", call("graphTag", "k"), 8]
    child = at("child", ["+", ["*", "e", 8], "j"])
    expr = owners["showExpr"]
    head = ["if", graph, [
        put("["), ["do", call("quote", ["?:", tag("neg"), ["text", "-"], "k"])],
        guard(named, put(","), ["do", call("quote", "v")])],
        [["stream", call("put", call("callHead", "v", native))]]]
    comma = ["?:", graph, ["text", ","], ["?:", "j", ["text", ", "], ["text", ""]]]
    require(expr["args"] == ["e", "mode"] and operations(expr["body"][:8]) == [
        ["var", "k", at("op", "e")], ["var", "idx", at("slot", "e")], ["var", "v", at("val", "e")],
        ["var", "native", [">=", "mode", 2]],
        guard(owns,
              guard(["&&", ["&&", ["!=", "k", ["text", "call"]], ["!=", "k", ["text", "span"]]], ["!", ["&&", tag("+"), ["==", "idx", 3]]]],
                    put("cl_text_join("), ["do", call("showExpr", "e", 2)], ["return", call("put", ["text", ',"")'])])),
        guard(tag("num"), guard(native, put("(")),
              stream_number("v", "mode"),
              ["return", ["?:", native, call("put", ["text", ")"]), 0]]),
        guard(tag("id"), guard(native, put("v"), ["return", call("num", "idx")]),
              ["return", ["?:", "mode", call("quote", "v"), call("put", "v")]]),
        guard(["||", graph, tag("call")], head,
              ["var", "j", 0], ["while", ["<", "j", at("count", "e")], [
                  ["do", call("put", comma)], ["do", call("showExpr", child, nested)], ["set", "j", ["+", "j", 1]]]],
              call_close())],
        "showExpr: incorrect graph expression serialization")


def check_step_meter(procedures):
    from prove_runtime import require

    # The compiler enforces exact statement dependencies. The other five
    # readers have their individual accesses checked with the corresponding
    # entry, term, reuse and interpreter rules below.
    other = {"verifyOne": 1, "reuseProof": 2, "sameTermOperand": 2, "runPure": 1, "invoke": 1}
    clients = {p["proc"]: p for p in procedures if {"steps", "proofStart"} & set(p["uses"])}
    require(clients.keys() == STEP_COSTS.keys() | other.keys(), "unexpected step meter client")
    for name, proc in clients.items():
        sites = [s for s in graph_statements(proc["body"]) if "steps" in s[0] or "proofStart" in s[0]]
        if name in other:
            require(len(sites) == other[name], name + ": unexpected meter access")
            if name == "invoke":
                check_invocation(proc["body"])
            continue
        costs = STEP_COSTS[name]
        require(len(sites) == len(costs), name + ": missing or repeated step charge")
        if name == "snapshotCell":
            loop = operations(proc["body"])[3]
            require(loop[:2] == ["while", ["<", "j", at("readCount")]] and
                    loop[2][:2] == snapshot_debit() and loop[2][-1] == ["set", "j", "nextRead"],
                    name + ": unchecked snapshot charge")
            continue
        if name == "storedCell":
            # The verified cursor debits one step, then returns the two
            # decreased limits. Both table reads must follow its guard.
            loop = operations(proc["body"])[1]
            require(loop[:2] == ["while", call("liveHistory", "i")] and loop[2][:2] == history_debit(),
                    name + ": unchecked history charge")
            continue
        for stmt, cost in zip(sites, costs):
            require(stmt[1:] == ["var", stmt[2], call("chargeSteps", "steps", cost)],
                    name + ": incorrect step charge")

        def guard(block):
            for i, stmt in enumerate(block):
                if stmt[1] in ("if", "while"):
                    for branch in stmt[3:]:
                        guard(branch)
                elif "steps" in stmt[0]:
                    require(i + 1 < len(block) and operations(block[i:i+2]) == debit(stmt[3][-1], stmt[2]),
                            name + ": unchecked step charge")

        guard(proc["body"])


VALUE_PAIRS = {
    "unpackDigit": [("digitRow", "y")],
    "knownOrder": [("stepLeft", "base"), ("stepRight", "base"), ("b", "x"), ("b", "y"),
                   ("from", "x"), ("from", "y"), ("dest", "goal")],
    "compareValues": [("p", "u"), ("q", "v"), ("p", "v"), ("q", "u")],
    "sameTermOperand": [(at("form"+a, "x"), at("form"+b, "y")) for a, b in ("AA", "BB", "AB", "BA")],
    "arithmeticTerm": [(at("termA", "i"), "a"), (at("termB", "i"), "b"),
                       (at("termA", "i"), "b"), (at("termB", "i"), "a")],
    "add": [("a", "b")],
    "offsetEvidence": [("w", "b"), ("w", "a"), ("u", "b"), ("u", "a"), ("n", "wanted")],
    "multiply": [("d", "b"), ("d", "a"), ("a", "b")],
    "symbolic": [("x", "y"), (at("formA", "a"), "y"), (at("formA", "b"), "x")],
}


def value_comparison(a, b):
    return call("sameTermOperand", a, b, -1)


def initial_order(equality_only):
    return call("initialOrder", at("identity", "a"), at("identity", "b"),
                at("lo", "a"), at("hi", "a"), at("lo", "b"), at("hi", "b"), equality_only)


def check_propagation(procedures):
    """Tie each inverse bound to an actual order edge and both original operands."""
    from prove_runtime import require

    def pair(index):
        return at("lo", index), at("hi", index)

    def target(index):
        return cell("lo", index), cell("hi", index)

    def recover(dest, peer, mode):
        def endpoint(side):
            return call("inverseEnd", *pair("x"), *pair(peer), mode, side)
        return call("applyOrder", *target(dest), endpoint(0), endpoint(1), 0)

    def remember(condition):
        return ["if", condition, [["set", "changed", 1]], []]

    count, left, right = at("orderCount"), at("orderLeft", "i"), at("orderRight", "i")
    forward = ["set", "i", ["+", "i", 1]]
    bind = [["var", "b", right], ["var", "leftId", at("identity", "a")],
            ["var", "rightId", at("identity", "b")],
            ["do", call("narrow", *target("leftId"), *pair("a"))],
            ["do", call("narrow", *target("rightId"), *pair("b"))],
            ["set", left, "leftId"], ["set", right, "rightId"],
            ["set", "edgesLeft", ["+", "edgesLeft", 1]]]
    refine = [["do", call("refine", v, "at")] for v in (right, left)]
    op = at("formKind", "root")
    inverse = [*debit(4, "inverseCharged"),
               ["var", "left", at("identity", at("formA", "root"))],
               ["var", "right", at("identity", at("formB", "root"))],
               ["var", "firstMove", recover("left", "right", "diff")],
               ["var", "secondMove", recover("right", "left", ["-", "diff"])],
               ["var", "status", call("projectionState", *pair("x"), *pair("left"), *pair("right"),
                                      "firstMove", "secondMove")],
               ["if", ["<", "status", 0], [["return", 1]], []], remember("status")]

    def not_width(child):
        return ["!=", at("formKind", at("formRow", at(child, "root"))), ["text", "#"]]

    wrong = ["||", ["!", "root"], ["!=", op, ["text", "+"]]]
    choose = ["?:", ["==", *pair("right")], "left", ["?:", ["==", *pair("left")], "right", 0]]
    inverse.extend([
        ["set", "x", ["?:", ["||", ["!", "descend"], "diff"], 0, choose]], ["set", "descend", 0],
        ["set", "root", ["?:", "x", at("formRow", "x"), 0]],
        ["set", "diff", ["?:", ["||", ["||", wrong, not_width("formA")], not_width("formB")], 4, 0]]])
    a, b, sign = (at(key, "edgeId") for key in ("orderLeft", "orderRight", "orderDir"))
    sweep = [["var", "x", ["?:", "reverse", b, a]], ["var", "y", ["?:", "reverse", a, b]],
             ["var", "side", ["?:", "reverse", ["-", sign], sign]],
             ["var", "tightened", call("applyOrder", *target("x"), *pair("y"), "side")],
             remember("tightened"), ["var", "root", at("formRow", "x")],
             ["var", "diff", call("inverseMode", op)],
             ["if", ["==", "diff", 3], [
                 ["if", [">", *pair("x")], [["return", 1]], []],
                 ["var", "subject", at("identity", at("formA", "root"))],
                 ["var", "moved", call("applyOrder", *target("subject"), call("textEndpoint", at("lo", "x"), 0),
                                        call("textEndpoint", at("hi", "x"), 1), 0)], remember("moved"),
                 ["if", [">", *pair("subject")], [["return", 1]], []]], []],
             ["var", "descend", 1],
             ["while", ["<", "diff", 3], inverse],
             ["set", "reverse", ["+", "reverse", 1]]]
    edge = [["var", "edgeId", ["?:", "backwards", "i", ["-", ["+", count, 1], "i"]]],
            ["if", a, [["var", "reverse", 0], ["while", ["<", "reverse", 2], sweep]], []],
            ["set", "i", ["-", "i", 1]]]
    passes = [["set", "edgesLeft", ["-", "edgesLeft", 1]], *debit(["*", 2, count], "sweepCharged"),
              ["set", "changed", 0], ["set", "i", count], ["while", "i", edge],
              ["set", "backwards", ["!", "backwards"]]]
    expected = [["if", ["!", "n"], [["return", 0]], []], ["var", "i", 1], ["var", "edgesLeft", 0],
                ["while", ["<=", "i", count], [["var", "a", left], ["if", "a", bind, []], forward]],
                *debit(["*", ["*", 2, "edgesLeft"], count]),
                ["set", "i", 1], ["while", ["<=", "i", count], [["if", left, refine, []], forward]],
                ["var", "changed", 1], ["var", "backwards", 1],
                ["while", ["&&", "edgesLeft", "changed"], passes], ["return", 0]]
    require([operations(p["body"]) for p in procedures if p["proc"] == "propagateEntry"] == [expected],
            "propagateEntry: incorrect entry projection")


def contract_rule(functions, names, area, arithmetic="i32"):
    """Match an independently described contract, including mutable parameters."""
    from prove_runtime import require
    specs = {f["fn"]: f for f in functions if f["fn"] in names}
    require(specs.keys() == set(names), "missing " + area + " rule")

    def rule(name, inputs, output, value, pre=None, writes=None, uses=None, width=arithmetic, *, full_post=False):
        spec = specs[name]
        post = value if full_post else ["==", "result", value]
        require(spec.get("unverified") is False and spec.get("uses") == (uses or [])
                and spec.get("arithmetic", "i32") == width and spec["inputs"] == inputs
                and spec["output"] == output and spec.get("requires") == pre
                and spec.get("updates") == writes and spec.get("ensures") == post,
                name + ": incorrect " + area + " contract")
    return rule


SIGNED_PAIRS = "".join(f"{abs(n):02d}" for n in range(-99, 100))
INTEGER_FUNCTIONS = ("quoteInteger", "showNumber", "integerToken", "integerHead", "decimalStep", "decimalValue")


def check_integer_rules(functions):
    """Keep parser and emitter in agreement over the entire signed range."""
    from prove_runtime import require
    rule = contract_rule(functions, INTEGER_FUNCTIONS, "integer spelling", "i64")
    full = [str(-(1 << 63)), str((1 << 63) - 1)]
    limit = (1 << 53) - 1
    safe = ["&&", ["<=", -limit, "x"], ["<=", "x", limit]]
    rule("quoteInteger", [["x", full]], [0, 1], ["?:", safe, 0, 1])
    quoted = ["&&", ["==", "mode", 1], ["||", ["<", "x", -limit], [">", "x", limit]]]
    quote = ["?:", quoted, ["text", chr(34)], ["text", ""]]
    sign = ["?:", ["<", "x", 0], ["text", "-"], ["text", ""]]

    def number(n):
        return str(n) if n > limit else n

    def quotient(power):
        return ["/", "x", number(10**power)]

    def present(power):
        # The enclosing guard establishes these two nonzero quotients.
        if power in (1, 3):
            return 1
        # -B < q < B implies 0 < q+B < 2B. The residue lies in
        # [0,B) and vanishes iff q is zero. Both sums fit even for MIN.
        bound = 10**(19-power)
        require((1 << 63) // 10**power < bound and 2*bound < (1 << 63),
                "decimal digit presence calculation exceeds its signed bounds")
        residue = ["%", ["+", quotient(power), number(bound)], number(bound)]
        return ["/", ["+", residue, number(bound-1)], number(bound)]

    # The signed remainder selects a two-byte record. Its suffix has
    # zero, one or two bytes according to the two significant places.
    prefix = None
    for power in range(17, 0, -2):
        q = quotient(power)
        end = ["+", ["*", 2, ["%", q, 100]], 2*100]
        width = ["+", present(power), present(power+1)]
        pair = ["span", "d", ["-", end, width], end]
        prefix = pair if prefix is None else ["+", prefix, pair]
        if power in (1, 3):
            prefix = ["?:", ["==", q, 0], ["text", ""], prefix]
    last = ["+", ["*", 2, ["%", "x", 10]], 2*100-1]
    units = ["span", "d", last, ["+", last, 1]]
    text = ["+", ["+", ["+", quote, sign], prefix], units]
    native = ["==", "mode", 2]
    minimum = ["&&", native, ["==", "x", full[0]]]
    rendered = ["+", text, ["?:", native, ["text", "LL"], quote]]
    zero = ["?:", native, ["text", "0LL"], ["text", "0"]]
    rule("showNumber", [["x", full], ["mode", [0, 2]], ["d", ["string"]]], ["string"],
         ["?:", ["==", "x", 0], zero, ["?:", minimum, ["text", "(-9223372036854775807LL - 1LL)"], rendered]],
         pre=["==", "d", ["text", SIGNED_PAIRS]])
    bit, octet = [0, 1], [0, 255]
    minus = ["||", ["==", "mode", 1], ["&&", ["==", "mode", 2], ["==", "minus", 1]]]
    string = ["&&", ["&&", ["&&", ["==", "kind", 3], ["==", "json", 1]], ["==", "mode", 2]],
              ["==", "minus", 0]]
    token = ["?:", ["==", "kind", 2], ["?:", minus, 2, 1],
             ["?:", string, ["?:", ["==", "first", ord("-")], 4, 3], 0]]
    rule("integerToken", [["mode", [0, 3]], ["json", bit], ["minus", bit], ["kind", [0, 7]], ["first", octet]],
         [0, 4], token, width="i32")
    zero = ["&&", ["==", "neg", 0], ["==", "digits", 1]]
    head = ["||", ["||", ["==", "json", 0], ["!=", "first", ord("0")]], zero]
    rule("integerHead", [["json", bit], ["neg", bit], ["digits", [0, (1 << 31) - 1]], ["first", octet]],
         bit, ["?:", ["&&", [">", "digits", 0], head], 1, 0], width="i32")

    # The final digit at the limit is either 7 or 8, depending on sign.
    edge, extra = divmod(1 << 63, 10)
    threshold, final = str(-edge), ord("0") + extra
    invalid = ["||", ["<", "c", ord("0")], [">", "c", ord("9")]]
    beyond = ["&&", ["==", "x", threshold], [">=", "c", final]]
    exact_min = ["&&", ["==", "c", final], ["==", "neg", 1]]
    step = ["?:", ["||", invalid, ["<", "x", threshold]], 1,
            ["?:", beyond, ["?:", exact_min, full[0], 1], ["-", ["*", "x", 10], ["-", "c", ord("0")]]]]
    magnitude = ["x", [full[0], 0]]
    rule("decimalStep", [magnitude, ["c", octet], ["neg", bit]], [full[0], 1], step)
    negative = ["==", "neg", 1]
    rule("decimalValue", [magnitude, ["neg", bit]], full, ["?:", negative, "x", ["-", "x"]],
         pre=["||", negative, [">", "x", full[0]]])


DEFINITION_FUNCTIONS = ("childEdge", "sameNode", "extendMatch", "matchOperands", "directPost", "returnExpression",
                        "advanceTemp", "tempUse", "saveOperands", "initBody", "finishNode", "dataSlot", "publishPure")


def check_definition_rules(functions):
    """Definition shortcuts, argument saves and execution of scheduled nodes."""
    from functools import reduce

    def both(*tests):
        return reduce(lambda a, b: ["&&", a, b], tests)

    rule = contract_rule(functions, DEFINITION_FUNCTIONS, "definition")
    bit, row, optional = [0, 1], [1, 262143], [0, 262143]
    full = [str(-(1 << 63)), str((1 << 63) - 1)]
    # A pure call starts at cursor zero. The order table stores absolute
    # row IDs, while the destination in the current frame is relative.
    statements, block = [0, 16383], ["==", "block", 0]
    rule("initBody", [["cursorCell", statements, [1]], ["block", statements], ["head", statements],
                      ["statementRoot", optional], ["dataRoot", optional]], row,
         ["?:", block, "dataRoot", "statementRoot"],
         ["?:", block, both(["==", "head", 0], [">", "dataRoot", 0]),
          both([">=", "head", "block"], [">", "statementRoot", 0])], ["cursorCell", 0, "head"])
    fn, node, count, position = [1, 1408], [32, 45087], [1, 32], [0, 45087]
    start, end = ["*", "owner", 32], ["+", "placed", 1]
    rule("finishNode", [["status", [-1, 32], [1]], ["scheduleCell", position, [1]], ["owner", fn],
                        ["rowId", node], ["placed", [0, 31]], ["total", count], ["level", count]], count,
         both(["==", "result", end], ["<=", "level", "result"], ["<=", "result", "total"]),
         both(["==", at("status"), -1], ["==", at("scheduleCell"), 0], ["<", "placed", "total"],
              [">=", "rowId", start], ["<", "rowId", ["+", start, "total"]], ["<=", "level", end]),
         [["status", 0, "level"], ["scheduleCell", 0, "rowId"]], full_post=True)
    base, local = ["*", "functionId", 32], ["+", "baseFrame", "params"]
    rule("dataSlot", [["baseFrame", [0, 65472]], ["params", [0, 8]], ["functionId", fn], ["rowId", node],
                      ["nodes", count]], [0, 65511],
         both(["==", "result", ["-", ["+", local, "rowId"], base]], [">=", "result", local],
              ["<", "result", ["+", local, "nodes"]]),
         both(["==", ["%", "baseFrame", 64], 0], [">=", "rowId", base], ["<", "rowId", ["+", base, "nodes"]]),
         uses=["FrameSlot"], full_post=True)
    cursor = at("cursorCell")
    following = ["+", cursor, 1]
    done, selected = ["==", following, "nodes"], at("orderedRows", following)

    def owned(value):
        return ["||", done, both([">=", value, base], ["<", value, ["+", base, "nodes"]])]

    rule("publishPure", [["cursorCell", [0, 32], [1]], ["resultCell", full, [1]], ["value", full],
                         ["nodes", count], ["orderedRows", full, [32]], ["functionId", fn]], position,
         both(["==", "result", ["?:", done, 0, selected]], owned("result")),
         both(["<", cursor, "nodes"], owned(selected)),
         [["resultCell", 0, "value"], ["cursorCell", 0, following]], width="i64", full_post=True)

    fields = [("kind", ["string"]), ("value", full), ("target", [-1, 65535])]
    synthetic = both(["==", "kindA", ["text", "id"]], ["==", "eachName", 1],
                     ["==", "targetA", 0], [">", "targetB", 0], ["<", "targetB", 16384])
    same = both(["!=", "kindA", ["text", "call"]], ["==", "kindA", "kindB"],
                ["==", "valueA", "valueB"], ["||", ["==", "targetA", "targetB"], synthetic])
    inputs = [[name + suffix, bounds] for name, bounds in fields for suffix in "AB"]
    rule("sameNode", [*inputs, ["eachName", bit]],
         bit, ["?:", same, 1, 0], width="i64")
    rule("childEdge", [["parentNode", row], ["position", [0, 7]]], [8, 2097151],
         ["+", ["*", "parentNode", 8], "position"])

    # The pending row count is inclusive on entry. Consuming one row
    # leaves room for that count on both sides after the cursors move.
    def bounded(value):
        return both(["==", "result", value], ["<", "result", "a"], ["<", "result", "b"])

    def any_of(*terms):
        return reduce(lambda a, b: ["||", a, b], terms)

    pair, width, pending = [["a", row], ["b", row]], ["width", [0, 8]], [-1, 262142]
    span, slot = [-1, 262143], [0, 63]
    rejected = any_of(["==", "equal", 0], [">", "remaining", "a"], [">", "remaining", "b"],
                      ["<", "span", 0], [">=", "span", "a"], [">=", "span", "b"])
    reach = ["?:", [">=", "span", "remaining"], "span", ["-", "remaining", 1]]
    rule("matchOperands", [*pair, ["remaining", row], ["equal", bit], ["span", span]], pending,
         bounded(["?:", rejected, -1, reach]), full_post=True)
    left = [at("left", i) for i in range(3)]
    distances = [["-", "a", x] for x in left]
    errors = [both([">", "width", i], any_of([">=", x, "a"],
                   ["!=", distances[i], ["-", "b", at("right", i)]])) for i, x in enumerate(left)]
    invalid = any_of([">", "width", 3], ["!=", "width", "other"], ["!=", "slotA", "slotB"], *errors)
    last = both([">", "width", 2], ["<", left[2], left[1]], ["<", left[2], left[0]])
    middle = both([">", "width", 1], ["<", left[1], left[0]])
    furthest = ["?:", last, distances[2], ["?:", middle, distances[1], distances[0]]]
    rule("extendMatch", [*pair, width, ["other", [0, 8]], ["slotA", slot], ["slotB", slot],
                         ["left", optional, [3]], ["right", optional, [3]]], span,
         ["?:", invalid, -1, ["?:", ["==", "width", 0], 0, furthest]])
    matched = ["||", both(["==", "leftOp", ["text", "id"]], ["==", "leftSlot", "ret"], ["==", "right", "solved"]),
               both(["==", "rightOp", ["text", "id"]], ["==", "rightSlot", "ret"], ["==", "left", "solved"])]
    solution = ["solved", [-1, 262143]]
    rule("directPost", [["left", row], ["right", row], ["leftOp", ["string"]], ["rightOp", ["string"]],
                        ["leftSlot", slot], ["rightSlot", slot], ["ret", slot], solution], bit, ["?:", matched, 1, 0])
    statement = [0, LAST_STATEMENT]
    eligible = both(["==", "kind", ["text", "=="]], [">", "solved", 0], ["==", "writes", 0])
    direct = both(["==", "isReturn", 1], ["==", "next", 0])
    selected = ["?:", ["==", "head", 0], "nodeValue", ["?:", direct, "value", 0]]
    rule("returnExpression", [["head", statement], ["isReturn", bit], ["next", statement],
                              ["value", optional], ["nodeValue", optional], ["writes", [0, 16]],
                              ["kind", ["string"]], solution], optional, ["?:", eligible, selected, 0])

    binary = both(["==", "width", 2], *[["!=", "kind", ["text", op]] for op in ("&&", "||", "slice")])
    eager = ["||", ["==", "kind", ["text", "call"]], binary]
    rule("saveOperands", [["kind", ["string"]], ["width", [0, 8]]], bit, ["?:", eager, 1, 0])

    # The target of a call is a function index. Only a whole-buffer
    # identifier can leave the temporary cursor unchanged.
    whole = both(["==", "identifier", 1], ["!=", "binding", 0])
    valid = ["||", ["==", "identifier", 0], ["<=", "binding", 512]]
    rule("advanceTemp", [["priorSlot", [0, 64]], ["identifier", bit], ["binding", [0, 1408]]],
         [0, 64], ["?:", whole, "priorSlot", ["+", "priorSlot", 1]],
         pre=both(valid, ["||", ["<", "priorSlot", 64], whole]))
    rule("tempUse", [["peakWords", [0, 71]], ["retained", [0, 8]]], [-1, 64],
         ["?:", [">", "peakWords", 64], -1, ["?:", [">", "retained", "peakWords"], "retained", "peakWords"]],
         pre=["<=", "retained", ["+", "peakWords", 1]])


PEAK_FUNCTIONS = ("max", "reserveCells", "startVisit", "advanceVisit", "includePeak", "finishVisit")


def check_peak_rules(functions):
    """A completed node adds one local frame to the largest child."""
    from functools import reduce
    rule = contract_rule(functions, PEAK_FUNCTIONS, "schedule")
    full = [str(-(1 << 63)), str((1 << 63) - 1)]
    rule("max", [["a", full], ["b", full]], full, ["?:", [">=", "a", "b"], "a", "b"], width="i64")
    slots, row = [0, 1408], [1, 1408]
    local, peak = [0, 1024, "Cells"], [0, 1024 * 1024, "Cells"]
    used = ["+", "prior", "needCells"]
    invalid = ["||", ["==", "needCells", 0], [">", "needCells", ["-", 1024, "prior"]]]
    rule("reserveCells", [["prior", local], ["needCells", [0, full[1], "Cells"]]], [-1, 1024, "Cells"],
         ["?:", invalid, -1, used], width="i64")
    rule("includePeak", [["caller", slots], ["prior", peak], ["calleePeak", peak]], peak,
         ["?:", ["&&", ["!=", "caller", 0], [">", "calleePeak", "prior"]], "calleePeak", "prior"])

    scan, caller = at("scanCell"), at("callerCell")
    visit = [["scanCell", [-1, 65535], [1]], ["callerCell", slots, [1]]]
    rule("startVisit", visit + [["caller", slots], ["callee", row], ["firstEdge", [1, 65535]]], row, "callee",
         ["&&", ["&&", ["!=", "caller", "callee"], ["==", scan, 0]], ["==", caller, 0]],
         [["scanCell", 0, "firstEdge"], ["callerCell", 0, "caller"]])
    bound = ["&&", ["!=", "binding", 0], ["==", "mappedIntent", "binding"]]
    linked = ["&&", bound, ["==", "mappedName", "declared"]]
    rule("advanceVisit", [["scanCell", [1, 65535], [1]], ["declared", [1, 65535]], ["binding", slots],
                          ["mappedIntent", slots], ["mappedName", [0, 65535]], ["callee", slots]],
         slots, ["?:", linked, "callee", 0], ["<", scan, 65535], ["scanCell", 0, ["+", scan, 1]])
    total, parent = at("totalCell"), at("parentPeak")
    done = ["+", at("ownPeak"), "localSize"]
    keep = ["||", ["==", caller, 0], [">=", parent, done]]
    checks = [[">", scan, 0], ["!=", caller, "current"], ["==", at("orderCell"), 0],
              ["<", total, 1408], ["<=", at("ownPeak"), 1023 * 1024]]
    rule("finishVisit", visit + [["orderCell", slots, [1]], ["totalCell", slots, [1]], ["current", row],
                                 ["ownPeak", peak, [1]], ["parentPeak", peak, [1]], ["localSize", local]],
         slots, caller, reduce(lambda a, b: ["&&", a, b], checks),
         [["scanCell", 0, -1], ["callerCell", 0, 0], ["orderCell", 0, "current"],
          ["totalCell", 0, ["+", total, 1]], ["ownPeak", 0, done], ["parentPeak", 0, ["?:", keep, parent, done]]],
         uses=["IncludePeak"])


WINDOW_FUNCTIONS = ("nextLoanPair", "loanOffsets", "sliceLimit", "localLimit", "exactCapacity", "windowSource", "windowPrefix", "windowNeed", "windowRoom",
                    "symbolicView", "viewOwner", "viewOffset", "fullWindow", "sliceGap")
WINDOW_PROCEDURES = ("proveWindow", "readCell", "symbolic", "symbolicCall", "checkStore", "proveLoans")


def check_window_rules(functions):
    from functools import reduce

    rule = contract_rule(functions, WINDOW_FUNCTIONS, "window")
    full = [str(-(1 << 63)), str((1 << 63) - 1)]
    ends = [["lowEnd", full], ["highEnd", full]]
    width = ["width", [1, 1024]]
    bit = [0, 1]
    # Reserve only zero and live expression rows. The base follows
    # from the symbolic arena size minus the comparison prefix.
    radix = 32768 - 32
    binding = [["binding", [radix, DECLARATION_ROWS * radix - 1]]]
    rows = [0, 32767]
    def valid_row(row):
        return ["||", ["==", row, 0], [">=", row, 33]]

    def offset(encoded):
        code = ["%", encoded, radix]
        return ["?:", ["==", code, 0], 0, ["+", code, 32]]

    code = ["?:", ["==", "start", 0], 0, ["-", "start", 32]]
    exact = ["==", "result", ["+", ["*", "owner", radix], code]]
    owner = ["==", ["/", "result", radix], "owner"]
    rule("symbolicView", [["owner", [1, DECLARATION_ROWS - 1]], ["start", rows]], binding[0][1],
         ["&&", ["&&", exact, owner], ["==", offset("result"), "start"]], valid_row("start"), full_post=True)
    rule("viewOwner", binding, [1, DECLARATION_ROWS - 1], ["/", "binding", radix])
    rule("viewOffset", binding, rows, ["&&", ["==", "result", offset("binding")], valid_row("result")],
         full_post=True)
    # Rollover must visit the first pair of the next row. In either
    # case the number of earlier pairs increases by exactly one.
    def combine(op, *items):
        return reduce(lambda a, b: [op, a, b], items)

    i, j = ["%", "result", 8], ["/", "result", 8]
    more, later = ["+", "i", 1], ["+", "j", 1]
    end = ["==", more, "j"]
    first = ["*", "j", 8]
    successor = ["?:", end, ["*", later, 8], ["+", first, more]]
    rule("nextLoanPair", [["i", [0, 6]], ["j", [1, 7]]], [16, 64],
         combine("&&", ["==", "result", successor], [">", "result", ["+", first, "i"]],
                 ["==", i, ["?:", end, 0, more]], ["==", j, ["?:", end, later, "j"]], ["<", i, j],
                 ["==", ["+", i, ["*", ["-", j, "j"], "j"]], more]), ["<", "i", "j"], full_post=True)
    absent = combine("||", ["==", "leftWidth", 0], ["==", "rightWidth", 0],
                     ["==", ["+", "leftWrites", "rightWrites"], 0])
    invalid = ["||", ["<", "left", radix], ["<", "right", radix]]
    separate = ["!=", ["/", "left", radix], ["/", "right", radix]]
    a, b = ["%", "left", radix], ["%", "right", radix]
    whole = ["||", ["==", a, 0], ["==", b, 0]]
    x, y = ["+", a, 32], ["+", b, 32]
    both = ["+", ["*", x, 32768], y]
    match = ["?:", absent, 0, ["?:", invalid, -1, ["?:", separate, 0, ["?:", whole, -1, both]]]]
    high, low = ["/", "result", 32768], ["%", "result", 32768]
    decoded = combine("&&", ["==", high, x], ["==", low, y], [">=", high, 33], [">=", low, 33])
    rule("loanOffsets", [["leftWidth", [0, 1024]], ["rightWidth", [0, 1024]],
                         ["leftWrites", [0, 16]], ["rightWrites", [0, 16]],
                         ["left", [0, DECLARATION_ROWS*radix-1]], ["right", [0, DECLARATION_ROWS*radix-1]]],
         [-1, 32768**2-1], ["&&", ["==", "result", match], ["||", ["<=", "result", 0], decoded]],
         full_post=True)
    rule("fullWindow", ends + [width], bit,
         ["?:", ["&&", ["==", "lowEnd", "width"], ["==", "highEnd", "width"]], 1, 0], width="i64")
    capacity = [-1048576, 1024]
    size = ["?:", ["<", "width", 0], ["-", "width"], "width"]
    rule("exactCapacity", ends + [["width", capacity]], bit,
         ["?:", ["&&", ["==", "lowEnd", size], ["==", "highEnd", "lowEnd"]], 1, 0], width="i64")
    apart = ["||", [">=", "lowGap", "widthA"], ["<=", "highGap", ["-", "widthB"]]]
    overlap = ["&&", [">", "lowGap", ["-", "widthB"]], ["<", "highGap", "widthA"]]
    rule("sliceGap", [[k, [-1048575, 1048575]] for k in ("lowGap", "highGap")] +
         [[k, [1, 1024]] for k in ("widthA", "widthB")], [-1, 1],
         ["?:", apart, 1, ["?:", overlap, 0, -1]], ["<=", "lowGap", "highGap"])
    valid = ["<=", "lowEnd", "highEnd"]
    rule("sliceLimit", [["available", [0, 2097152]], width], [-1, 2097151],
         ["?:", ["<", "available", "width"], -1, ["-", "available", "width"]])
    def limit(n):
        return ["?:", ["<", n, "width"], -1, ["-", n, "width"]]

    rule("localLimit", [["available", capacity], width], [-1, 1048575],
         ["?:", ["<", "available", 0], limit(["-", "available"]), limit("available")], uses=["SliceLimit"])
    magnitude = ["?:", ["<", "capacityLimit", 0], ["-", "capacityLimit"], "capacityLimit"]
    source = reduce(lambda a, b: ["&&", a, b], [
        [">=", "first", 0], ["<", "first", ["+", "limit", 1]], ["<=", "first", "last"],
        [">=", "least", 0], ["<", "most", ["+", magnitude, 1]], ["<=", "least", "most"]])
    rule("windowSource", [[k, full] for k in ("first", "last", "least", "most")] +
         [["capacityLimit", [-1048576, 1048576]], ["limit", [-1, 1048575]]], bit, ["?:", source, 1, 0], width="i64")
    rule("windowPrefix", ends, [-1, 1024],
         ["?:", ["&&", ["&&", ["<=", 0, "lowEnd"], valid], ["<=", "highEnd", 1024]], "highEnd", -1], width="i64")
    rule("windowNeed", [width, ["prefix", [0, 1024]]], [1, 2048], ["+", "width", "prefix"])
    rule("windowRoom", ends + [["needed", [1, 2048]]], bit,
         ["?:", ["&&", valid, [">=", "lowEnd", "needed"]], 1, 0], width="i64")


def check_windows(procedures):
    """A proof must cover the actual start in its own frame, before shifting it."""
    from prove_runtime import require

    bodies = {p["proc"]: operations(p["body"]) for p in procedures if p["proc"] in WINDOW_PROCEDURES}
    params = {p["proc"]: p["args"] for p in procedures if p["proc"] in WINDOW_PROCEDURES}
    require(bodies.keys() == set(WINDOW_PROCEDURES) and
            params["proveWindow"] == ["e", "frame"] and
            params["readCell"] == ["e", "frame", "first", "last"] and
            params["proveLoans"] == ["e", "s", "base"],
            "incorrect window parameters")
    for resource, owners in (
        ("proveWindow", {"readCell", "symbolicCall", "checkStore"}), ("readCell", {"symbolic"}),
        ("symbolicView", {"symbolicCall"}), ("fullWindow", set()),
        ("exactCapacity", {"proveWindow"}), ("localLimit", {"proveWindow"}),
        ("proveLoans", {"symbolicCall"}), ("sliceGap", {"proveLoans"}),
        ("loanOffsets", {"proveLoans"}), ("nextLoanPair", {"proveLoans"}),
        ("viewOffset", {"readCell", "applyUpdate"}), ("viewOwner", {"readCell"})):
        require({p["proc"] for p in procedures if resource in p["uses"]} == owners,
                resource + ": incorrect window callers")

    def guard(condition, *actions):
        return ["if", condition, list(actions), []]

    def ends(row):
        return at("lo", row), at("hi", row)

    line, base = at("loc", "e"), ["*", "e", 8]
    capacity = at("extent", "d")
    done = ["return", "start"]
    fail = ["do", call("issue", line, "code", at("val", "e"))]
    last = call("add", "start", constant_row(["-", "width", 1]), 1, line)
    proof = guard("physical", ["var", "last", ["?:", ["==", "width", 1], "start", last]],
                  guard(call("compareValues", "last", "n", 1, line, 0, 0), done))
    source = call("windowSource", *ends("start"), *ends("n"), capacity, "limit")
    fallback = ["&&", ["&&", at("orderCount"), ["||", at("opaque", "start"), at("opaque", "n")]], source]
    left, right = at("formA", "root"), at("formB", "root")
    first = ["==", "j", 1]
    candidate = [
        ["var", "base", ["?:", ["!", "j"], "start", ["?:", first, left, right]]],
        ["var", "extra", ["?:", first, right, left]],
        ["var", "prefix", ["?:", "j", call("windowPrefix", *ends("extra")), 0]],
        guard(["&&", [">=", "prefix", 0], [">=", at("lo", "base"), 0]],
              ["var", "needed", call("windowNeed", "width", "prefix")],
              ["var", "room", call("add", "n", "base", -1, line)],
              guard(["<", at("lo", "room"), "needed"],
                    ["set", "room", call("arithmeticTerm", "room", ["text", "-"], "n", "base")]),
              guard(call("windowRoom", *ends("room"), "needed"),
                    ["do", call("narrow", cell("lo", "start"), cell("hi", "start"), 0, "limit")], done)),
        ["set", "j", ["+", "j", 1]]]
    length = at("env", ["+", "frame", at("lengthSlot", "d")])
    exact = guard(at("lengthName", "d"),
        ["var", "actual", call("refine", call("copyVal", length, 0), line)],
        guard(["!", call("exactCapacity", *ends("actual"), capacity)],
              ["do", call("issue", line, ["text", "array-length"], at("val", "e"))]))
    require(bodies["proveWindow"] == [
        ["var", "d", at("target", "e")],
        guard(["==", at("op", "e"), ["text", "id"]], exact, ["return", 0]),
        ["var", "slice", ["==", at("op", "e"), ["text", "slice"]]],
        ["var", "code", ["?:", "slice", ["text", "slice-range"], ["text", "index-range"]]],
        ["var", "width", ["?:", "slice", at("val", at("child", ["+", base, 1])), 1]],
        ["var", "start", call("symbolic", at("child", base), "frame", 0)],
        ["var", "limit", call("localLimit", capacity, "width")],
        ["var", "physical", call("inRange", "start", 0, "limit")],
        guard(["!", at("lengthName", "d")], guard(["!", "physical"], fail), done),
        ["var", "n", length], proof,
        guard(fallback, ["var", "root", at("formRow", "start")],
              ["var", "tries", ["?:", ["==", at("formKind", "root"), ["text", "+"]], 3, 1]],
              ["var", "j", 0], ["while", ["<", "j", "tries"], candidate]), fail, ["return", 0]],
        "proveWindow: incorrect window proof")
    # For scalar subscripts the checked owner is an immutable string.
    # A positive subtraction must start at this exact string's byte count.
    pos = at("lo", "pos")
    source = at("env", ["+", "frame", at("slot", "e")])
    length = length_term("text")
    valid = ["||", ["<", at("hi", "pos"), at("lo", "width")],
             call("compareValues", "pos", "width", 1, "at", 0, 0)]
    suffix = ["&&", ["&&", ["!", "safe"], ["==", at("formKind", "root"), ["text", "-"]]],
              [">", at("lo", at("formB", "root")), 0]]
    fixed = ["==", *ends("pos")]
    symbolic_byte = ["return", call("checked", call("arithmeticTerm", call("interval", 1, 255, 0),
                     ["text", "byte"], "text", "pos"), "at")]
    row = at("formRow", "text")
    boundary = length_term("left")
    moved = call("checked", call("arithmeticTerm", call("add", "pos", "splitAt", -1, "at"),
                 ["text", "-"], "pos", "splitAt"), "at")
    # Check both endpoint expressions in this frame before permitting
    # either a simplification or a concrete call into the copying helper.
    def shifted(a, b):
        return call("checked", call("add", a, b, 0, "at"), "at")

    difference = call("arithmeticTerm", call("add", "end", "pos", -1, "at"), ["text", "-"], "end", "pos")

    bad_span = ["do", call("issue", "at", ["text", "slice-range"], at("val", "e"))]
    reversed_ = ["&&", [">", "sequence", 0], ["<", at("lo", "sizeInBytes"), 0]]
    exceeds = ["&&", [">", call("knownOrder", "end", "width", 0), 0],
               [">", at("hi", call("add", "end", "width", -1, "at")), 0]]
    exact = ["&&", ["&&", ["&&", "sourceId", fixed], ["==", *ends("end")]], literal_length("sourceId", "text")]
    size = call("interval", call("textEndpoint", at("lo", "sizeInBytes"), 0),
                call("textEndpoint", at("hi", "sizeInBytes"), 1), 0)
    # A search step may choose only a direct child. The absolute
    # interval of that child is checked against both requested endpoints.
    def matches(i, j):
        return call("sameTermOperand", i, j, 0)

    split_size = length_term("front")
    at_zero = ["&&", ["!", at("lo", "pos")], ["!", at("hi", "pos")]]
    route = call("joinedPart", ["?:", "baseRow", matches("pos", "baseRow"), at_zero],
                 matches("end", "cutRow"), matches("pos", "cutRow"), matches("end", "limitRow"),
                 call("joinedSide", call("knownOrder", "pos", "cutRow", 0)))
    descend = ["while", ["&&", "source", ["==", at("formKind", "source"), ["text", "join"]]], [
        *debit(1), ["var", "front", at("formA", "source")], ["var", "cutRow", split_size],
        ["set", "joinCut", ["?:", "joinCut", "joinCut", "cutRow"]],
        guard("baseRow", ["set", "cutRow", shifted("baseRow", "cutRow")]),
        ["var", "route", route],
        ["var", "partRow", ["?:", ["<", "route", 0], "front", at("formB", "source")]],
        guard(["||", ["==", "route", -1], ["==", "route", 1]],
              ["return", call("checked", call("refine", call("copyVal", "partRow", 0), "at"), "at")]),
        ["if", ["<", "route", 0], [["set", "limitRow", "cutRow"]], [["set", "baseRow", "cutRow"]]],
        ["set", "source", ["?:", "route", at("formRow", "partRow"), 0]]]]
    # Absolute and local indices must refer to the same original
    # concatenation, even after an unsuccessful search of a nested join.
    def ordered(i, j):
        return call("spanOrdered", at("hi", i), at("lo", j), call("knownOrder", i, j, 0))

    def residual(index, split, same, when_equal):
        return ["?:", matches(index, same), when_equal, call("rejoinParts", ["text", "-"], index, split, "at", 0)]

    tail_length = length_term("tailRow")
    fits_tail = call("relativeSpan", at("lo", "beginAt"), at("hi", "endAt"),
                     ordered("beginAt", "endAt"), ordered("endAt", "tailSize"))
    project = guard("joinCut",
        ["if", ordered("end", "joinCut"), [
            ["set", "text", at("formA", at("formRow", "whole"))], ["set", "width", "joinCut"]], [
            ["var", "beginAt", residual("pos", "joinCut", "joinCut", constant_row(0))],
            guard("beginAt", ["var", "tailRow", at("formB", at("formRow", "whole"))],
                  ["var", "tailSize", tail_length],
                  ["var", "endAt", residual("end", "joinCut", "width", "tailSize")],
                  guard(["&&", "endAt", fits_tail], ["set", "text", "tailRow"], ["set", "width", "tailSize"],
                        ["set", "pos", "beginAt"], ["set", "end", "endAt"]))]])
    cross = call("acrossJoin", "sequence", call("knownOrder", "pos", "joinCut", 0),
                 call("knownOrder", "end", "joinCut", 0), matches("end", "width"))
    outer = call("arithmeticTerm", call("interval", 0, 4097 ** 2 - 1, 0), ["text", "ends"], "outerPos", "outerEnd")
    span = guard(["||", "last", ["==", at("op", "e"), ["text", "span"]]],
        ["var", "end", ["?:", "last", at("formB", at("formB", "last")),
                        call("symbolic", at("child", ["+", base, 1]), "frame", 0)]],
        ["var", "joinCut", 0], ["var", "source", row], ["var", "baseRow", 0], ["var", "limitRow", "width"], descend,
        ["var", "whole", "text"], ["var", "outerPos", "pos"], ["var", "outerEnd", "end"], project,
        guard(["||", ["!", call("inRange", "pos", 0, 4096)], ["!", call("inRange", "end", 0, 4096)]], bad_span),
        ["var", "sequence", call("knownOrder", "pos", "end", 0)],
        guard(["&&", ["&&", ["==", "sequence", 3], "joinCut"], ["==", "text", "whole"]], ["set", "sequence", cross]),
        ["var", "sizeInBytes", call("checked", difference, "at")],
        guard(["||", reversed_, exceeds], bad_span),
        ["do", call("narrow", cell("lo", "sizeInBytes"), cell("hi", "sizeInBytes"),
                    ["==", "sequence", -1], at("hi", "width"))],
        ["do", call("checked", "sizeInBytes", "at")],
        guard(["||", ["!", "sequence"], ["!", at("hi", "sizeInBytes")]], ["return", constant_row(0)]),
        guard(["&&", ["!", at("hi", "pos")], ["==", call("knownOrder", "end", "width", 0), 0]], ["return", "text"]),
        ["var", "sourceId", literal_id("text")],
        guard(exact, ["var", "literal", call("spanText", "sourceId", pos, at("lo", "end"))],
              ["set", at("strings", 1), call("max", at("strings", 1), "literal")],
              ["return", constant_row(call("textRank", call("len", "literal"), "literal"))]),
        ["var", "ends", call("arithmeticTerm", call("interval", 0, 4097 ** 2 - 1, 0), ["text", "ends"], "pos", "end")],
        ["var", "resultRow", size], ["set", at("joinSize", "resultRow"), "sizeInBytes"],
        ["var", "piece", call("checked", call("arithmeticTerm", "resultRow", ["text", "span"], "text", "ends"), "at")],
        guard(["!=", "whole", "text"], ["var", "outerPair", outer], ["var", "outerRow", call("copyVal", "piece", 0)],
              ["set", at("joinSize", "outerRow"), "sizeInBytes"],
              ["return", call("checked", call("arithmeticTerm", "outerRow", ["text", "span"], "whole", "outerPair"), "at")]),
        ["return", "piece"])
    from_span = ["==", at("formKind", row), ["text", "span"]]
    byte_read = guard(["||", "first", ["!", at("extent", at("target", "e"))]],
        ["var", "pos", ["?:", "first", at("formA", at("formB", "first")),
                                             call("symbolic", at("child", base), "frame", 0)]],
        ["var", "owner", ["?:", "first", at("formA", "first"), source]],
        ["var", "text", call("checked", call("refine", call("copyVal", "owner", 0), "at"), "at")],
        ["var", "width", length], span,
        ["var", "safe", call("inRange", "pos", 0, 4096)],
        guard("safe", ["set", "safe", valid], ["var", "root", at("formRow", "pos")],
              guard(suffix, ["set", "safe", ["<=", call("knownOrder", at("formA", "root"), "width", 0), 0]]),
              ["set", "safe", ["||", "safe", call("sameTermOperand", "pos", "width", 1)]]),
        guard(["!", "safe"], ["do", call("issue", "at", ["text", "index-range"], at("val", "e"))]),
        guard(["&&", from_span, ["==", at("formKind", at("identity", "text")), ["text", "span"]]],
              ["set", "text", at("identity", "text")]),
        ["while", ["||", ["==", at("formKind", row), ["text", "join"]], from_span], [
            *debit(1), ["if", from_span, [
                ["set", "pos", shifted(at("formA", at("formB", row)), "pos")],
                ["set", "text", at("formA", row)]], [
                ["var", "left", at("formA", row)], ["var", "splitAt", boundary],
                ["var", "way", call("joinedSide", call("knownOrder", "pos", "splitAt", 0))],
                guard(["!", "way"], symbolic_byte),
                ["if", ["<", "way", 0], [["set", "text", "left"]],
                    [["set", "text", at("formB", row)], ["set", "pos", moved]]]]]]],
        ["var", "handle", literal_id("text")],
        ["var", "octet", ["?:", "handle", call("literalByte", "handle", *ends("pos"),
                                             call("textBytes", at("lo", "text"))), 0]],
        guard("octet", ["return", constant_row("octet")]),
        symbolic_byte)
    shift = call("add", call("viewOffset", "binding"), "x", 0, "at")
    collect = call("readAxis", at("collecting"), "axis", "prior", at("readCount"), *ends("v"))
    require(bodies["symbolic"][9:11] == [
        guard(["||", ["==", "k", ["text", "at"]], ["==", "k", ["text", "span"]]], ["return", call("readCell", "e", "frame", 0, 0)]),
        ["var", "x", symbolic_left()]] and
        bodies["readCell"] == [["var", "at", line], byte_read, ["var", "x", call("proveWindow", "e", "frame")],
            ["var", "d", at("target", "e")],
            guard("frame", ["var", "binding", at("env", ["+", "frame", at("slot", "e")])],
                  ["set", "d", call("viewOwner", "binding")], ["set", "x", shift],
                  ["do", call("narrow", cell("lo", "x"), cell("hi", "x"), 0, 1048575)]),
            ["var", "axis", at("axes")], ["var", "prior", at("readCount")],
            ["var", "v", call("storedCell", "d", "x", at("lastStore", "d"), "at", 0, -1)],
            guard(collect, ["var", "nextAxis", call("entryAxis", "axisRow", "axisSource", "axisKey",
                                                    "axis", "v", "e", "x")],
                  ["set", at("axes"), "nextAxis"]),
            ["return", call("resolveRead", "v", "at", 1)]],
        "readCell: incorrect window binding")

    # Check every pair with a writer, including two different bindings of
    # one array. A comparison of the encoded words would miss overlaps.
    def binding_at(index):
        return at("env", ["+", "base", index])

    def compare(x, y, op):
        return call("compareReads", x, y, ["text", op], "at", "e", 0)

    def end(start, width):
        return call("add", start, constant_row(width), 0, "at")

    earlier, later = ["%", "pair", 8], ["/", "pair", 8]
    offsets = call("loanOffsets", "n", "w", at("updateCount", "q"), at("updateCount", "p"),
                   binding_at(earlier), binding_at(later))
    reject = ["do", call("issue", "at", ["text", "update-alias"], at("parameter", "p"))]
    single = ["&&", ["==", "n", 1], ["==", "w", 1]]
    separate = ["||", compare(end("x", "n"), "y", "<="), compare(end("y", "w"), "x", "<=")]
    unknown = ["<", "apart", 0]
    bounded = ["||", call("inRange", "gap", "n", 1048575), call("inRange", "gap", -1048575, ["-", "w"])]
    pair = guard("offsets", guard(["<", "offsets", 0], reject),
        ["var", "x", ["/", "offsets", 32768]], ["var", "y", ["%", "offsets", 32768]],
        ["var", "gap", call("checked", call("add", "y", "x", -1, "at"), "at")],
        ["var", "apart", call("sliceGap", *ends("gap"), "n", "w")],
        guard(unknown, ["if", bounded, [["set", "apart", 1]],
            [["if", single, [["set", "apart", compare("x", "y", "!=")]], [["set", "apart", separate]]]]]),
        guard(["!=", "apart", 1], reject))
    first = ["*", "s", 8]
    require(bodies["proveLoans"] == [
        guard(["!", at("writeCount", "s")], ["return", 0]), ["var", "at", line], ["var", "pair", 8],
        ["while", ["<", "pair", ["*", at("inputs", "s"), 8]], [
            ["var", "p", ["+", first, later]], ["var", "q", ["+", first, earlier]],
            ["var", "w", at("extent", parameter_row("p"))], ["var", "n", at("extent", parameter_row("q"))],
            ["var", "offsets", offsets], pair, ["set", "pair", call("nextLoanPair", earlier, later)]]],
        ["return", 0]], "proveLoans: incorrect view disjointness")


LOOKUP_FUNCTIONS = ("sharedOperand", "operandProbe", "followAffine", "matchBases", "sameTerms", "fixedEnd", "stepOrder", "unitStep", "adjacentRow", "adjacentOrder",
                    "orderRoute", "equalValue", "rootMatch", "initialOrder", "operandRow", "orderEndpoint", "nextWalk",
                    "composeOrder", "mergeOrder", "followRange", "mergeRange",
                    "readBucket", "readCandidate", "readStart", "probeRead", "indexBounds", "indexOrder", "readPair", "readExclusion",
                    "readAxis", "literalByte",
                    "sameSnapshot", "readSlot", "liveHistory", "copyRead", "recordRead", "publishRead", "resetPath")


def check_lookup_rules(functions):
    """Both shortcuts require positive evidence from the current path."""
    from prove_runtime import require
    rule = contract_rule(functions, LOOKUP_FUNCTIONS, "lookup")

    full = [str(-(1 << 63)), str((1 << 63) - 1)]
    row, bit = [1, 32767], [0, 1]
    fixed = ["&&", ["&&", ["==", "loA", "hiA"], ["==", "loB", "hiB"]], ["==", "loA", "loB"]]
    values = [["idA", row], ["idB", row]] + [[k, full] for k in ("loA", "hiA", "loB", "hiB")]
    same = ["||", ["==", "idA", "idB"], fixed]
    disjoint = ["||", ["<", "hiA", "loB"], ["<", "hiB", "loA"]]
    rule("equalValue", values, bit, ["?:", same, 1, 0], width="i64")

    # Rows 33..32767 carry symbolic results. The two signed selectors
    # pick the non-shared rows in the requested comparison direction.
    def selected(position, first, second):
        def earlier(key):
            return ["?:", ["<", key, "limit"], key, 0]
        pair = ["||", ["==", "pair", 1], ["==", "pair", position]]
        return ["?:", pair, earlier(first), earlier(second)]

    pick = ["?:", ["==", "selector", 2], selected(4, "c", "d"),
            ["?:", ["==", "selector", -1], selected(4, "d", "c"),
             ["?:", ["==", "selector", 0], selected(3, "a", "b"), selected(3, "b", "a")]]]
    rule("operandRow", [["pair", [1, 4]], ["selector", [-1, 2]], ["limit", [33, 32768]],
                        *[[k, [33, 32767]] for k in "abcd"]], [0, 32767],
         ["&&", ["<", "result", "limit"], ["==", "result", pick]], full_post=True)
    rule("rootMatch", values, [-1, 1], ["?:", disjoint, 0, ["?:", same, 1, -1]], uses=["SameValue"], width="i64")
    # A current interval has no identity evidence. Only the saved root
    # comparison may use matching identities to settle overlapping ranges.
    rule("indexBounds", values[2:], [-1, 1], ["?:", disjoint, 0, ["?:", fixed, 1, -1]], width="i64")
    strict = ["||", ["==", "side", -1], ["==", "side", 1]]
    live = ["&&", ["&&", ["&&", [">=", "leftId", 33], [">=", "rightId", 33]],
                   ["<=", "leftId", "last"]], ["<=", "rightId", "last"]]
    rule("indexOrder", [["side", [-2, 3]], ["leftId", row], ["rightId", row], ["last", [32, 32767]]],
         [-2, 1], ["?:", ["==", "side", 0], 1, ["?:", strict, 0, ["?:", live, -2, -1]]])
    exact = ["&&", ["&&", ["==", "unknownA", 0], ["==", "unknownB", 0]], ["==", "baseA", "baseB"]]
    rule("matchBases", [["unknownA", bit], ["unknownB", bit], ["baseA", full], ["baseB", full]], bit,
         ["?:", exact, 1, 0], width="i64")
    axes = ["==", at("a"), at("b")]
    for axis in range(1, 16):
        axes = ["&&", axes, ["==", at("a", axis), at("b", axis)]]
    rule("sameTerms", [["a", full, [16]], ["b", full, [16]]], bit, ["?:", axes, 1, 0], width="i64")
    rule("orderRoute", [[k, row] for k in ("id", "x", "y")], [-1, 1],
         ["?:", ["==", "id", "y"], -1, ["?:", ["==", "id", "x"], 1, 0]])

    def boundary(name):
        return ["||", ["==", name, "lowEnd"], ["==", name, "highEnd"]]

    fixed_y = ["&&", ["==", "loY", "hiY"], boundary("loY")]
    rule("fixedEnd", [["x", row], ["y", row]] +
         [[k, full] for k in ("loX", "hiX", "loY", "hiY", "lowEnd", "highEnd")], [0, 32767],
         ["?:", [">=", "lowEnd", "highEnd"], 0, ["?:", ["==", "loX", "hiX"],
          ["?:", boundary("loX"), "x", 0], ["?:", fixed_y, "y", 0]]], width="i64")

    rule("initialOrder", [["idA", row], ["idB", row]] + [[k, full] for k in ("loA", "hiA", "loB", "hiB")]
         + [["equalityOnly", bit]], [-1, 3],
         ["?:", ["||", ["==", "idA", "idB"], fixed], 0, ["?:", ["==", "equalityOnly", 1], 3,
          ["?:", ["<", "hiA", "loB"], -1, ["?:", [">", "loA", "hiB"], 1, 3]]]], uses=["SameValue"], width="i64")
    # Each reversal toggles the sign. Exchanging operands is valid only for addition.
    require(all((1 - 2*i)*(1 - 2*j) == (1 if i == j else -1) and
                (i < j) == (i == 0 and j == 1) for i in (0, 1) for j in (0, 1)), "stepOrder: sign bits")

    def signed_step(slot, up):
        lo, hi = "lo" + slot, "hi" + slot
        at_zero = ["?:", ["==", lo, 0], ["?:", ["==", hi, 0], 0, ["*", 2, up]],
                   ["?:", ["==", hi, 0], ["*", -2, up], 3]]
        return ["?:", [">", lo, 0], up, ["?:", ["<", hi, 0], ["-", up], at_zero]]

    orientation = ["-", 1, ["*", 2, "reverse"]]
    direct = ["*", ["-", 1, ["*", 2, "minus"]], orientation]
    bad = ["||", [">", "loX", "hiX"], [">", "loY", "hiY"]]
    commuted = ["<", "minus", "matchY"]
    rule("stepOrder", [[key, bit] for key in ("minus", "matchX", "matchY", "reverse")] +
         [[key, full] for key in ("loX", "hiX", "loY", "hiY")], [-2, 3],
         ["?:", bad, 3, ["?:", ["==", "matchX", 1], signed_step("Y", direct),
                        ["?:", commuted, signed_step("X", orientation), 3]]], width="i64")

    # Only addition and multiplication permit crossed pairs. For / and %
    # this proves congruence, never an implication in the other direction.
    unsupported = ["!=", "head", ord("+")]
    for symbol in "-*/%":
        unsupported = ["&&", unsupported, ["!=", "head", ord(symbol)]]
    ordered = ["&&", ["!=", "head", ord("*")], ["!=", "head", ord("+")]]
    crossed = ["?:", ["==", "crossed", 1], 3, ["?:", ["==", "oppositePair", 1], 4, 0]]
    rule("sharedOperand", [["head", [0, 255]]] + [[k, bit] for k in
         ("firstPair", "lastPair", "crossed", "oppositePair")], [0, 4],
         ["?:", unsupported, 0, ["?:", ["==", "firstPair", 1], 1,
          ["?:", ["==", "lastPair", 1], 2, ["?:", ordered, 0, crossed]]]])
    # Step probes cannot re-enter knownOrder or construct a scratch difference.
    rule("operandProbe", [["request", [-4, 0]], ["entries", [0, 96]], ["used", [0, 84192]],
                          ["equality", bit], ["linear", bit]], [0, 3],
         ["?:", ["||", ["==", "request", -4], [">=", "used", 65536]], 0,
          ["?:", ["==", "request", -3], ["?:", ["==", "entries", 96], 1, 0],
          ["?:", ["==", "equality", 1], ["+", 2, "linear"], ["-", 1, "linear"]]]],
         ["||", ["<=", "request", -3], ["==", "request", 0]], uses=["ProbeLimit"])

    def unit(n):
        return ["&&", ["==", "lowEnd", n], ["==", "highEnd", n]]

    step = [-1, 1]
    rule("unitStep", [["lowEnd", full], ["highEnd", full]], step,
         ["?:", unit(1), 1, ["?:", unit(-1), -1, 0]], width="i64")
    rule("adjacentRow", [["k", step], ["x", [33, 32767]], ["y", [33, 32767]],
                         ["stepX", step], ["stepY", step]], [-32767, 32767],
         ["?:", ["!=", "stepY", 0], ["*", ["*", "k", "stepY"], "x"],
          ["?:", ["==", "k", 1], ["*", "stepX", "y"], 0]])
    rule("adjacentOrder", [["step", step], ["prior", [-2, 3]]], [-2, 3],
         ["?:", ["||", ["==", "prior", 3], ["==", "step", 0]], 3,
          ["?:", ["==", "step", 1], ["?:", [">=", "prior", 0], 1, ["?:", ["==", "prior", -1], -2, 3]],
           ["?:", ["<=", "prior", 0], -1, ["?:", ["==", "prior", 1], 2, 3]]]])

    sign, evidence = [-2, 2], [-2, 3]
    flip = ["&&", ["==", "matchX", 0], ["==", "matchY", 1]]
    rule("orderEndpoint", [["oriented", sign, [1]], ["x", row], ["y", row], ["side", sign],
                           ["matchX", bit], ["matchY", bit]], [0, 32767],
         ["?:", ["==", "matchX", 1], "y", ["?:", ["==", "matchY", 1], "x", 0]],
         writes=["oriented", 0, ["?:", flip, ["-", "side"], "side"]])
    needed = ["&&", ["&&", ["==", "reverse", 0], ["==", "fromB", 1]],
              ["||", ["==", "equalityOnly", 0], [">", "tail", 0]]]
    rule("nextWalk", [["reverse", bit], ["fromB", bit], ["equalityOnly", bit], ["tail", [0, 96]]],
         [1, 2], ["?:", needed, 1, 2])

    # Generate mirrored clauses from the same sign convention. Test
    # strict evidence first and never shift a signed endpoint past its limit.
    chain, bridge, affine = 3, 3, 3
    for direction, cmp, weak, y, z, shift, limit, guard in (
            (1, ">", ">=", "loY", "hiZ", "+", full[1], "<"),
            (-1, "<", "<=", "hiY", "loZ", "-", full[0], ">")):
        strict = ["||", ["==", "prefix", direction], ["==", "suffix", direction]]
        same = ["&&", [cmp, "prefix", 0], [cmp, "suffix", 0]]
        chain = ["?:", same, ["?:", strict, direction, 2 * direction], chain]
        adjacent = ["&&", ["&&", ["==", "prefix", direction], [guard, y, limit]], ["==", [shift, y, 1], z]]
        touching = ["&&", [weak, "prefix", 0], ["==", y, z]]
        bridge = ["?:", ["||", touching, adjacent], 2 * direction, bridge]
        unit = ["&&", ["&&", ["==", "prefix", direction], [guard, "baseY", limit]],
                ["==", [shift, "baseY", 1], "baseZ"]]
        affine = ["?:", unit, 2 * direction, affine]
    rule("composeOrder", [["prefix", sign], ["suffix", sign]], evidence,
         ["?:", ["==", "prefix", 0], "suffix", ["?:", ["==", "suffix", 0], "prefix", chain]])
    for direction, cmp, weak, y, z in ((1, ">", ">=", "loY", "hiZ"), (-1, "<", "<=", "hiY", "loZ")):
        gap = ["||", ["&&", ["==", "prefix", direction], [weak, y, z]], ["&&", [weak, "prefix", 0], [cmp, y, z]]]
        bridge = ["?:", gap, direction, bridge]
        affine = ["?:", ["&&", [weak, "prefix", 0], [cmp, "baseY", "baseZ"]], direction, affine]
    rule("followAffine", [["prefix", sign], ["baseY", full], ["baseZ", full], ["equalityOnly", bit]],
         evidence, ["?:", ["==", "baseY", "baseZ"], "prefix", ["?:", ["==", "equalityOnly", 1], 3, affine]],
         uses=["FollowRange"], width="i64")
    rule("followRange", [["prefix", sign]] + [[k, full] for k in ("loY", "hiY", "loZ", "hiZ")],
         evidence, bridge, width="i64")

    def oriented(link):
        return ["?:", ["==", "reverse", 0], ["?:", ["==", "prior", ["-", link]], 0, link],
                ["?:", ["==", "prior", link], 0, ["-", link]]]

    # These sets cover the entire declared integer domains of the two tests.
    require({p for p in range(-2, 4) if p*p >= 4} == {-2, 2, 3} and
            {(s, t) for s in range(-1, 3) for t in range(-2, 3) if s*t == -1} == {(-1, 1), (1, -1)},
            "mergeOrder: weak prior or opposed strict edges")
    weak_prior = [">=", ["*", "prior", "prior"], 4]
    meet = ["?:", ["==", ["*", "stamp", "side"], -1], "stamp",
            ["?:", ["==", "atGoal", 0], "prior", oriented("joined")]]
    rule("mergeOrder", [["prior", evidence], ["stamp", [-1, 2]], ["side", sign], ["joined", sign],
                        ["reverse", bit], ["atGoal", bit]], evidence, meet,
         pre=["&&", weak_prior, ["||", ["==", "reverse", 1], ["==", "stamp", 0]]])
    keep = ["||", ["&&", [">=", "prior", -1], ["<=", "prior", 1]], ["==", "inferred", 3]]
    rule("mergeRange", [["prior", evidence], ["inferred", evidence], ["reverse", bit]], evidence,
         ["?:", keep, "prior", oriented("inferred")], uses=["MergeOrder"])

    size, index, bucket = [0, 1024], [0, 1023], [0, 64]
    owner, version = [1, DECLARATION_ROWS - 1], [-1000000, 131056]
    limits = [["minimum", full], ["maximum", full]]
    literal = ["&&", ["&&", ["==", "minimum", "maximum"], [">=", "minimum", 0]], ["<=", "minimum", 1023]]
    rule("readBucket", [["owner", owner], *limits], bucket,
         ["?:", literal, ["%", ["+", ["*", "owner", 17], "minimum"], 64], 64], width="i64")
    state = [0, 131056]
    count = at("reads")
    newer = [">", "version", at("reads", 2)]
    valid = ["&&", ["&&", ["<", "bucket", 64], [">", "hint", 0]], ["<=", "hint", at("reads", 1)]]
    position = ["?:", ["&&", valid, ["<=", "hint", count]], ["-", "hint", 1], 0]
    selected = ["==", "result", ["?:", newer, count, position]]
    inside = ["||", ["==", count, 0], ["<", "result", count]]
    rule("readCandidate", [["hint", size], ["bucket", bucket], ["version", version], ["reads", state, [3]]],
         size, ["&&", ["&&", selected, ["<=", "result", count]], ["||", inside, newer]],
         ["<=", count, 1024], full_post=True)
    pair = [["ownerA", owner], ["versionA", version], ["ownerB", owner], ["versionB", version]]
    match = ["&&", ["==", "ownerA", "ownerB"], ["==", "versionA", "versionB"]]
    rule("sameSnapshot", pair, bit, ["?:", match, 1, 0])
    exact = ["&&", ["&&", match, ["==", "minimum", "wanted"]], ["==", "maximum", "wanted"]]
    rule("readStart", [["position", [1, 1023]], *pair, ["wanted", index], *limits], index,
         ["?:", exact, "position", 0], uses=["SameSnapshot"], width="i64")

    available = ["&&", ["<", "position", count], ["<", at("meter"), 10000000]]
    successor = ["==", "result", ["?:", available, ["+", "position", 1], 0]]
    inside = ["&&", ["<", "position", 1024], ["<=", "result", count]]
    decreases = ["<", ["-", count, "result"], ["-", count, "position"]]
    rule("probeRead", [["meter", [0, 10000000], [1]], ["position", size], ["reads", state, [3]]], size,
         ["&&", successor, ["||", ["==", "result", 0], ["&&", inside, decreases]]], ["<=", count, 1024],
         writes=["meter", 0, ["?:", available, ["+", at("meter"), 1], at("meter")]],
         uses=["ChargeSteps"], full_post=True)

    backlink = [-1024, 32767]
    valid = ["&&", [">=", "backlink", ["-", "active"]], ["<", "backlink", 0]]
    slot = ["?:", valid, ["-", -1, "backlink"], -1]
    rule("readSlot", [["backlink", backlink], ["active", size]], [-1, 1023],
         ["&&", ["==", "result", slot], ["<", "result", "active"]], full_post=True)
    eligible = ["&&", [">=", "active", 2], ["!=", "leftId", "rightId"]]
    for link in ("a", "b"):
        eligible = ["&&", ["&&", eligible, [">=", link, ["-", "active"]]], ["<", link, 0]]
    x, y = ["-", -1, "a"], ["-", -1, "b"]
    first, second = ["/", "result", 1024], ["%", "result", 1024]
    decoded = ["&&", ["&&", ["&&", ["==", first, x], ["==", second, y]],
                       ["<", first, "active"]], ["<", second, "active"]]
    packed = ["?:", eligible, ["+", ["*", x, 1024], y], -1]
    rule("readPair", [["active", size], ["leftId", row], ["rightId", row], ["a", backlink], ["b", backlink]],
         [-1, 1048575], ["&&", ["==", "result", packed], ["||", ["==", "result", -1], decoded]],
         uses=["ReadSlot"], full_post=True)
    equal = ["||", ["||", ["==", "predicate", 2], ["==", "predicate", 3]], ["==", "predicate", 6]]
    exclude = ["&&", ["&&", ["==", "alignment", -1], ["<", "used", 32]],
               ["?:", equal, ["==", "answer", 0], ["==", "answer", 1]]]
    rule("readExclusion", [["alignment", [-1, 1]], ["used", [0, 32]],
                           ["predicate", [1, 6, "Predicate"]], ["answer", bit]],
         bit, ["?:", exclude, 1, 0], uses=["Relation"])
    available = ["&&", ["==", "tracking", 1], ["<", "position", 16]]
    collect = ["&&", ["&&", available, ["<", "before", "afterRead"]], ["!=", "minimum", "maximum"]]
    rule("readAxis", [["tracking", bit], ["position", [0, 16]], ["before", size], ["afterRead", size],
                      ["minimum", full], ["maximum", full]], bit, ["?:", collect, 1, 0], width="i64")
    length = ["#", "text"]
    concrete = ["&&", ["==", "least", "most"], [">=", "least", 0]]
    readable = ["&&", ["&&", concrete, ["<", "least", length]], ["==", length, "expected"]]
    rule("literalByte", [["text", ["string"]], ["least", full], ["most", full], ["expected", [0, 4096]]],
         [0, 255], ["?:", readable, at("text", "least"), 0], width="i64")
    offset = ["-", -1, "head"]
    region = ["&&", [">=", offset, 0], ["<", offset, 8191]]
    rule("liveHistory", [["head", [-1000000, 131056]]], bit, ["?:", ["||", [">=", "head", 1], region], 1, 0])
    contained = ["&&", [">=", "newLo", "oldLo"], ["<=", "newHi", "oldHi"]]
    rule("copyRead", [["original", row], ["candidate", row]] +
         [[k, full] for k in ("oldLo", "oldHi", "newLo", "newHi")], bit,
         ["?:", ["||", ["==", "original", "candidate"], contained], 0, 1], width="i64")
    extend = ["&&", ["==", at("fixed"), "position"], ["<", "bucket", 64]]
    next_count = ["+", "position", 1]
    rule("recordRead", [["forward", [0, 32767], [1]], ["backlink", backlink, [1]], ["position", index],
                        ["rowId", [33, 32767]], ["fixed", size, [1]], ["hint", size, [1]], ["bucket", bucket]],
         [1, 1024], next_count, ["&&", ["==", at("backlink"), 0], ["<=", at("fixed"), "position"]],
         [["forward", 0, "rowId"], ["backlink", 0, ["-", -1, "position"]],
          *[[k, 0, ["?:", extend, next_count, at(k)]] for k in ("fixed", "hint")]], ["ReadSlot"])
    rule("publishRead", [["owners", [0, DECLARATION_ROWS - 1], [1]], ["indices", [0, 32767], [1]], ["versions", version, [1]],
                         ["active", state, [3]], ["owner", owner], ["index", [33, 32767]], ["version", version],
                         ["nextCount", [1, 1024]]], [0, 0], 0,
         ["&&", ["==", "nextCount", ["+", at("active"), 1]], ["<=", at("active", 1), "nextCount"]],
         [["owners", 0, "owner"], ["indices", 0, "index"], ["versions", 0, "version"],
          ["active", 2, ["?:", [">", "version", at("active", 2)], "version", at("active", 2)]],
          ["active", 0, "nextCount"]])
    reset = [["rows", [0, 32767], [1]], ["terms", [0, 84192], [2]], ["orders", [0, 96], [4]],
             ["groups", [0, 32], [1]], ["reads", state, [3]], ["regions", [0, 32767], [3]],
             ["separations", [0, 32], [1]], ["coordinates", [0, 16], [1]]]
    rule("resetPath", reset, [0, 0], 0,
         writes=[[k, j, 32 if k == "rows" else 0] for k, _, (n,) in reset for j in range(n)])


def check_snapshot_lookup(procedures):
    """Only a version above the maximum may skip a nonempty prefix entirely."""
    from prove_runtime import require
    owners = {p["proc"]: p for p in procedures if {"readHint", "readValue", "snapshotCell"}.intersection(p["uses"])}
    require(owners.keys() == {"snapshotCell", "proveUnique", "storedCell"} and
            all(p["proc"] == "snapshotCell" or not {"readHint", "readValue"}.intersection(p["uses"])
                for p in owners.values()), "unexpected read hint access")
    saved = at("readIndex", "j")
    snapshot = [at("readOwner", "j"), at("readHead", "j"), "d", "head"]
    start = call("readStart", "j", *snapshot, at("lo", "x"), at("lo", saved), at("hi", saved))
    value = call("checked", call("refine", call("copyVal", at("readValue", "j"), 0), "at"), "at")
    bounds = [at("varLo", "d"), at("varHi", "d")]
    hint = ["%", "bucket", 64]
    expected = [
        ["var", "bucket", call("readBucket", "d", at("lo", "x"), at("hi", "x"))],
        ["var", "j", call("readCandidate", at("readHint", hint), "bucket", "head", "readCount")],
        ["if", ["&&", "j", ["<", "j", at("readCount")]], [["set", "j", start]], []],
        ["while", ["<", "j", at("readCount")], [
            *snapshot_debit(),
            ["if", ["&&", call("sameSnapshot", *snapshot), ["==", call("matchCell", "x", saved, "at"), 1]],
             [["return", value]], []],
            ["set", "j", "nextRead"]]],
        ["if", [">=", "j", 1024], [["return", call("interval", *bounds, 0)]], []],
        ["var", "v", call("interval", *bounds, ["<=", "head", 0])],
        ["var", "active", call("recordRead", cell("readValue", "j"), cell("formA", "v"), "j", "v",
                               cell("readCount", 1), cell("readHint", hint), "bucket")],
        ["do", call("publishRead", cell("readOwner", "j"), cell("readIndex", "j"), cell("readHead", "j"),
                    "readCount", "d", "x", "head", "active")],
        ["return", "v"]]
    proc = owners["snapshotCell"]
    require(proc["args"] == ["d", "x", "head", "at"] and operations(proc["body"]) == expected,
            "snapshotCell: incorrect read lookup")

    # Replays start at the original snapshot, never at the current store
    # head. Each hop must pass its own slot as the next exclusive bound.
    reads = {p["proc"]: p for p in procedures if p["proc"] == "resolveRead" or "resolveRead" in p["uses"]}
    require(reads.keys() == {"resolveRead", "readCell", "symbolic", "compareReads", "proveUnique"},
            "unexpected read replay clients")
    original, candidate = at("identity", "v"), at("identity", "source")
    low, high = at("lo", "v"), at("hi", "v")
    remember = ["&&", at("readCount"), ["||", ["!", "retain"], at("facts")]]
    first = call("readSlot", at("formA", original), at("readCount"))
    head = at("readHead", "j")
    replay = call("storedCell", at("readOwner", "j"), saved, head, "at", "source", -1)
    copy = call("copyRead", original, candidate, low, high, at("lo", "source"), at("hi", "source"))
    keep = ["?:", ["==", candidate, original], "v", call("checked", "source", "at")]
    proc = reads["resolveRead"]
    require(proc["args"] == ["v", "at", "retain"] and operations(proc["body"]) == [
        ["var", "source", "v"], ["var", "j", ["?:", remember, first, -1]],
        ["while", ["&&", [">=", "j", 0], call("liveHistory", head)], [
            ["set", "source", replay], ["set", "j", call("readSlot", at("formA", candidate), "j")]]],
        ["if", ["&&", "retain", copy], [
            ["set", "source", call("copyVal", "source", 0)],
            ["do", call("narrow", cell("lo", "source"), cell("hi", "source"), low, high)]], []],
        ["return", ["?:", ["!", "retain"], "source", keep]]], "resolveRead: incorrect read replay")

    # Only value reads preserve the original bounds. The comparison sites
    # are also checked by check_contract_import.
    binding = at("env", ["+", "frame", at("slot", "e")])
    value = call("checked", call("refine", call("copyVal", "sourceRow", 0), "at"), "at")
    axis = call("scalarAxis", "sourceRow", at("slot", "e"), at("arity", at("currentFn")), "frame", at("collecting"))
    span = ["slice", "delta", ["+", ["*", "sourceRow", 16], "axis"], 1]
    promote = call("guardBasis", cell("origin", "sourceRow"), span, cell("opaque", "sourceRow"),
                   cell("orderCount", 3), at("lo", "sourceRow"), at("hi", "sourceRow"))
    select = ["&&", [">=", "axis", 0], call("refineOrder", ["-", "sourceRow"])]
    visit = ["if", ["&&", at("opaque", "sourceRow"), at("orderCount")],
             [["var", "axis", axis], ["if", select, [["do", promote]], []]], []]
    unique = operations(reads["proveUnique"]["body"])[6][2]
    require(operations(reads["readCell"]["body"])[-1] == ["return", call("resolveRead", "v", "at", 1)]
            and operations(reads["symbolic"]["body"])[6] == ["if", ["==", "k", ["text", "id"]],
                    [["var", "sourceRow", binding], visit, ["return", call("resolveRead", value, "at", 1)]], []]
            and unique[1] == ["set", "actual", call("resolveRead", "actual", "at", 0)],
            "incorrect read replay mode")


def check_order_search(procedures):
    """Bind the checked sign/queue operations to the exact search using them."""
    from prove_runtime import require

    def stop(condition, result):
        return ["if", condition, [["return", result]], []]

    # The exact flags and (for a substitution) the origins must be
    # checked before either coefficient slice is evaluated.
    def exact(a, b, slopes=False, enabled=None):
        origins = [0, 0] if slopes else [at("origin", a), at("origin", b)]
        bases = call("matchBases", at("opaque", a), at("opaque", b), *origins)
        ready = ["&&", enabled, bases] if enabled is not None else bases
        terms = [["slice", "delta", ["*", row, 16], 16] for row in (a, b)]
        return ["&&", ready, call("sameTerms", *terms)]

    def endpoint(start, row):
        return call("sameTermOperand", start, row, "matchMode")

    # The forward and reverse scans share one stamp. The first visit
    # records the edge's own orientation, never a prefix or composed sign.
    seen = at("orderSeen", "j")
    count = at("orderCount")
    next_row = ["+", "tail", 1]
    enqueue = call("enqueue", cell("orderSeen", "j"), cell("orderQueue", next_row),
                   cell("orderSide", next_row), "tail", "dest", "joined", "side", "reverse")
    tighten = [["set", name, call("orderBound", name, at(bound, "dest"), "joined", end)]
               for end, (name, bound) in enumerate((("leftLo", "lo"), ("leftHi", "hi")))]
    inferred = call("followRange", "joined", at("lo", "dest"), at("hi", "dest"),
                    ["?:", "reverse", "leftLo", at("lo", "b")], ["?:", "reverse", "leftHi", at("hi", "b")])
    gap = ["set", "inclusive", call("mergeRange", "inclusive", inferred, "reverse")]
    affine = call("followAffine", "joined", at("origin", "dest"), at("origin", "goal"), "equalityOnly")
    link_goal = ["||", ["==", "matchMode", -4], at("orderCount", 3)]
    related = exact("dest", "goal", True, ["&&", link_goal, ["!", "atGoal"]])
    answer = [["var", "atGoal", value_comparison("dest", "goal")],
              ["set", "inclusive", call("mergeOrder", "inclusive", seen, "side", "joined", "reverse", "atGoal")],
              ["if", related, [["set", "inclusive", call("mergeRange", "inclusive", affine, "reverse")]], []],
              ["if", ["!", "equalityOnly"], [gap], []],
              stop(["&&", [">=", "inclusive", -1], ["<=", "inclusive", 1]], "inclusive")]
    joined = [["if", "b", answer, []],
              ["if", ["&&", ["!", "equalityOnly"], ["!", "reverse"]], tighten, []],
              ["set", "tail", enqueue],
              ["set", "remaining", ["-", "remaining", 1]]]
    # Probe both endpoints using the same nonrecursive direct test as
    # the walk. Distinct rows can hold exactly the same singleton.
    touch = ["||", endpoint("b", "x"), endpoint("b", "y")]
    first = ["&&", ["&&", "b", ["!", "head"]], ["!", "fromB"]]
    visit = [["var", "y", at("orderRight", "j")], ["if", first, [["set", "fromB", touch]], []],
             ["var", "dest", call("orderEndpoint", cell("orderSide"), "x", "y", at("orderDir", "j"),
                                  endpoint("from", "x"), endpoint("from", "y"))],
             ["if", "dest", [["var", "side", at("orderSide")],
                             ["var", "joined", call("composeOrder", "prefix", "side")],
                             ["if", ["!=", "joined", 3], joined, []]], []]]
    scan = [["var", "x", ["?:", ["&&", "equalityOnly", at("orderDir", "j")], 0, at("orderLeft", "j")]],
            ["if", ["&&", ["!", "head"], "x"],
             [["if", ["!", "reverse"], [["set", seen, 0]], []],
              ["set", "remaining", ["+", "remaining", 1]]], []],
            ["if", ["&&", "x", ["?:", "reverse", ["!=", seen, -2], ["!", seen]]], visit, []],
            ["set", "j", ["-", "j", 1]]]
    walk = [["var", "from", ["?:", "head", at("orderQueue", "head"), ["?:", "reverse", "b", "a"]]],
            ["var", "prefix", ["?:", "head", at("orderSide", "head"), 0]],
            ["if", ["||", "head", "reverse"], debit(count), []],
            ["var", "j", count], ["while", "j", scan], ["set", "head", ["+", "head", 1]]]
    # Both ends of all live equality edges have been tested before
    # accepting an isolated root as unknown. An order query can still
    # cross a numeric gap from the reverse side.
    search = [["var", "goal", ["?:", "reverse", "a", "b"]],
              ["var", "head", 0], ["var", "tail", 0], ["var", "remaining", 0],
              ["while", ["&&", ["<=", "head", "tail"], ["||", ["!", "head"], "remaining"]], walk],
              ["set", "reverse", call("nextWalk", "reverse", "fromB", "equalityOnly", "tail")]]
    # At most two direct rows and their distinct canonical owners.
    # Never exchange the operands of subtraction or infer a sign for
    # an equality-only query. Bind all four endpoints to the saved row.
    kind = at("formKind", "source")
    minus = ["==", kind, ["text", "-"]]
    live = ["||", ["<", "probe", 2], ["!=", "source", at("formRow", "value")]]
    operands = [call("sameTermOperand", k, "base", -3) for k in ("stepLeft", "stepRight")]
    step = call("stepOrder", minus, *operands, "flip",
                *[at(bound, key) for key in ("stepLeft", "stepRight") for bound in ("lo", "hi")])
    inspect = [["var", "flip", ["%", "probe", 2]],
               ["var", "value", ["?:", "flip", "b", "a"]],
               ["var", "source", ["?:", ["<", "probe", 2], at("formRow", "value"), at("identity", "value")]],
               ["if", ["&&", live, ["||", ["==", kind, ["text", "+"]], minus]], [
                   ["var", "base", ["?:", "flip", "a", "b"]],
                   ["var", "stepLeft", at("formA", "source")], ["var", "stepRight", at("formB", "source")],
                   ["set", "inclusive", call("mergeRange", "inclusive", step, 0)],
                   stop(["&&", [">=", "inclusive", -1], ["<=", "inclusive", 1]], "inclusive")], []],
               ["set", "probe", ["+", "probe", 1]]]
    # A zero target never starts a reverse scan or a goal comparison.
    # Only that request may intersect the caller's interval.
    link = ["||", ["||", ["||", ["!", "b"], at("opaque", "a")], at("opaque", "b")], "equalityOnly"]
    publish = call("narrow", cell("lo", "a"), cell("hi", "a"), "leftLo", "leftHi")
    expected = [["var", "inclusive", ["?:", "b", initial_order("equalityOnly"), 3]],
                stop(["!=", "inclusive", 3], "inclusive"),
                stop(exact("a", "b", True, "b"), call("followAffine", 0, at("origin", "a"), at("origin", "b"), "equalityOnly")),
                ["var", "probe", ["?:", "b", 0, 4]],
                ["while", ["&&", ["!", "equalityOnly"], ["<", "probe", 4]], inspect],
                ["var", "matchMode", ["?:", link, -4, -1]],
                ["var", "leftLo", at("lo", "a")], ["var", "leftHi", at("hi", "a")],
                ["var", "fromB", 0],
                ["var", "reverse", 0],
                ["while", ["&&", ["<", "reverse", 2], count], search],
                ["if", ["!", "b"], [["do", publish]], []], ["return", "inclusive"]]
    require([operations(p["body"]) for p in procedures if p["proc"] == "knownOrder"] == [expected],
            "knownOrder: incorrect order search")


def check_value_arguments(procedures):
    """Check all direct comparisons, including the first pass of the term cache."""
    from prove_runtime import require

    def comparisons(node):
        if isinstance(node, list):
            if node[:2] == ["call", "equalValue"] or (
                    node[:2] == ["call", "sameTermOperand"] and node[-1] not in (0, 1, 2)):
                yield node
            for child in node:
                yield from comparisons(child)

    callers, exclusions = {}, {}
    for proc in procedures:
        if "equalValue" in proc["uses"] or "sameTermOperand" in proc["uses"]:
            for node in comparisons(proc["body"]):
                target = exclusions if node[1] == "sameTermOperand" and node[-1] == -2 else callers
                target.setdefault(proc["proc"], []).append(node)
    pair = call("sameTermOperand", "a", "b", -2)
    require(exclusions == {"compareValues": [pair, call("sameTermOperand", "leftText", "rightText", -2)],
                           "compareReads": [pair], "matchCell": [pair]}, "incorrect excluded pair arguments")
    require(callers.keys() == VALUE_PAIRS.keys(), "incorrect symbolic comparison callers")
    for name, pairs in VALUE_PAIRS.items():
        # Only the initial step probes may descend through matching operations.
        # The term cache selects its pass dynamically. Other direct probes
        # must stop before any order walk, scratch projection or shift.
        request = "direct" if name == "arithmeticTerm" else -1
        expected = [call("sameTermOperand", a, b, (-3 if b == "base" else "matchMode")
                         if name == "knownOrder" and b != "goal" else request)
                    for a, b in pairs]
        require(callers[name] == expected, f"{name}: incorrect symbolic value arguments")


TOKEN_READERS = {
    "error": ["tokenText"], "readWord": ["tokenKind", "tokenText"],
    "integer": ["tokenText", "tokenKind"],
    "primary": ["tokenKind"] * 2, "procBlock": ["tokenKind", "tokenText", "tokenText"],
    "graphExpr": ["tokenKind", "tokenText"], "readFn": ["tokenText"],
}
TOKEN_QUERIES = {
    # Counts of row and peek at direct callers, including nested calls.
    "error": (1, 0), "need": (1, 0), "edges": (1, 0), "readOperands": (0, 1),
    "primary": (1, 1), "parseExpr": (2, 1), "readDeclaration": (1, 0),
    "procBlock": (2, 0), "readProcs": (1, 0), "field": (1, 0), "graphExpr": (1, 0),
    "readParams": (1, 0), "readIntent": (1, 0),
    "readFn": (2, 0), "graphFn": (2, 0), "readPure": (0, 1),
    "readClause": (1, 0), "dimension": (1, 0), "graphBlock": (2, 1), "graphProcs": (1, 1),
    "memberPath": (1, 0), "manifest": (1, 1), "loadProgram": (0, 4),
}
TOKEN_PROCEDURES = tuple(dict.fromkeys(("lex", "bounds", "readRange", *TOKEN_READERS, *TOKEN_QUERIES)))
TOKEN_FUNCTIONS = ("row", "peek", "typeToken", "sourceSection", "nextToken", "setToken", "pop")


# C parses a leading zero as octal. Suppress exactly the places
# above the most significant digit, keeping at least the units.
def decimal_digit(index, length=1):
    return ["span", "digits", index, ["+", index, length]]


def count_text(key):
    # With 0 <= key <= base and place > 0, key + base - place
    # reaches base exactly at the first significant digit, never 2*base.
    base = 131072 if key == "literals" else 2000 if key == "total" else 1024
    top = {"position": 10, "words": 10, "buffers": 100, "literals": 100000}.get(key, 1000)
    place, result = top, None
    while place > 1:
        high = ["/", key, place]
        if place == top == 1000:   # 1024 is the largest four-digit count.
            digit = decimal_digit(1, high)
        else:
            value = high if place == top else ["%", high, 10]
            digit = decimal_digit(value, ["/", ["+", key, base - place], base])
        result = digit if result is None else ["+", result, digit]
        place //= 10
    return ["+", result, decimal_digit(["%", key, 10])]


DECIMAL_DIGITS = ["text", "0123456789"]
RESULT_FILL = ["text", ", {{0}}" * 8]
FORMAT_FUNCTIONS = ("optionMode", "commandMode", "contextMode", "reportHead", "effectHead", "reportPaths", "bufferLabel", "rawSummary",
                    "reportOpening", "reportIndex", "reportSeparator",
                    "traceHeader", "traceFields", "signatureHead", "moduleArgument", "textInput", "numberInput", "boundOperator", "entryCall",
                    "functionHead", "resultDeclaration", "runtimeEntry", "bindingText", "tempDeclaration", "literalDeclaration",
                    "implementationHead", "nodeHead", "splitHead", "contractHead", "rawHead", "argumentLabel",
                    "requiresHead", "updateHeader", "outcomeHead", "rangeHead", "rangeTail",
                    "indent", "groupHead", "statementHead", "proofHead", "argType", "literalCode", "literalEnd",
                    "literalRun", "callHead", "operatorText",
                    "streamTarget", "cname", "showUnit", "tmp", "widthText", "showView", "layoutKey", "updateOutput", "emitBefore", "sliceBoundText")
FORMAT_PROCEDURES = ("main", "reportProcs", "moduleSignature", "moduleHeader", "showExpr", "showBlock", "procBlock", "graphBlock",
                     "emitBlock", "emitProcs", "showC", "emitUnit", "checkBlock", "bodyKey", "showRange", "showSource", "showContract",
                     "effectRecord", "diagnosticError", "contracts")


def stream_number(value, mode):
    return ["stream", call("put", call("showNumber", value, mode, ["text", SIGNED_PAIRS]))]


def entry_fields(command):
    """One-digit C parameter names, spaced only in the module wrapper."""
    names = ["v" + str(i) for i in range(8)]
    return ["?:", command, ["text", ",".join(names)], ["text", ", ".join(names)]]


def check_format_contracts(functions):
    """Bind the proved formatters to the source and C representations."""
    from functools import partial
    rule = partial(contract_rule(functions, FORMAT_FUNCTIONS, "formatter"), full_post=True)

    columns = ["?:", ["<=", "depth", 8], ["*", 4, "depth"], ["+", 32, ["-", "depth", 8]]]
    rule("indent", [["depth", [0, 49]]], [0, 73], ["==", "result", columns])

    keyword = ["==", "name", ["text", "if"]]
    for word in ("while", "var", "return"):
        keyword = ["||", keyword, ["==", "name", ["text", word]]]
    rule("groupHead", [["name", ["string"]]], [0, 1], ["==", "result", ["?:", keyword, 1, 0]])

    prefix = "struct cl_arg_"
    alphabet = ["==", "digits", DECIMAL_DIGITS]
    digits = ["digits", ["string"]]
    tag = ["+", ["+", ["+", ["text", prefix], "name"], ["text", "_"]], decimal_digit("position")]
    length, size = ["#", "name"], ["#", "result"]
    spelling = ["==", size, ["+", ["+", len(prefix), length], 2]]
    rule("argType", [["name", ["string"]], ["position", [0, 7]], digits], ["string"],
         ["&&", ["&&", ["==", "result", tag], spelling], ["<=", size, len(prefix) + 63 + 2]],
         ["&&", ["&&", alphabet, [">", length, 0]], ["<=", length, 63]])

    bit = [0, 1]
    allowed = [">", "callee", 0]
    for condition in (["<=", "callee", "limit"], ["==", "skipped", 0],
                      ["==", "relationOnly", 0], ["==", "textResult", 1]):
        allowed = ["&&", allowed, condition]
    rule("streamTarget", [["callee", [0, 1408]], ["limit", [0, 1408]], ["skipped", bit],
                          ["relationOnly", bit], ["textResult", bit]], bit,
         ["==", "result", ["?:", allowed, 1, 0]])
    cut = ["#", "prefix"]
    post = ["==", "result", ["+", "prefix", "name"]]
    for clause in (["==", size, ["+", cut, length]], ["<=", size, 75],
                   ["==", ["span", "result", 0, cut], "prefix"],
                   ["==", ["span", "result", cut, size], "name"]):
        post = ["&&", post, clause]
    rule("cname", [["prefix", ["string"]], ["name", ["string"]]], ["string"], post,
         ["&&", ["&&", ["<=", cut, 12], [">", length, 0]], ["<=", length, 63]])

    length = ["#", "unit"]
    empty, graph = ["==", length, 0], ["==", "json", 1]
    printed = ["?:", graph, ["+", ["+", ["text", ',"'], "unit"], ["text", '"']], ["+", ["text", " @"], "unit"]]
    width = ["?:", empty, 0, ["+", length, ["?:", graph, 3, 2]]]
    unit_limit = ["<=", length, 1 + 16 * (63 + 1)]
    rule("showUnit", [["unit", ["string"]], ["json", bit]], ["string"],
         ["&&", ["==", "result", ["?:", empty, ["text", ""], printed]], ["==", size, width]],
         unit_limit)

    def slot(index):
        tens = ["/", index, 10]
        high = ["?:", ["==", tens, 0], ["text", ""], decimal_digit(tens)]
        return ["+", ["+", ["+", ["text", "t["], high], decimal_digit(["%", index, 10])], ["text", "]"]]

    capacity = ["allocated", [1, 64]]
    length = ["?:", ["==", ["/", "position", 10], 0], 4, 5]
    rule("tmp", [digits, ["position", [0, 63]], capacity], ["string"],
         ["&&", ["==", "result", slot("position")], ["==", size, length]],
         ["&&", alphabet, ["<", "position", "allocated"]], uses=["TempSlot"], width="i64")

    decimal = count_text("width")
    rule("widthText", [digits, ["width", [0, 1024]]], ["string"],
         ["&&", ["&&", ["==", "result", decimal], [">=", size, 1]], ["<=", size, 4]], alphabet, width="i64")

    def join(*parts):
        from functools import reduce
        return reduce(lambda a, b: ["+", a, b], parts)

    heading = ["?:", ["==", "exported", 1],
               join(["text", "struct cl_result_"], "name", ["text", " cl_api_"], "name"),
               join(["text", "static V z_"], "name")]
    opened = ["?:", ["==", "countArgs", 0], ["text", "(void"], ["text", "("]]
    name_limit = ["&&", [">", ["#", "name"], 0], ["<=", ["#", "name"], 63]]
    rule("signatureHead", [["name", ["string"]], ["countArgs", [0, 8]], ["exported", bit]],
         ["string"], ["==", "result", join(heading, opened)], name_limit)
    scalar = ["?:", ["==", "asText", 1], ["text", "struct cl_string input"], ["text", "long long v"]]
    parameter = ["?:", ["==", "width", 0], scalar, join(tag, ["text", " input"])]
    entry = join(["text", "int main(int n,char **a){cl_ac=n;cl_av=a;V r=z_"], "name",
                 ["text", "();return fflush(stdout)||ferror(stdout)?2:(int)r;}\n"])
    rule("runtimeEntry", [["name", ["string"]]], ["string"], ["==", "result", entry], name_limit)
    value = ["?:", ["==", "asText", 1], ["text", " r = {1, {{0}}"], ["text", " r = {1, 0"]]
    initial = join(["text", " {\n    struct cl_result_"], "name", value,
                   ["span", "fill", 0, ["*", "writes", len(", {{0}}")]], ["text", "};\n"])
    rule("resultDeclaration", [["name", ["string"]], ["asText", bit], ["writes", [0, 8]], ["fill", ["string"]]],
         ["string"], ["==", "result", initial], ["&&", name_limit, ["==", "fill", RESULT_FILL]])

    def choice(key, yes, no):
        return ["?:", ["==", key, 1], ["text", yes], ["text", no]]

    # The same parameter index must occur at every use. The two argv
    # offsets themselves are inserted by boundary between these fragments.
    pos = ["position", [0, 7]]
    index = decimal_digit("position")
    def fragment(pattern):
        parts = pattern.split("{}")
        return join(["text", parts[0]], *(v for part in parts[1:] for v in (index, ["text", part])))

    pieces = ("    const char *v{} = input{}.data;\n    if (cl_text_length(v{})<0) return r;\n",
              "#ifdef _WIN32\n    char utf8{}[4097];\n    const char *v{}=cl_text_arg(argc,",
              ",utf8{});\n#else\n    const char *v{}=argv[",
              "];\n#endif\n    if (!v{} || strlen(v{})>4096) return 2;\n")
    result = fragment(pieces[-1])
    for i, piece in ((4, pieces[2]), (1, pieces[1]), (0, pieces[0])):
        result = ["?:", ["==", "partId", i], fragment(piece), result]
    handle = fragment('const char *v{}=cl_ptr(t{});if(strlen(v{})>4096) cl_stop("string-length");\n')
    result = ["?:", ["&&", [">=", "partId", 2], ["<=", "partId", 3]], handle, result]
    rule("textInput", [digits, pos, ["partId", [0, 5]]], ["string"], ["==", "result", result], alphabet)

    zero = ["==", "width", 0]
    command = ["==", "mode", 1]
    native = [">=", "mode", 2]
    declaration = ["?:", command, join(["text", "    long long v"], index), ["text", ""]]
    array = join(["text", "["], decimal, ["text", "];\n    for(int j=0; j<"])
    writable = [">", "writes", 0]
    pointer = ["?:", writable, ["text", "    long long *v"], ["text", "    const long long *v"]]
    view = join(pointer, index, ["text", " = input"], index, ["text", ".data;\n    for (int j=0; j<"])
    start = ["?:", native, ["text", "for(int j=0;j<"], ["?:", command, array, view]]
    end = ["?:", native, ["text", ";++j) "], choice("mode", "; ++j) {\n", "; ++j)\n")]
    loop = ["?:", zero, choice("mode", ";\n", ""), join(start, decimal, end)]
    parse = join(["text", "    errno=0;\n    v"], index, ["?:", zero, ["text", ""], ["text", "[j]"]],
                 ["text", "=strtoll(argv["])
    check_input = ["?:", native, ["text", "if(v"], ["?:", command, parse, ["text", "    if (v"]]]
    mode = ["mode", [0, 3]]
    rule("numberInput", [digits, pos, ["width", [0, 1024]], ["writes", [0, 16]], mode], ["string"],
         ["==", "result", join(declaration, loop, check_input)], alphabet, uses=["WidthText"], width="i64")
    suffix = ["?:", zero, ["text", ""], ["text", "[j]"]]
    operator = ["?:", ["==", "mode", 0], choice("upperSide", " > ", " < "), choice("upperSide", ">", "<")]
    rule("boundOperator", [digits, pos, ["width", [0, 1024]], mode, ["upperSide", bit]], ["string"],
         ["==", "result", join(index, suffix, operator)], alphabet)

    # Derive both endpoint formulas from the variable and separator lengths.
    def prefix_length(separator):
        return ["-", ["*", "countArgs", 2 + len(separator)], len(separator)]

    compact = [">", "mode", 0]
    count = ["?:", ["==", "countArgs", 0], 0, ["?:", compact, prefix_length(","), prefix_length(", ")]]
    invocation = join("name", ["text", "("], ["span", "fields", 0, count])
    module = ["==", "mode", 0]
    ordinary, direct = ["==", "mode", 2], ["==", "mode", 3]
    assignment = choice("asText", "    struct cl_string result = f_", "    long long result = f_")
    printing = choice("asText", '    return printf("%s\\n",f_', '    return printf("%lld\\n",f_')
    before = ["?:", module, ["text", "    r.value = f_"], ["?:", writable, assignment, printing]]
    finish = ")<0 || fflush(stdout) ? 2 : 0;\n}\n"
    no_updates = choice("asText", ").data" + finish, ")" + finish)
    updates = choice("asText", ');\n    if (printf("%s",result.data)<0) return 2;\n',
                     ');\n    if (printf("%lld",result)<0) return 2;\n')
    after = ["?:", module, ["text", ");\n"], ["?:", ["==", "writes", 0], no_updates, updates]]
    before = ["?:", direct, ["text", "struct cl_string out=f_"],
              ["?:", ordinary, choice("asText", "return cl_s(f_", "return f_"), before]]
    after = ["?:", direct, ["text", ");return cl_write(out.data,strlen(out.data));}\n"],
             ["?:", ordinary, choice("asText", ").data);}\n", ");}\n"), after]]
    valid = ["&&", name_limit, ["||", ["!=", "mode", 3], ["==", "asText", 1]]]
    rule("entryCall", [["name", ["string"]], ["fields", ["string"]], ["countArgs", [0, 8]],
                       ["asText", bit], ["writes", [0, 8]], mode], ["string"],
         ["==", "result", join(before, invocation, after)],
         ["&&", valid, ["==", "fields", entry_fields(compact)]])

    function = join(choice("skipped", "/* unverified */\n", ""),
                    choice("asText", "static struct cl_string f_", "static long long f_"), "name", opened)
    rule("functionHead", [["name", ["string"]], ["skipped", bit], ["asText", bit], ["countArgs", [0, 8]]],
         ["string"], ["==", "result", function], name_limit)
    readonly = ["&&", [">", "width", 0], ["==", "writes", 0]]
    first, wrapper = ["==", "position", 0], ["==", "mode", 2]
    public = join(["?:", first, ["text", ""], ["text", ", "]], parameter, index)
    comma = ["?:", first, ["text", ""], ["?:", wrapper, ["text", ","], ["text", ", "]]]
    spelling = ["?:", wrapper, choice("asText", "V t", "V v"), choice("asText", "const char *v", "long long v")]
    typed = join(["?:", readonly, ["text", "const "], ["text", ""]], spelling)
    view = ["?:", ["==", "width", 0], ["text", ""], join(["text", "["], decimal, ["text", "]"])]
    formal = ["?:", ["==", "mode", 0], public, join(comma, typed, index, view)]
    valid = ["&&", ["&&", alphabet, name_limit[1]], name_limit[2]]
    rule("moduleArgument", [digits, ["name", ["string"]], pos, ["width", [0, 1024]], ["asText", bit],
                            ["writes", [0, 16]], ["mode", [0, 2]]], ["string"], ["==", "result", formal],
         ["&&", valid, ["||", ["==", "width", 0], ["==", "asText", 0]]], uses=["ArgType", "WidthText"], width="i64")

    index = count_text("position")
    simple = ["||", ["==", "mode", 2], ["&&", ["==", "mode", 3], ["==", "asText", 0]]]
    local = ["==", "mode", 5]
    alias = join(["?:", local, ["text", ";\nconst char *v"], ["text", ";\n    const char *v"]], index,
                 ["?:", local, ["text", "=s"], ["text", " = s"]])
    prefix = ["?:", ["<", "mode", 2], choice("asText", "    struct cl_string s", "    long long v"),
              ["?:", ["==", "mode", 4], choice("asText", "    return s", "    return v"), alias]]
    ending = ["?:", ["==", "mode", 4], ["text", ";\n}\n"], ["?:", [">=", "mode", 3], ["text", ".data;\n"],
              ["?:", ["==", "mode", 0], ["text", " = "], ["text", ""]]]]
    binding = ["?:", simple, ["text", ";\n"], join(prefix, index, ending)]
    local_slot = ["/", "mode", 5]
    last = ["+", 8+32-1, ["*", 64-(8+32), local_slot]]
    valid = ["&&", ["&&", alphabet, ["<=", "position", last]], [">=", "asText", local_slot]]
    rule("bindingText", [digits, ["position", [0, 63]], ["asText", bit], ["mode", [0, 5]]],
         ["string"], ["==", "result", binding], valid, uses=["WidthText"])

    def storage(key, prefix):
        array = join(["text", prefix], count_text(key), ["text", "];"])
        return ["?:", ["==", key, 0], ["text", ""], array]

    rule("tempDeclaration", [digits, ["words", [0, 64]]], ["string"],
         ["==", "result", join(["text", "{"], storage("words", "V t["))], alphabet, uses=["WidthText"])
    rule("literalDeclaration", [digits, ["literals", [0, 131071]]], ["string"],
         ["==", "result", join(storage("literals", "static V l["), ["text", "cl_enter();\n"])], alphabet)

    names = ["&&", ["&&", name_limit, [">", ["#", "rule"], 0]], ["<=", ["#", "rule"], 63]]
    record = join(["text", '{"fn":"'], "name", ["text", '","intent":"'], "rule", ["text", '"'],
                  choice("isWide", ',"arithmetic":"i64"', ""), ["text", ',"unverified":'],
                  choice("skipped", "true", "false"))
    source = join(["text", "intent "], "rule", choice("isWide", "<i64>(", "("))
    rule("contractHead", [["name", ["string"]], ["rule", ["string"]], ["isWide", bit],
                          ["skipped", bit], ["json", bit]], ["string"],
         ["==", "result", ["?:", graph, record, source]], names)
    rule("rawHead", [["name", ["string"]], ["json", bit]], ["string"],
         ["==", "result", ["?:", graph, join(["text", '{"unverified":true,"proc":"'], "name", ["text", '","args":[']),
                           join(["text", "\nunverified proc "], "name", ["text", "("])]], name_limit)
    named = ["==", "hasType", 1]
    plain = ["==", "json", 0]
    first = ["==", "position", 0]
    prefix = ["?:", first, ["text", ""], ["?:", named, ["text", ", "], ["text", ","]]]
    typed = join(["?:", first, ["text", '["'], ["text", ',["']], "name", ["text", '",['])
    untyped = join(["?:", first, ["text", '"'], ["text", ',"']], "name", ["text", '"'])
    label = ["?:", plain, join(prefix, "name"), ["?:", named, typed, untyped]]
    rule("argumentLabel", [["name", ["string"]], ["position", [0, 7]], ["hasType", bit], ["json", bit]],
         ["string"], ["==", "result", label], name_limit)
    # A clause closes its predecessor. One graph update is a triple,
    # while multiple updates require an additional enclosing array.
    prelude = ["?:", graph, choice("present", '],"requires":', '],"requires":null'),
               choice("present", ";\n    requires ", "")]
    rule("requiresHead", [["json", bit], ["present", bit]], ["string"], ["==", "result", prelude])
    updates = ["?:", ["==", "offset", 0], choice("total", ',"updates":["', ',"updates":[["'), ["text", '],["']]
    entry = ["?:", plain, join(["text", ";\n    updates "], "name", ["text", "["]), join(updates, "name", ["text", '",'])]
    rule("updateHeader", [["name", ["string"]], ["offset", [0, 15]], ["total", [1, 16]], ["json", bit]],
         ["string"], ["==", "result", entry], ["&&", ["&&", ["<", "offset", "total"], name_limit[1]], name_limit[2]])
    close = ["?:", [">", "total", 1], ["text", "]]"], choice("total", "]", "")]
    outcome = ["?:", graph, join(close, choice("alternatives", ',"allows":', ',"ensures":')),
               choice("alternatives", ";\n    allows ", ";\n    ensures ")]
    rule("outcomeHead", [["json", bit], ["total", [0, 16]], ["alternatives", bit]],
         ["string"], ["==", "result", outcome])
    source = join(choice("skipped", ";\n}\nunverified ", ";\n}\n"), choice("block", "proc ", "fn "),
                  "name", ["text", " implements "], "rule", choice("block", " ", " {\n"))
    record = choice("block", ',"body":', ',"nodes":[')
    raw = ["==", "signature", 0]
    valid_rule = ["?:", raw, ["&&", ["==", ["#", "rule"], 0], ["==", "block", 1]], [">", ["#", "rule"], 0]]
    rule("implementationHead", [["name", ["string"]], ["rule", ["string"]], ["skipped", bit],
                                ["block", bit], ["json", bit], ["signature", [0, 1408]]], ["string"],
         ["==", "result", ["?:", raw, choice("json", ',"body":', " "), ["?:", graph, record, source]]],
         ["&&", ["&&", name_limit, ["<=", ["#", "rule"], 63]], valid_rule])
    unit = ["?:", empty, ["text", '","depends":'],
            join(["text", '","unit":"'], "unit", ["text", '","depends":'])]
    record = join(["?:", first, ["text", '{"id":"'], ["text", ',{"id":"']], "name", unit)
    suffix = ["?:", empty, ["text", ""], join(["text", " @"], "unit")]
    source = ["?:", ["==", ["+", "position", 1], "nodes"], ["text", "    return "],
              join(["text", "    let "], "name", suffix, ["text", " "])]
    rule("nodeHead", [["name", ["string"]], ["unit", ["string"]], ["position", [0, 31]],
                      ["nodes", [1, 32]], ["json", bit]], ["string"],
         ["==", "result", ["?:", graph, record, source]],
         ["&&", ["&&", name_limit, unit_limit], ["<", "position", "nodes"]], uses=["ShowUnit"])
    rule("splitHead", [["name", ["string"]], ["json", bit]], ["string"],
         ["==", "result", ["?:", graph, join(["text", ',"split":["'], "name", ["text", '",']),
                           join(["text", "    proof { split "], "name", ["text", " at "])]], name_limit)

    def action(word):
        return ["==", "kind", ["text", word]]

    wire = ["?:", action("var"), join(["text", ',"var","'], "name", ["text", '",']),
            join(["text", ',"'], "kind", ["text", '",'])]
    branch = ["||", action("if"), action("while")]
    ordinary = join(["text", " "], "kind", ["?:", branch, ["text", " ("], ["text", " "]])
    prefix = ["?:", ["==", "grouped", 1], ["text", " ("], ["text", " "]]
    source = ["?:", ["||", action("set"), action("do")], prefix,
              ["?:", action("var"), join(["text", " var "], "name"), ordinary]]
    limits = ["&&", ["&&", [">", ["#", "kind"], 0], ["<=", ["#", "kind"], 7]], ["<=", ["#", "name"], 63]]
    rule("statementHead", [["kind", ["string"]], ["name", ["string"]], ["mode", [0, 2]], ["grouped", bit]],
         ["string"], ["==", "result", ["?:", ["!=", "mode", 0], wire, source]], limits)
    invariant = ["==", "position", 0]
    rule("proofHead", [["json", bit], ["position", bit]], ["string"],
         ["==", "result", ["?:", graph, ["?:", invariant, ["text", "["], ["text", ","]],
                           ["?:", invariant, ["text", "invariant "], ["text", "; decreases "]]]])

    def equal(key, value):
        return ["==", key, ["text", value] if isinstance(value, str) else value]

    def select(test, yes, no):
        return ["?:", test, yes, no]

    def modes(name, inputs, bounds, result):
        rule(name, [[k, v] for k, v in inputs], bounds, ["==", "result", result])

    paired = 0
    for word, code in (("--require-effects", 4), ("--require-contracts", 3), ("--incremental", 2)):
        invalid = ["||", equal("value", 0), ["!=", at("flags", code - 1), 0]]
        if code == 2:
            invalid = ["||", invalid, equal("preview", 1)]
        paired = select(equal("flag", word), select(invalid, -2, code), paired)
    suffix = select(equal("endRun", 1), -1, select(equal("strictFlag", 1), 1, select(["<", "argc", 5], 0, paired)))
    handle = [0, 65535]
    rule("optionMode", [["argc", [4, 2147483647]], ["flag", ["string"]], ["endRun", bit], ["strictFlag", bit],
                        ["value", handle], ["preview", bit], ["flags", handle, [4]]],
         [-2, 4], ["==", "result", suffix])

    # The first four command codes are exactly the four report layouts.
    listing = -1
    for code, cmd in reversed(list(enumerate(("source", "graph", "check", "effects", "contracts", "diagnose")))):
        match = equal("command", cmd)
        if cmd in ("effects", "contracts"):
            match = ["||", match, equal("command", "preview-" + cmd)]
        listing = select(match, code, listing)
    entry = -1
    for code, cmd in ((11, "emit-parallel"), (10, "emit-header"), (9, "emit-module"), (8, "emit-c")):
        entry = select(equal("command", cmd), code, entry)
    three, four, five = (equal("argc", n) for n in (3, 4, 5))
    context = ["||", ["||", four, five], ["&&", three, equal("links", 1)]]
    regular = select(four, entry, select(["!=", "argc", 3], -1, listing))
    command = select(equal("command", "context"), select(context, 6, -1),
                     select(equal("command", "run"), select([">=", "argc", 4], 7, -1), regular))
    modes("commandMode", [("command", ["string"]), ("argc", [3, 2147483647]), ("links", bit)], [-1, 11], command)

    def reserved(key):
        return ["||", ["==", key, "allNames"], ["==", key, "withLinks"]]

    duplicate = ["||", reserved("owner"), ["&&", five, reserved("selectorId")]]
    query = select(equal("links", 1), select(three, 2, select(duplicate, -1, 1)),
                   select(five, 1, select(four, select(["==", "owner", "allNames"], 2, 0), -1)))
    modes("contextMode", [("argc", [3, 5]), ("links", bit), ("owner", handle), ("selectorId", handle),
                          ("allNames", [1, 65535]), ("withLinks", [1, 65535])], [-1, 2], query)
    layout, count, index = [0, 3], [0, 1024], [0, 1407]
    version = select([">", "raw", 0], ["text", '{"version":2,"functions":['], ["text", '{"version":1,"functions":[\n'])
    modes("reportOpening", [("mode", layout), ("raw", count)], ["string"],
          select(equal("mode", 3), ["text", '{"version":1,"buffers":['], select(["!=", "mode", 1], ["text", ""], version)))
    scheduled = ["&&", [">", "definitionId", 0], ["<=", "definitionId", "prefixCount"]]
    rule("reportIndex", [["i", index], ["prefixCount", [0, 1408]], ["definitionId", [0, 1408]]], [1, 1408],
         ["==", "result", select(["<", "i", "prefixCount"], "definitionId", ["+", "i", 1])],
         ["||", [">=", "i", "prefixCount"], scheduled])
    # Empty pure sections still need the graph's procedures field before the first raw record.
    compact = ["&&", [">", "raw", 0], ["<", "i", "prefixCount"]]
    separator = select(equal("i", 0), ["text", ""], select(compact, ["text", ","], ["text", ",\n"]))
    separator = select(["==", "i", "prefixCount"], ["text", '],"procedures":[\n'], separator)
    first_effect = select(equal("i", 0), ["text", '],"functions":['], ["text", ","])
    modes("reportSeparator", [("layout", layout), ("i", index), ("prefixCount", [0, 1408]), ("raw", count)], ["string"],
          select(equal("layout", 3), first_effect, select(["!=", "layout", 1], ["text", ""], separator)))
    label = ["?:", ["==", "skipped", 1], ["text", "EXEMPT "],
             ["?:", ["==", "relationOnly", 1], ["text", "RELATION "], ["text", "VERIFIED "]]]
    rule("reportHead", [["name", ["string"]], ["rule", ["string"]], ["skipped", bit], ["relationOnly", bit]],
         ["string"], ["==", "result", join(label, "name", ["text", " implements "], "rule", ["text", " ("])],
         names)
    raw = equal("rule", 0)
    flag = select(["||", raw, equal("skipped", 1)], ["text", "true"], ["text", "false"])
    tail = select(raw, ["text", ',"args":['], select(equal("cells", 0), ["text", ""], ["text", ',"inputCells":']))
    head = join(select(equal("mode", 3), ["text", ',"directEffects":'], ["text", ""]),
                ["text", '{"name":"'], "name", ["text", '","unverified":'], flag, tail)
    rule("effectHead", [["name", ["string"]], ["mode", [2, 3]], ["rule", [0, 1408]], ["skipped", bit], ["cells", count]],
         ["string"], ["==", "result", head], name_limit)
    selector = ["?:", ["==", "selector", ["text", "--locals"]], ["text", "null"],
                join(["text", '"'], "selector", ["text", '"'])]
    header = join(["text", '{"function":"'], "name", ["text", '","variable":'], selector,
                  ["text", ',"unverified":'], ["?:", ["==", "skipped", 1], ["text", "true"], ["text", "false"]],
                  ["text", ',"bindings":['])
    rule("traceHeader", [["name", ["string"]], ["selector", ["string"]], ["skipped", bit]], ["string"],
         ["==", "result", header],
         ["&&", ["&&", name_limit, [">", ["#", "selector"], 0]], ["<=", ["#", "selector"], 63]])
    fields = join(["text", ',"name":"'], "name", ["text", '","kind":"'], "kind", ["text", '","location":'])
    rule("traceFields", [["name", ["string"]], ["kind", ["string"]]], ["string"], ["==", "result", fields],
         ["&&", ["&&", name_limit, [">", ["#", "kind"], 0]], ["<=", ["#", "kind"], 16]])
    plural = ["?:", ["==", "pathsDone", 1], ["text", " symbolic path"], ["text", " symbolic paths"]]
    split = ["?:", ["!=", "divided", 0], ["text", ", checked split"], ["text", ""]]
    rule("reportPaths", [digits, ["pathsDone", [1, 1024]], ["divided", [0, 65535]]], ["string"],
         ["==", "result", join(count_text("pathsDone"), plural, split, ["text", ")\n"])],
         alphabet, uses=["WidthText"], width="i64")
    summary = join(["text", "EXEMPT "], count_text("raw"), ["text", " procedures, "],
                   count_text("buffers"), ["text", " buffers; dependencies checked\n"])
    summary = select(["||", ["!=", "mode", 2], equal("raw", 0)], ["text", ""], summary)
    summary = select(equal("mode", 3), ["text", "]}"], select(equal("mode", 1), ["text", "\n]}\n"], summary))
    rule("rawSummary", [digits, ["raw", count], ["buffers", [0, 512]], ["mode", layout]], ["string"],
         ["==", "result", summary], alphabet, uses=["WidthText"], width="i64")
    start = ["?:", [">", "index", 1], ["text", ',["'], ["text", '["']]
    heading = ["?:", graph, join(start, "name", ["text", '",']), join(["text", "buffer "], "name", ["text", "["])]
    rule("bufferLabel", [["name", ["string"]], ["index", [1, 512]], ["json", bit]], ["string"],
         ["&&", ["==", "result", heading], ["<=", size, 71]], name_limit)

    # Source and contract views carry the index unit.
    opening = ["?:", ["==", "mode", 0], ["text", "["], ["text", ",["]]
    suffix = ["?:", empty, ["text", ""],
              ["?:", ["==", "mode", 1], printed[2], printed[3]]]
    view = ["+", ["+", ["+", opening, decimal], suffix], ["text", "]"]]
    result = ["?:", ["==", "width", 0], ["text", ""], view]
    rule("showView", [digits, ["width", [0, 1024]], ["unit", ["string"]], ["mode", bit]], ["string"],
         ["&&", ["==", "result", result], ["<=", size, 1035]], ["&&", alphabet, unit_limit],
         uses=["WidthText", "ShowUnit"], width="i64")
    # Exported layouts bind writable positions separately. In code keys
    # both markers precede the optional width. Neither uses proof units.
    text_flag = ["==", "asText", 1]
    exported = equal("exported", 1)
    tags = join(choice("asText", "t", ""), select([">", "writes", 0], ["text", "!"], ["text", ""]))
    width = join(choice("exported", "_", ",["), decimal, choice("exported", "", "]"))
    scalar = ["&&", equal("exported", 0), equal("width", 0)]
    field = select(["&&", exported, text_flag], ["text", "_t"], select(scalar, ["text", ""], width))
    layout = join(select(exported, ["text", ""], tags), field)
    rule("layoutKey", [digits, ["width", [0, 1024]], ["asText", bit], ["writes", [0, 16]], ["exported", bit]],
         ["string"], ["&&", ["==", "result", layout], ["<=", size, 9]], alphabet, uses=["WidthText"], width="i64")
    # Version and member spelling follow the writable parameter count.
    # Member suffix and source argument use the original parameter position.
    number = decimal_digit("position")
    version = select(equal("writes", 0), ["text", "v1_"], select(equal("writes", 1), ["text", "v2_"],
                     join(["text", "v3_"], decimal_digit("writes"), ["text", "_"])))
    printed_array = join(["text", "    for (int j=0; j<"], decimal, ["text", '; ++j) if (printf(" %lld",v'],
                         number, ["text", "[j])<0) return 2;\n"])
    suffix = select(equal("writes", 1), ["text", ""], number)
    member = join(choice("mode", " ", "    r."), join(["text", "updated"], suffix),
                  select(equal("mode", 1), ["text", ";"], join(["text", " = input"], number, ["text", ";\n"])))
    output = select(equal("mode", 0), version, select(equal("mode", 3), printed_array, member))
    valid = select(equal("mode", 0), equal("position", 0), [">", "writes", 0])
    cells = select(["<", "mode", 2], equal("width", 0), [">", "width", 0])
    rule("updateOutput", [digits, ["position", [0, 7]], ["writes", [0, 8]], ["width", [0, 1024]], ["mode", [0, 3]]],
         ["string"], ["==", "result", output], ["&&", ["&&", alphabet, valid], cells], uses=["WidthText"], width="i64")
    bound = join(["text", ",sizeof(b_"], "name", ["text", ")/sizeof(b_"], "name", ["text", "[0])-"], decimal, ["text", "+1"])
    rule("sliceBoundText", [["name", ["string"]], ["width", [1, 1024]], digits], ["string"], ["==", "result", bound],
         ["&&", name_limit, alphabet], uses=["WidthText"], width="i64")
    # A formal view follows the numeric range in JSON. Locals instead
    # carry a leading width and a nullable value unit before the index unit.
    view_args = [digits, ["width", [-1048577, 1024]], ["unit", ["string"]]]
    named_width = ["?:", graph, join(["text", '"'], "named", ["text", '"']), "named"]
    label = ["?:", [">", ["#", "named"], 0], named_width, decimal]
    graph_unit = ["?:", empty, ["text", ""], printed[2]]
    source_unit = ["?:", empty, ["text", ""], printed[3]]
    before = join(["text", "["], label, ["?:", graph, ["text", ","], join(source_unit, ["text", "]: "])])
    # Only named local views carry a negative width. The move sentinel
    # must be distinguished from the largest heap extent.
    def owned(kind):
        return ["?:", graph, join(["text", '[["' + kind + '","'], "named", ["text", '"],']),
                join(["text", "[" + kind + " "], "named", source_unit, ["text", "]: "])]

    local = ["==", "formal", 0]
    allowed = ["||", [">=", "width", 0], ["&&", local, [">", ["#", "named"], 0]]]
    head = ["?:", ["&&", graph, ["==", "formal", 1]], ["text", ""],
            ["?:", ["&&", plain, ["==", "width", 0]], ["text", ": "],
             ["?:", ["==", "width", -1048577], owned("move"), ["?:", ["<", "width", 0], owned("heap"), before]]]]
    rule("rangeHead", view_args + [["named", ["string"]], ["json", bit], ["formal", bit]], ["string"],
         ["==", "result", head], ["&&", ["&&", ["&&", alphabet, unit_limit], ["<=", ["#", "named"], 63]], allowed],
         uses=["WidthText", "ShowUnit"], width="i64")
    missing = ["?:", ["&&", ["==", "plain", 1], [">", ["#", "unit"], 0]], ["text", ",null"], ["text", ""]]
    view = ["?:", ["==", "width", 0], ["text", ""], join(["text", ",["], decimal, graph_unit, ["text", "]"])]
    tail = ["?:", ["==", "formal", 0], join(missing, graph_unit, ["text", "],"]),
            join(["text", "]"], view, ["text", "]"])]
    rule("rangeTail", view_args + [["plain", bit], ["formal", bit]], ["string"], ["==", "result", tail],
         ["&&", ["&&", alphabet, unit_limit], ["||", [">=", "width", 0], local]], uses=["ShowView", "ShowUnit"], width="i64")
    end = ["+", ["+", slot("left"), ["text", "+"]], decimal]
    test = ["+", ["+", end, ["text", "<="]], slot("right")]
    rule("emitBefore", [digits, capacity, ["left", [0, 63]], ["width", [1, 1024]], ["right", [0, 63]]],
         ["string"], ["&&", ["&&", ["==", "result", test], [">=", size, 12]], ["<=", size, 17]],
         ["&&", ["&&", alphabet, ["<", "left", "allocated"]], ["<", "right", "allocated"]],
         uses=["Tmp", "WidthText"], width="i64")

    # The first octal digit covers bits 6..7. The next two cover bits
    # 3..5 and 0..2. A fixed width prevents an adjacent octal digit
    # from joining the escape. '?' must not start a C11 trigraph.
    escaped = ["||", ["<", "c", 32], [">=", "c", 127]]
    for char in '"?\\':
        escaped = ["||", escaped, ["==", "c", ord(char)]]
    byte = ["c", [0, 255]]
    rule("literalCode", [byte], [-1, 255], ["==", "result", ["?:", escaped, "c", -1]])
    zero = ["==", "c", 0]
    octal = join(["text", "\\"], decimal_digit(["/", "c", 64]), decimal_digit(["%", ["/", "c", 8], 8]),
                 decimal_digit(["%", "c", 8]))
    rule("literalEnd", [byte, digits], ["string"],
         ["&&", ["==", "result", ["?:", zero, ["text", '"'], octal]], ["==", size, ["?:", zero, 1, 4]]],
         ["==", "digits", ["text", "01234567"]])
    rule("literalRun", [["text", ["string"]], ["first", [0, 4095]], ["end", [1, 4096]]], ["string"],
         ["&&", ["==", "result", ["span", "text", "first", "end"]], ["==", size, ["-", "end", "first"]]],
         ["&&", ["<", "first", "end"], ["<=", "end", ["#", "text"]]])
    header = join(["?:", ["==", "native", 1], ["text", "f_"], ["text", ""]], "name", ["text", "("])
    rule("callHead", [["name", ["string"]], ["native", bit]], ["string"],
         ["&&", ["==", "result", header], ["<=", size, 66]], name_limit)
    operator = ["?:", ["==", "comparison", 1], join(["text", ")"], "kind", ["text", "0)"]),
                ["?:", ["==", "kind", ["text", "?:"]], ["text", " ? "], join(["text", " "], "kind", ["text", " "])]]
    rule("operatorText", [["kind", ["string"]], ["comparison", bit]], ["string"],
         ["&&", ["==", "result", operator], ["<=", size, 5]],
         ["&&", [">", ["#", "kind"], 0], ["<=", ["#", "kind"], 2]])


def check_sites(procedures, callee, expected):
    """Compare complete statements at each direct use in declaration order."""
    from prove_runtime import require
    actual = {p["proc"]: [s[1:] for s in graph_statements(p["body"]) if callee in s[0]]
              for p in procedures if callee in p["uses"]}
    require(actual == expected, callee + ": incorrect callers or arguments")


def stream_name(prefix, name):
    return ["stream", call("put", call("cname", ["text", prefix] if isinstance(prefix, str) else prefix, name))]


def update_output(position, width, mode):
    return ["stream", call("put", call("updateOutput", DECIMAL_DIGITS, position, "writes", width, mode))]


def check_streams(procedures, bodies):
    """Pin the producer, its two direct edges and its one output boundary."""
    from prove_runtime import require
    # Every emitted identifier uses a literal prefix and one validated name.
    # Keep the order even where the same buffer is reused on both sides.
    value = at("val", "e")
    operands = {
        "procExpr": [("v_", value)] + [("b_", at("val", "b"))] * 2,
        "emitBlock": [("V v_", at("variable", "i"))] + [(x, at("val", "l")) for x in ("=CL_INDEX(b_", "b_", "v_")],
        "moduleSignature": [(["?:", "j", ["text", ",V v_"], ["text", "V v_"]], at("local", ["+", ["*", "f", 64], "j"]))],
        "moduleHeader": [("_", at("fnName", "f"))],
        "emitProcs": [("static V b_", at("bufName", "i"))],
        "boundary": [(["?:", ["==", "mode", 3], ["text", "static V w_"], ["text", "static V z_"]], at("fnName", "f"))],
    }
    require({p["proc"] for p in procedures if "cname" in p["uses"]} == operands.keys(), "incorrect C name clients")
    for p in procedures:
        if p["proc"] in operands:
            writes = [s[1:] for s in graph_statements(p["body"]) if "cname" in s[0]]
            require(writes == [stream_name(*args) for args in operands[p["proc"]]],
                    p["proc"] + ": incorrect C name fragments")
    # Declarations, definitions and incremental keys must name the same owner.
    def signature(owner, mode=0):
        return ["do", call("moduleSignature", owner, mode)]

    check_sites(procedures, "moduleSignature", {
        "emitProcs": [signature("i")], "showC": [signature("f"), signature("f", 1)], "bodyKey": [signature("f")],
        "moduleHeader": [signature("f")], "emitModule": [signature("f")], "boundary": [signature("f", 2)]})
    limit = at("pureCount")
    key = bodies["bodyKey"]
    require(len(key) == 6 and key[:2] == [["do", call("capture")], ["var", "s", at("spec", "f")]]
            and key[2][:2] == ["if", "s"] and key[2][3] == [signature("f")],
            "bodyKey: incorrect signature selection")
    raw = [">", "f", limit]
    require(bodies["showC"][0] == ["if", raw, [
        signature("f"), ["set", at("capacity"), at("scratch", "f")],
        ["stream", call("put", call("tempDeclaration", DECIMAL_DIGITS, at("capacity")))],
        ["stream", call("put", call("literalDeclaration", DECIMAL_DIGITS, at("literalCount", "f")))],
        ["do", call("emitBlock", at("body", "f"))], ["return", call("put", ["text", "}\n"])]], []],
        "showC: incorrect procedure definition")
    hits, emitted = at("codeHits"), at("emitted")
    serial = call("showC", "f", 0)
    check_sites(procedures, "showC", {"emitUnit": [["do", serial], ["return", serial]],
                                       "emitModule": [["do", call("showC", "f", 1)]]})
    require(bodies["emitUnit"] == [
        ["if", at("incremental"), [
            ["var", "group", ["+", 3, raw]], ["var", "name", at("fnName", "f")],
            ["do", call("bodyKey", "f")],
            ["if", call("cacheGet", "group", "name", 0), [["set", hits, ["+", hits, 1]]], [
                ["do", call("warn", ["text", "emit "])], ["do", call("warn", "name")],
                ["do", call("warn", ["text", "\n"])], ["do", call("capture")], ["do", serial]]],
            ["set", emitted, ["+", emitted, 1]], ["return", call("cachePut", "group", "name", 0, 0)]], []],
        ["return", serial]], "emitUnit: incorrect definition selection or cache group")
    pending = ["<", "i", at("nf")]
    advance = ["set", "i", ["+", "i", 1]]
    require(bodies["emitProcs"][9:12] == [
        ["while", pending, [advance, signature("i"), ["do", call("put", ["text", ";\n"])]]],
        ["set", "i", limit], ["while", pending, [advance, ["do", call("emitUnit", "i")]]]],
        "emitProcs: inconsistent declaration and definition ranges")
    require(bodies["emitProcs"][12:] == [
        ["stream", call("put", call("runtimeEntry", at("fnName", "entry")))], ["return", 0]],
        "emitProcs: incorrect entry call")
    width = at("extent", parameter_row("p"))
    as_text = ["==", at("paramUnit", "p"), ["text", "$string"]]
    key_field = ["stream", call("put", call("layoutKey", DECIMAL_DIGITS, width, as_text, at("updateCount", "p"), 0))]
    module_field = ["stream", call("put", call("layoutKey", DECIMAL_DIGITS, width, as_text, 0, 1))]
    bound = call("sliceBoundText", at("val", "e"), at("val", "y"), DECIMAL_DIGITS)
    check_sites(procedures, "sliceBoundText", {"procExpr": [["stream", call("put", bound)]]})
    check_sites(procedures, "layoutKey", {"bodyKey": [key_field], "moduleHeader": [module_field]})
    check_sites(procedures, "showView", {})
    check_sites(procedures, "emitWaves", {"showC": [["do", call("emitWaves", "f", 1)]],
                                         "context": [["do", call("emitWaves", "f", 0)]]})
    # Both encodings must follow all formal slots in declaration order.
    parameter = at("local", ["+", ["*", "f", 64], "j"])
    next_param = ["set", "j", ["+", "j", 1]]
    params = ["<", "j", at("arity", "f")]
    header = bodies["moduleHeader"]
    check_sites(procedures, "updateOutput", {
        "moduleHeader": [update_output(0, 0, 0), update_output("j", 0, 1)],
        "emitModule": [update_output("i", width, ["+", "cmd", 2])]})
    writable = at("updateCount", ["+", ["*", "s", 8], "j"])
    position = ["if", writable, [["do", call("num", "j")], ["do", call("put", ["text", "_"])]], []]
    remaining = ["<", "j", "args"]
    require(header[:13] == [
        ["var", "s", at("spec", "f")], ["var", "writes", at("writeCount", "s")], ["var", "args", at("arity", "f")],
        ["var", "j", 0], ["do", call("capture")], update_output(0, 0, 0),
        ["if", "writes", [["while", remaining, [position, next_param]]], []],
        ["if", ["==", at("outUnit", "s"), ["text", "$string"]], [["do", call("put", ["text", "t_"])]], []],
        ["do", call("num", "args")], ["set", "j", 0], ["while", remaining, [
            ["var", "p", ["+", ["*", "s", 8], "j"]], module_field, next_param]],
        stream_name("_", at("fnName", "f")), ["var", "layoutName", call("finish")]], "moduleHeader: incorrect parameter layout")
    require(key[2][2][1:] == [
        ["do", call("num", at("exempt", "f"))], ["var", "j", 0],
        ["while", params, [["do", call("quote", parameter)],
                           ["var", "p", ["+", ["*", "s", 8], "j"]], key_field, next_param]]],
        "bodyKey: incorrect parameter identity or array width")
    base = ["*", "f", 32]
    nodes = [["var", "j", 0], ["while", ["<", "j", at("nodeCount", "f")], [
        ["var", "n", at("order", ["+", base, "j"])], ["do", call("put", ["text", "|"])],
        ["do", call("num", ["-", "n", base])], ["do", call("quote", at("nodeName", "n"))],
        ["do", call("showExpr", at("nodeExpr", "n"), 0)], next_param]]]
    require(key[3] == ["var", "i", at("body", "f")] and key[4][:2] == ["if", "i"]
            and key[4][2][:1] == [["do", call("showBlock", "i", 2, 0)]]
            and key[4][3] == nodes and key[5] == ["return", 0], "bodyKey: incorrect block or node projection")
    kind = ["==", "k", ["text", "stream"]]
    root = at("rhs", "i")
    inner = at("child", ["*", "root", 8])
    op = ["text", "call"]
    sink = ["text", "put"]
    bad = ["!=", at("op", "root"), op]
    for check in (["!=", at("val", "root"), sink], ["!=", at("count", "root"), 1],
                  ["!=", at("op", inner), op]):
        bad = ["||", bad, check]
    spec = at("spec", "g")
    loc = at("loc", "root")
    valid = call("streamTarget", "g", at("pureCount"), at("exempt", "g"), at("multiResult", spec),
                 ["==", at("outUnit", spec), ["text", "$string"]])
    require(bodies["checkBlock"][1][2][6:10] == [
        ["var", "root", root], ["if", kind, [
            ["if", bad, [["do", call("issue", at("stLine", "i"), ["text", "stream-output"],
                                     ["text", "expected put(call)"])]], []],
            ["do", call("has", at("deps", "i"), sink, loc, 1, 0)],
            ["do", call("has", at("uses", "f"), sink, loc, 1, 1)],
            ["set", "root", inner], ["var", "g", at("fnIndex", at("val", "root"))],
            ["if", ["!", valid], [["do", call("issue", loc, ["text", "stream-result"], at("val", "root"))]], []],
            ["set", at("slot", "root"), 1]], []],
        ["var", "words", call("checkProcExpr", "root", "f", "n", at("deps", "i"), 0)],
        ["set", at("writeRoot"), 0]], "checkBlock: incorrect stream binding")
    mask = at("boundaryUse", "g")
    require(bodies["emitProcs"][7:9] == [["set", "i", 0], ["while", ["<", "i", limit], [
        ["var", "g", at("schedule", "i")], ["do", call("emitUnit", "g")],
        ["if", ["%", mask, 2], [["do", call("emitModule", "g", 3)]], []],
        ["if", ["/", mask, 2], [["do", call("emitModule", "g", 4)]], []], advance]]],
        "emitProcs: incorrect writer selection")
    emit = ["do", call("procExpr", ["?:", kind, at("child", ["*", root, 8]), root],
                       ["&&", "l", ["==", at("op", "l"), ["text", "at"]]])]
    require(bodies["emitBlock"][1][2][2][3][-3] == emit, "emitBlock: incorrect stream root")
    for key, users in (("boundaryUse", {"checkProcExpr", "emitProcs"}), ("streamTarget", {"checkBlock"}),
                       ("boundary", {"emitModule"})):
        require({p["proc"] for p in procedures if key in p["uses"]} == users, key + ": wrong stream clients")


def entry_route():
    raw = [">", "f", at("pureCount")]
    emit = ["?:", ["&&", ["==", "mode", 8], raw], call("emitProcs", "f"), call("emitModule", "f", ["-", "mode", 9])]
    invalid = call("issue", 1, ["text", "emit-c"], ["text", "compile procedures with the runtime"])
    return ["?:", [">=", "mode", 8], emit, ["?:", raw, invalid, call("runPure", "f", "argc")]]


def check_command_routes(main):
    """Keep the three verified decisions attached to the actual argv and exits."""
    from prove_runtime import require

    def eq(value, word):
        return ["==", value, ["text", word] if isinstance(word, str) else word]

    def when(test, *body):
        return ["if", test, list(body), []]

    def done(name, *args):
        return ["set", "status", call(name, *args)]

    def warn(text):
        return ["do", call("warn", ["text", text])]

    flag = call("arg", ["-", "argc", 2])
    last = call("arg", ["-", "argc", 1])
    end_run = ["&&", eq("command", "run"), eq("last", "--")]
    suffix = call("optionMode", "argc", ["?:", [">", call("len", "flag"), 4096], ["text", ""], "flag"],
                  end_run, eq("last", "--strict"), "last", "preview", "cliFlags")
    loop = ["while", ["&&", [">", "option", 0], [">", "argc", 3]], [
        ["var", "last", last], ["var", "flag", flag], ["set", "option", suffix],
        when(eq("option", -2), ["return", 2]),
        when([">", "option", 0], ["set", at("cliFlags", ["-", "option", 1]), "last"]),
        ["set", "argc", ["-", ["-", "argc", [">", "option", 1]], ["!=", "option", 0]]]]]
    cache = at("cliFlags", 1)
    linked = ["&&", ["&&", eq("command", "context"), [">", "argc", 3]], eq(last, "--links")]
    long_name = ["&&", ["!=", "argc", 3], [">", call("len", "command"), 4096]]
    command = call("commandMode", ["?:", long_name, ["text", ""], "command"], "argc", "links")
    # A short invocation must exit without loading the project or starting a query.
    usage = main[4][2]
    require(main[3] == ["var", "argc", call("nargs")] and len(usage) == 2
            and main[4] == when(["<", "argc", 3], usage[0], ["return", 2])
            and usage[0][0] == "do" and usage[0][1][:2] == ["call", "warn"]
            and len(usage[0][1]) == 3 and usage[0][1][2][:1] == ["text"], "main: incorrect usage exit")
    require(main[7:15] == [
                ["var", "option", 1], loop,
                when(cache, ["set", at("incremental"), call("cacheOpen", cache)],
                     when(["!", at("incremental")], warn("cache unavailable, full compilation\n"))),
                ["var", "links", linked], ["set", "argc", ["-", "argc", "links"]],
                ["var", "mode", command], when(["<", "mode", 0], ["return", 2]),
                ["set", at("diagnostics"), eq("mode", 5)]], "main: incorrect command or suffix selection")

    context = eq("mode", 6)
    whole, target = ["text", "--locals"], call("arg", 4)
    query = call("contextMode", "argc", "links", "ownerId", ["?:", eq("argc", 5), target, 0],
                 whole, ["text", "--links"])
    header = ["?:", "links", ["text", '{"version":2,"functions":['], ["text", '{"version":1,"functions":[']]
    batch = [["do", call("put", header)], ["var", "i", 1],
             ["while", ["<=", "i", at("nf")], [
                 when([">", "i", 1], ["do", call("put", ["text", ","])]),
                 ["do", call("localGraph", "i", whole, "links")], ["set", "i", ["+", "i", 1]]]],
             done("put", ["text", "]}\n"])]
    newline = done("put", ["text", "\n"])
    unknown = ["?:", context, ["text", "unknown-symbol"], ["text", "unknown-entry"]]
    single = [["do", call("localGraph", "f", ["?:", eq("argc", 5), target, whole], "links")], newline]
    named = [["var", "f", at("fnIndex", "ownerId")], when(["!", "f"], ["do", call("issue", 1, unknown, "ownerId")]),
             ["if", context, single, [["set", "status", entry_route()]]]]
    entries = [["var", "ownerId", call("arg", 3)], ["var", "query", ["?:", context, query, 3]],
               when(["<", "query", 0], ["return", 2]),
               ["if", ["!", "query"], [done("context", "ownerId")], [["if", eq("query", 2), batch, named]]]]
    reports = [["if", eq("mode", 4), [["do", call("contracts")]], [["do", call("reportProcs", "mode")]]],
               when([">=", "mode", 3], newline)]
    notice = when(["&&", "seq", ["!=", "mode", 2]], warn("unverified procedures: "),
                  ["do", call("warnNum", ["-", at("nf"), at("pureCount")])], warn("\n"))
    require(main[17:20] == [
        when("preview", warn("candidate only: project baselines not compared\n")), ["var", "status", 0],
        ["if", at("diagnostics"), [done("showEffects", -1)], [notice, ["if", ["<", "mode", 5], reports, entries]]]],
        "main: incorrect report, context or executable route")

    # Status is written by exactly one command. A failed run (including a
    # wrong argument count) never commits the just-checked proof records.
    saved = ["?:", eq("saved", 2), ["text", " cache=unchanged\n"],
             ["?:", "saved", ["text", " cache=updated\n"], ["text", " cache=not-saved\n"]]]
    stats = []
    for label, value in (("incremental verified=", ["-", at("pureCount"), at("proofHits")]),
                         (" proof_hits=", at("proofHits")), (" emitted=", ["-", at("emitted"), at("codeHits")]),
                         (" code_hits=", at("codeHits"))):
        stats.extend([warn(label), ["do", call("warnNum", value)]])
    require(main[20:] == [
        when(["&&", ["!", "status"], at("incremental")], ["var", "saved", call("cacheCommit")],
             *stats, ["do", call("warn", saved)]), ["return", "status"]], "main: incorrect cache publication")


def check_edge_output(record):
    """Source/graph get the first edge. Only effects project it to call names."""
    from prove_runtime import require

    def bracket(left, right):
        return ["do", call("put", ["?:", "plain", ["text", left], ["text", right]])]

    edge = at("edge", "d")
    name = ["?:", "s", at("fnName", at("impl", at("seen", "d"))), edge]
    visible = ["||", ["||", "plain", "s"], ["!", at("bufIndex", edge)]]
    label = ["stream", call("put", call("argumentLabel", name, "found", 0, ["!=", "mode", 0]))]
    require(record[:3] == [["var", "d", "f"], ["var", "s", 0], ["var", "plain", ["<", "mode", 2]]]
            and len(record) == 9 and record[3][:2] == ["if", ["!", "plain"]] and record[3][3] == []
            and record[4:] == [
                bracket("[", ',"calls":['), ["var", "found", 0],
                ["while", edge, [["if", visible, [label, ["set", "found", 1]], []], ["set", "d", ["+", "d", 1]]]],
                bracket("]", "]}"), ["return", ["?:", ["==", "mode", 3], call("showEffects", "f"), 0]]],
            "effectRecord: wrong dependency order or separator")


def check_reports(procedures, bodies):
    """The shared schedule emits buffers before effects and between graph sections."""
    from prove_runtime import require

    def output(value):
        return ["do", call("put", ["text", value] if isinstance(value, str) else value)]

    def stream(name, *args):
        return ["stream", call("put", call(name, *args))]

    def when(test, *ops):
        return ["if", test, list(ops), []]

    def step(name):
        return ["set", name, ["+", name, 1]]

    check_command_routes(bodies["main"])
    require([p["args"] for p in procedures if p["proc"] == "reportProcs"] == [["mode"]],
            "reportProcs: incorrect arguments")
    graph, checking, effects = (["==", "mode", i] for i in (1, 2, 3))
    spec = at("spec", "f")
    check = [stream("reportHead", at("fnName", "f"), at("contract", "f"), at("exempt", "f"), at("multiResult", spec)),
             stream("reportPaths", DECIMAL_DIGITS, at("paths", "f"), at("split", "f"))]
    render = [stream("reportSeparator", "mode", "i", "n", "raw"),
              ["if", effects, [["do", call("effectRecord", "f", 2)]], [["do", call("showSource", "f", "mode")]]]]
    buffers = ["while", ["<=", "b", at("nb")], [
        stream("bufferLabel", at("bufName", "b"), "b", ["%", "mode", 2]), ["do", call("num", at("size", "b"))],
        output(["?:", "mode", ["text", "]"], ["text", "];\n"]]), step("b")]]

    require([p["args"] for p in procedures if p["proc"] == "effectRecord"] == [["f", "mode"]],
            "effectRecord: incorrect arguments")
    check_edge_output(bodies["effectRecord"])
    require(bodies["reportProcs"] == [
        ["var", "n", at("pureCount")], ["var", "raw", ["-", at("nf"), "n"]],
        stream("reportOpening", "mode", "raw"), ["var", "i", 0],
        ["while", ["<", "i", ["?:", checking, "n", at("nf")]], [
            when(["==", "i", ["?:", effects, 0, "n"]], when(graph, output('],"buffers":[')), ["var", "b", 1], buffers),
            ["var", "f", call("reportIndex", "i", "n", at("schedule", "i"))],
            ["if", checking, check, render], step("i")]],
        stream("rawSummary", DECIMAL_DIGITS, "raw", at("nb"), "mode"), ["return", 0]],
        "reportProcs: incorrect report output")

    # Graph keys contain imports, interface keys exclude them. Both end
    # immediately after the postcondition when requested without a body.
    check_sites(procedures, "showSource", {
        "reportProcs": [["do", call("showSource", "f", "mode")]],
        "context": [["do", call("showSource", "f", 1)]],
        "describe": [["do", call("showSource", "f", 3)]],
        "contracts": [["do", call("showSource", at("byName", "i"), 2)]],
        "reuseProof": [["do", call("showSource", "f", mode)] for mode in (3, 4)]})

    # Only the left run is copied. While left < width, right - i == width - left
    # keeps the write strictly below unread right entries. The terminal suffix
    # needs no copy. No other procedure may alter the sorted index between uses.
    require({p["proc"] for p in procedures if {"byName", "mergedNames"}.intersection(p["uses"])} == {"contracts"},
            "contracts: shared sort storage")
    count = at("pureCount")
    row, left, right = at("byName", "i"), at("mergedNames", "left"), at("byName", "right")
    prefer = ["||", ["==", "right", "stop"], call("precedes", at("fnName", left), at("fnName", right))]
    merge = [["var", "mid", ["+", "i", "width"]], ["var", "stop", call("min", ["+", "mid", "width"], ["+", count, 1])],
             ["var", "right", "i"], ["while", ["<", "right", "mid"], [
                 ["set", at("mergedNames", ["-", "right", "i"]), right], step("right")]],
             ["var", "left", 0], ["while", ["<", "left", "width"], [
                 ["if", prefer, [["set", row, left], step("left")], [["set", row, right], step("right")]], step("i")]],
             ["set", "i", "stop"]]
    require(bodies["contracts"] == [
        ["var", "i", 1], when(["!", at("byName", 1)],
            ["while", ["<=", "i", count], [["set", row, "i"], step("i")]], ["var", "width", 1],
            ["while", ["<", "width", count], [["set", "i", 1], ["while", ["<=", ["+", "i", "width"], count], merge],
                                              ["set", "width", ["*", "width", 2]]]]),
        output('{"version":1,"contracts":['), ["set", "i", 0], ["while", ["<", "i", count], [
            when("i", output(",")), step("i"), ["do", call("showSource", row, 2)]]],
        ["return", call("put", ["text", "]}"])]], "contracts: incorrect sorted contract order")

    def spelling(graph, source):
        return ["?:", "json", ["text", graph], ["text", source]]

    def bounds(low, high, unit):
        return [stream_number(low, "json"), output(spelling(",", "..")),
                stream_number(high, "json"), stream("showUnit", unit, "json")]

    # link publishes all three fields of each formal in its declaration row.
    # Only locals have a typed[] entry or a named length.
    text = ["text", "$string"]
    as_text = ["?:", "json", ["?:", "p", ["text", '"string"]]'], ["text", '[0,"string"],']], ["text", ": string"]]
    view = (DECIMAL_DIGITS, at("extent", "i"), at("indexUnit", "i"))
    formal = ["!=", "p", 0]
    require([p["args"] for p in procedures if p["proc"] == "showRange"] == [["i", "json"]]
            and bodies["showRange"] == [
                ["var", "p", call("formalPosition", "i")],
                when(["&&", ["!", "p"], ["!", at("typed", "i")]], ["return", 0]),
                ["var", "u", at("varUnit", "i")],
                when(["==", "u", text], ["return", call("put", as_text)]),
                stream("rangeHead", *view, at("lengthName", "i"), "json", formal),
                *bounds(at("varLo", "i"), at("varHi", "i"), "u"),
                when("json", stream("rangeTail", *view, ["==", "u", 0], formal)),
                ["return", 0]], "showRange: inconsistent declaration row or range")

    name, rule, skip = at("fnName", "f"), at("intentName", "s"), at("exempt", "f")
    contract_uses = ["do", call("effectRecord", at("uses", "s"), 1)]
    inputs = ["<", "j", at("arity", "f")]
    parameters = at("local", ["+", ["*", "f", 64], "j"])
    position = ["+", ["*", "s", 8], "j"]
    result_unit = at("outUnit", "s")
    def quoted(value):
        return ["do", call("quote", value)]

    arguments = ["while", inputs, [
        when("j", output(",")), quoted(at("parameter", position)), output(":"),
        ["if", ["==", at("paramUnit", position), text], [quoted(["text", ""])], [stream_number(at("low", "j"), 1)]],
        step("j")]]
    witness = when(["==", "code", ["text", "postcondition"]], output(',"counterexample":{'),
                   ["var", "j", 0], arguments, output("}"))
    require(bodies["diagnosticError"][6:] == [
        ["var", "f", at("currentFn")],
        when("f", output(',"function":'), quoted(name), ["var", "s", at("spec", "f")],
             when("s", output(',"intent":'), quoted(rule), witness)),
        ["return", call("put", ["text", "}\n"])]], "diagnosticError: inconsistent contract or counterexample")
    require([p["args"] for p in procedures if p["proc"] == "showContract"] == [["f", "s", "json", "includeUses"]]
            and bodies["showContract"] == [
                ["if", "s", [stream("contractHead", name, rule, at("wide", "s"), skip, "json"),
                    when("json", when("includeUses", output(',"uses":'), contract_uses), output(',"inputs":['))],
                    [stream("rawHead", name, "json")]],
                ["var", "j", 0], ["while", inputs, [
                    stream("argumentLabel", parameters, "j", ["!=", "s", 0], "json"),
                    when("s", ["do", call("showRange", parameter_row(position), "json")]),
                    step("j")]],
                when(["!", "s"], output(spelling('],"uses":', ") uses ")), ["do", call("effectRecord", at("uses", "f"), "json")],
                     ["return", 0]),
                output(spelling('],"output":[', ") -> ")),
                ["if", ["==", result_unit, text], [output(spelling('"string"', "string"))],
                 bounds(at("outLo", "s"), at("outHi", "s"), result_unit)],
                ["return", 0]], "showContract: inconsistent input, output or arithmetic mode")

    walk = bodies["showSource"]
    body = at("body", "f")
    count = at("nodeCount", "f")
    nodes = [["var", "j", 0], ["while", ["<", "j", count], [
        ["var", "n", at("order", ["+", ["*", "f", 32], "j"])],
        stream("nodeHead", at("nodeName", "n"), at("declaredUnit", "n"), "j", count, "json"),
        ["do", call("effectRecord", at("nodeDeps", "n"), "json")], output(spelling(',"expr":', " = ")),
        ["do", call("showExpr", at("nodeExpr", "n"), "json")], output(spelling("}", ";\n")), step("j")]],
        when("json", output("]"))]
    split = at("split", "f")
    pre, multiple = at("pre", "s"), at("multiResult", "s")
    interface = [when(["!", "json"], output(" {\n    uses "), ["do", call("effectRecord", at("uses", "s"), 0)]),
             stream("requiresHead", "json", ["!=", pre, 0]), when(pre, ["do", call("showExpr", pre, "json")]),
             ["var", "n", at("updateSize", "s")], ["var", "j", 0], ["while", ["<", "j", "n"], [
                 ["var", "u", ["+", ["*", "s", 16], "j"]],
                 stream("updateHeader", at("parameter", at("updateParam", "u")), "j", "n", "json"),
                 ["do", call("showExpr", at("updateIndex", "u"), "json")], output(spelling(",", "] = ")),
                 ["do", call("showExpr", at("updateValue", "u"), "json")], step("j")]],
             stream("outcomeHead", "json", "n", multiple), ["do", call("showExpr", at("post", "s"), "json")],
             when([">=", "mode", 2], ["return", call("put", ["text", "}"])])]
    header = ["do", call("showContract", "f", "s", "json", ["!=", "mode", 3])]
    end = ["?:", "json", ["text", "}"], ["?:", "s", ["text", "}\n\n"], ["text", "}\n"]]]
    require([p["args"] for p in procedures if p["proc"] == "showSource"] == [["f", "mode"]]
            and walk == [["var", "json", ["!=", "mode", 0]], ["var", "s", spec],
                ["if", ["&&", "s", ["==", "mode", 4]], [contract_uses], [header, when("s", *interface)]],
                stream("implementationHead", name, rule, skip, ["!=", body, 0], "json", "s"),
                ["if", body, [["do", call("showBlock", body, "json", 0)]], nodes],
                when(split, stream("splitHead", split, "json"), stream_number(at("cut", "f"), "json"),
                     output(spelling("]", "; }\n"))),
                ["return", call("put", end)]], "showSource: inconsistent graph or source traversal")


def check_format_output(procedures):
    """Match each unverified write with the exact formatter inputs and order."""
    from prove_runtime import require
    bodies = {p["proc"]: operations(p["body"]) for p in procedures if p["proc"] in FORMAT_PROCEDURES}
    require(bodies.keys() == set(FORMAT_PROCEDURES), "missing formatter caller")
    check_streams(procedures, bodies)
    check_reports(procedures, bodies)
    for name, owners in (("argType", {"moduleHeader"}), ("signatureHead", {"moduleSignature"}),
                         ("moduleArgument", {"moduleSignature"}), ("implementationHead", {"showSource"}),
                         ("textInput", {"boundary"}), ("numberInput", {"boundary"}), ("boundOperator", {"boundary"}),
                         ("runtimeEntry", {"emitProcs"}), ("resultDeclaration", {"emitModule"}), ("entryCall", {"emitModule"}),
                         ("nodeHead", {"showSource"}), ("splitHead", {"showSource"}),
                         ("showContract", {"showSource"}), ("contractHead", {"showContract"}),
                         ("argumentLabel", {"showContract", "effectRecord"}), ("effectHead", {"effectRecord"}),
                         ("rawHead", {"showContract"}),
                         *((name, {"reportProcs"}) for name in ("reportOpening", "reportIndex", "bufferLabel",
                                                               "reportHead", "reportPaths", "reportSeparator", "rawSummary")),
                         ("showRange", {"showBlock", "showContract"}), ("showUnit", {"showRange", "showContract"}),
                         ("formalPosition", {"showRange", "bindWriteCall"}), ("rangeHead", {"showRange"}), ("rangeTail", {"showRange"}),
                         ("requiresHead", {"showSource"}), ("updateHeader", {"showSource"}), ("outcomeHead", {"showSource"}),
                         ("statementHead", {"showBlock"}), ("proofHead", {"showBlock"}),
                         ("indent", {"showBlock"}), ("groupHead", {"showBlock"}),
                         ("literalCode", {"showExpr"}), ("literalEnd", {"showExpr"}),
                         ("literalRun", {"showExpr"}), ("callHead", {"showExpr"}), ("operatorText", {"showExpr"})):
        require({p["proc"] for p in procedures if name in p["uses"]} == owners, name + ": incorrect callers")

    def guard(test, *body):
        return ["if", test, list(body), []]

    def put(value):
        return ["do", call("put", value)]

    def num(value):
        return ["do", call("num", value)]

    # The opening span is one level deeper than the closing span.
    # The JSON path never takes a slice of the single '[' byte.
    limit = guard([">", "depth", 48], ["do", call("error", ["text", "limit"])])
    require(bodies["graphBlock"][0] == limit, "wrong block depth")
    block = bodies["showBlock"]
    lead = call("part", ["text", " " * 73], 0, call("indent", ["+", "d", 1]))
    close = put(call("part", "lead", 0, call("indent", "d")))
    require(block[0] == ["var", "lead", ["?:", "json", ["text", "["], lead]]
            and block[3][2][0] == put("lead") and block[-4:-1] == [
                guard("json", ["return", call("put", ["text", "]"])]), guard(["!", "d"], ["return", 0]), close],
            "showBlock: wrong indentation")

    # One expression and one traversal for source, graph and body keys.
    # The body key's mode 2 must never reach showExpr (where 2 means C).
    def kind(word):
        return ["==", "k", ["text", word]]

    def nested(arm):
        return ["do", call("showBlock", at(arm, "i"), "json", ["+", "d", 1])]

    def stream(name, *args):
        return ["stream", call("put", call(name, *args))]

    # Only assignments populate lhs. Both formats share a fresh index
    # before storing the left operand, which must have a name.
    left, right = at("lhs", "i"), at("rhs", "i")
    writers = [(p["proc"], s[2], s[3]) for p in procedures for s in graph_statements(p["body"])
               if s[1] == "set" and isinstance(s[2], list) and s[2][:2] == ["at", "lhs"]]
    require(writers == [("procBlock", left, "first")], "unexpected assignment operand writer")
    branches = [s for s in bodies["procBlock"] if s[:2] == ["if", kind("set")]]
    valid = ["&&", ["!=", at("op", "first"), ["text", "id"]], ["!=", at("op", "first"), ["text", "at"]]]
    require(branches == [guard(kind("set"), guard("json", ["set", "first", call("graphExpr", "json")]),
                               guard(valid, ["do", call("error", ["text", "assignment"])]),
                               ["set", left, "first"], guard("json", ["do", call("need", ["text", ","])]))],
            "procBlock: missing assignment validation")

    items = block[3][2]
    name = at("val", ["?:", kind("do"), right, left])
    as_graph = ["==", "json", 1]
    comma = ["text", ","]
    normal = [["do", call("showRange", "i", "json")], guard(["!", "json"], put(["text", " = "]))]
    require(items[1:8] == [
        guard(["!=", "json", 2], ["do", call("effectRecord", at("deps", "i"), "json")]),
        ["var", "k", at("action", "i")], ["var", "branch", ["||", kind("if"), kind("while")]],
        ["var", "grouped", call("groupHead", name)],
        stream("statementHead", "k", at("variable", "i"), "json", "grouped"),
        guard(kind("var"), ["if", ["==", "json", 2], [num(at("extent", "i")), put(comma)], normal]),
        guard(left, ["do", call("showExpr", left, as_graph)],
              put(["?:", "json", comma, ["?:", "grouped", ["text", ") = "], ["text", " = "]]]))],
        "showBlock: incorrect statement header")

    def clause(field):
        return ["?:", "j", at("rank" + field, "i"), at("inv" + field, "i")]

    proof = guard(["&&", ["!=", "json", 2], at("invExpr", "i")],
                  ["var", "j", 0], ["while", ["<", "j", 2], [
                      stream("proofHead", "json", "j"),
                      ["do", call("effectRecord", clause("Deps"), "json")],
                      put(["?:", "json", comma, ["text", " "]]),
                      ["do", call("showExpr", clause("Expr"), "json")], ["set", "j", ["+", "j", 1]]]],
                  put(["?:", "json", ["text", "],"], ["text", "; "]]))
    separator = ["?:", "json", comma, ["text", ") "]]
    other = guard(["?:", "json", kind("if"), at("no", "i")],
                  put(["?:", "json", comma, ["text", " else "]]), nested("no"))
    closing = ["?:", ["&&", kind("do"), "grouped"], ["text", ");\n"], ["text", ";\n"]]
    require(items[8:-2] == [
        ["do", call("showExpr", right, as_graph)], guard("branch", put(separator), proof, nested("yes"), other),
        put(["?:", "json", ["text", "]"], ["?:", "branch", ["text", "\n"], closing]])],
        "showBlock: incorrect expression, proof or branch")

    # At loop entry start..i contains only direct bytes. At i == len,
    # byte returns zero, flushing the last span and emitting the closing
    # quote. start can then be 4097 but cannot reach another slice.
    expr = bodies["showExpr"]
    quote = ["text", '"']
    flush = guard([">=", "code", 0],
                  guard(["<", "start", "i"], stream("literalRun", "v", "start", "i")),
                  stream("literalEnd", "code", ["text", "01234567"]), ["set", "start", ["+", "i", 1]])
    require(expr[8:9] == [guard(["==", "k", ["text", "text"]],
        guard(["!", "mode"], ["return", call("quote", "v")]), put(quote), ["var", "start", 0], ["var", "i", 0],
        ["while", ["<=", "i", call("len", "v")], [
            ["var", "code", call("literalCode", call("byte", "v", "i"))], flush, ["set", "i", ["+", "i", 1]]]],
        ["return", 0])], "showExpr: incorrect C literal output")

    width = at("count", "e")
    unary = ["?:", ["==", "k", ["text", "neg"]], ["text", "-("], ["text", "!("]]
    third = at("child", ["+", ["*", "e", 8], 2])
    require(expr[14:] == [
        put(["?:", ["==", width, 1], unary, ["text", "("]]), ["do", call("showExpr", "x", "mode")],
        guard([">=", width, 2], stream("operatorText", "k", 0), ["do", call("showExpr", "y", "mode")]),
        guard(["==", width, 3], put(["text", " : "]), ["do", call("showExpr", third, "mode")]),
        ["return", call("put", ["text", ")"])]], "showExpr: incorrect operator output")

    def parameters(*body, count="args"):
        return ["while", ["<", "j", count], [*body, ["set", "j", ["+", "j", 1]]]]

    def index(s):
        return ["+", ["*", s, 8], "j"]

    def extent(s):
        return at("extent", parameter_row(index(s)))

    tag = ["stream", call("put", call("argType", at("fnName", "f"), "j", DECIMAL_DIGITS))]
    heading = call("signatureHead", at("fnName", "f"), at("arity", "f"), ["!=", "s", 0])
    argument = call("moduleArgument", DECIMAL_DIGITS, at("fnName", "f"), "j", at("extent", parameter_row("p")),
                    ["==", at("paramUnit", "p"), ["text", "$string"]], at("updateCount", "p"), "mode")
    raw_arg = stream_name(["?:", "j", ["text", ",V v_"], ["text", "V v_"]], at("local", ["+", ["*", "f", 64], "j"]))
    require(bodies["moduleSignature"] == [
        ["var", "s", at("spec", "f")], guard(["!", "mode"], ["stream", call("put", heading)]),
        ["var", "j", 0], parameters(
            ["if", "s", [["var", "p", index("s")], ["stream", call("put", argument)]], [raw_arg]], count=at("arity", "f")),
        ["return", call("put", ["text", ")"])]], "moduleSignature: incorrect parameter type")
    header = bodies["moduleHeader"]
    require(header[26:28] == [["set", "j", 0], parameters(
        ["var", "width", extent("s")], guard("width", put(["text", "\n"]), tag,
            put(["text", " { long long data["]), num("width"), put(["text", "]; };"])))]
        and header[31:33] == [["set", "j", 0], parameters(guard(at("updateCount", index("s")),
            put(["text", " "]), tag, update_output("j", 0, 1)))], "moduleHeader: incorrect array type")


UNIT_FUNCTIONS = ("storeBounds", "widthBase", "relativeSpan", "acrossJoin", "spanOrdered", "joinedPart", "factorSign", "spanPosition", "emitSpan", "spanFits", "spanText", "emitJoin", "joinText", "assembleText", "joinedSize", "joinedSide", "prefixOrder", "textPresence", "textConsequence", "choosePrefix", "precedes", "strictSide", "textBytes", "literalId", "textRank", "textEndpoint", "printableOffset", "stringRule", "concreteUnit", "unitRule", "addPower", "factorCopies", "countFactors", "factorPiece")
FACTOR_STEPS = ("beginFactor", "scanFactor", "insertFactor")
UNIT_PROCEDURES = ("emitProcs", "applyValue", "showExpr", "emitModule", "unitPair", "measure", "measureBlock", "checkUnits", "bindUpdate", "resolve",
                   "canonicalUnit", "dimension", "bounds", "readParams", "readRange", "parseFactors", "bindFlow", "bindName")


def join_source(spec, module):
    """Decode the exact output choice and check both C copy loops independently."""
    from prove_runtime import require
    from prove_strings import prove_join

    post = spec.get("ensures")
    require(isinstance(post, list) and len(post) == 3 and post[:2] == ["==", "result"],
            "emitJoin: missing exact output")
    select = post[2]
    require(isinstance(select, list) and len(select) == 4 and
            select[:3] == ["?:", ["==", "needed", 0], ["text", ""]], "emitJoin: disabled output")
    variants = select[3]
    require(isinstance(variants, list) and len(variants) == 4
            and variants[:2] == ["?:", ["==", "module", 1]], "emitJoin: wrong output selection")
    value = variants[2 if module else 3]
    require(isinstance(value, list) and len(value) == 2 and value[0] == "text"
            and isinstance(value[1], str), "emitJoin: missing helper text")
    prove_join(value[1], module)
    return value[1]


def span_source(spec):
    from prove_runtime import require
    from prove_strings import prove_span
    post = spec.get("ensures")
    require(isinstance(post, list) and len(post) == 3 and post[:2] == ["==", "result"],
            "emitSpan: missing exact output")
    choice = post[2]
    require(isinstance(choice, list) and len(choice) == 4 and choice[:2] == ["?:", ["==", "needed", 1]]
            and choice[3] == ["text", ""] and isinstance(choice[2], list) and len(choice[2]) == 2
            and choice[2][0] == "text" and isinstance(choice[2][1], str), "emitSpan: incorrect selection")
    prove_span(choice[2][1])
    return choice[2][1]


def check_factor_steps(functions):
    """Check the complete state transitions of a unit scan and one sorted insertion."""
    from functools import reduce
    from prove_runtime import require

    def both(*terms):
        return reduce(lambda a, b: ["&&", a, b], terms)

    rule = contract_rule(functions, FACTOR_STEPS, "unit factor")
    scan = ["scan", [-32, 4096], [6]]
    rows, width, pos, used, change = (at("scan", i) for i in (0, 2, 3, 4, 5))
    # A fresh input resets all fields except the row count. A continuation
    # consumes the separator only when one exists, including a malformed byte.
    continuing = ["==", "scaleBy", 0]
    end = ["==", "mark", 0]
    start = ["?:", continuing, ["+", pos, ["?:", end, 0, 1]], ["?:", ["==", "mark", "scaleBy"], 0, 2]]
    rule("beginFactor", [scan, ["scaleBy", [-1, 1]], ["mark", [-1, 2]]], [-1, 2], "mark",
         pre=["||", ["!=", "scaleBy", 0], both([">=", pos, 0], ["||", ["<", pos, 4096], end])],
         writes=[["scan", i, value] for i, value in enumerate(
             (start, 0, start, ["?:", continuing, used, 0], "mark"), 1)])
    # NameStep advances on a positive signal. At a stop, an invalid
    # first byte outranks the per-input limit. Only -1 finishes a name.
    advance = [">", "signal", 0]
    done = both(["==", "signal", -1], ["<", used, 16])
    excess = ["||", ["==", "signal", -3], [">=", used, 16]]
    rule("scanFactor", [scan, ["signal", [-3, 63]]], [-3, 1],
         ["?:", ["==", "signal", -2], -2, ["?:", advance, 0, ["?:", excess, -3, 1]]],
         pre=both([">=", used, 0], ["<", used, 17], [">=", pos, 0],
                  ["||", ["<", "signal", 0], both(advance, ["<", pos, 4096])]),
         writes=[["scan", 2, ["?:", advance, "signal", width]],
                 ["scan", 4, ["?:", done, ["+", used, 1], used]],
                 ["scan", 3, ["+", pos, ["?:", advance, 1, 0]]]])
    # The tail always appends, even if its stale spelling equals the
    # incoming one. A swap carries both fields of the displaced row.
    entry, power = at("entry"), at("power")
    tail, equal, skip = ["==", "j", rows], ["==", entry, "name"], ["==", "before", 1]
    merged = ["+", power, change]
    valid = both(["||", ["==", change, -1], ["==", change, 1]],
                 [">=", merged, -32], ["<", merged, 33])
    stop = ["||", tail, equal]
    rule("insertFactor", [scan, ["entry", [0, 65535], [1]], ["power", [-32, 32], [1]],
                          ["j", [0, 31]], ["name", [1, 65535]], ["before", [0, 1]]],
         [0, 65535], ["?:", stop, 0, ["?:", skip, "name", entry]],
         pre=both(["<", change, 33], ["<", "j", ["+", rows, 1]], ["<", rows, 32],
                  ["||", tail, both(["!=", entry, 0], ["||", ["!=", entry, "name"], valid])]),
         writes=[["scan", 0, ["+", rows, ["?:", tail, 1, 0]]],
                 ["entry", 0, ["?:", tail, "name", ["?:", ["||", equal, skip], entry, "name"]]],
                 ["power", 0, ["?:", tail, change, ["?:", equal, merged, ["?:", skip, power, change]]]],
                 ["scan", 5, ["?:", stop, 0, ["?:", skip, change, power]]]], uses=["AddPower"])

    # Keep the signed increment tied to the incoming exponent of this row.
    for spec in functions:
        name = spec["fn"]
        if name in (*FACTOR_STEPS, "addPower"):
            require(spec.get("intent") == name[0].upper() + name[1:] and "allows" not in spec,
                    name + ": incorrect unit factor owner")
    clients = [f for f in functions if "AddPower" in (f.get("uses") or [])]
    require([f["fn"] for f in clients] == ["insertFactor"] and
            [s[1:] for s in graph_statements(clients[0]["body"]) if "addPower" in s[0]] ==
            [["var", "merged", [0, -32, 32], call("addPower", "power", change)]],
            "insertFactor: incorrect signed power delegation")


def check_unit_contracts(functions):
    """Reduce comparisons of nominal handles to equality classes, independent of interning order."""
    from prove_runtime import require

    specs = {f["fn"]: f for f in functions if f["fn"] in UNIT_FUNCTIONS}
    require(specs.keys() == set(UNIT_FUNCTIONS), "missing unit contract")

    def contract(name, args, result, *, pre=None, writes=None, uses=()):
        spec = specs[name]
        require(spec.get("unverified") is False and spec["inputs"] == args and spec["output"] == result
                and spec.get("requires") == pre and spec.get("updates") == writes
                and spec["uses"] == list(uses) and spec.get("ensures"), name + ": incorrect unit interface")
        return spec["ensures"]

    rule = contract_rule(functions, ("cellOwner", "beginParameter", "declareWidth"), "array declaration")
    rule("cellOwner", [["descriptor", [1, DECLARATION_ROWS - 1]]], [0, 1408],
         ["?:", ["&&", [">=", "descriptor", 16392], ["<", "descriptor", FORMAL_ROWS]],
          ["/", ["-", "descriptor", 16384], 8], 0])
    n = at("sizeCell")
    rule("beginParameter", [["specId", [1, 1408]], ["sizeCell", [0, 8], [1]]], [0, 11271],
         ["?:", ["==", n, 8], 0, ["+", ["*", "specId", 8], n]],
         writes=["sizeCell", 0, ["?:", ["<", n, 8], ["+", n, 1], 8]])
    cells, total, view = [0, 1024, "Cells"], at("total"), [">", "ownerId", 0]
    free, zero = ["-", 1024, total], ["==", "width", 0]
    reserve = ["&&", ["&&", view, [">", "width", 0]], ["<=", "width", free]]

    def admit(failure, success):
        return ["?:", view, ["?:", ["||", zero, [">", "width", free]], failure, success],
                ["?:", ["||", [">", "width", 1024], ["&&", zero, ["==", "json", 0]]], failure, success]]

    rule("declareWidth", [["sizeCell", cells, [1]], ["total", cells, [1]],
                          ["width", [0, str((1 << 63) - 1), "Cells"]], ["ownerId", [0, 1408]], ["json", [0, 1]]],
         [0, 1], admit(0, 1), writes=[["total", 0, ["?:", reserve, ["+", total, "width"], total]],
                                      ["sizeCell", 0, admit(n, "width")]], uses=["ReserveCells"], width="i64")

    size = ["#", "text"]
    reciprocal = ["&&", ["&&", [">=", size, 2], ["==", at("text"), ord("1")]], ["==", at("text", 1), ord("/")]]
    mark = at("text", "offset")
    product = ["?:", ["==", mark, ord("*")], "scaleBy", ["?:", ["==", mark, ord("/")], ["-", "scaleBy"], 2]]
    contract_rule(functions, ("factorSign",), "factor sign")("factorSign",
        [["text", ["string"]], ["offset", [0, 4096]], ["scaleBy", [-1, 1]]], [-1, 2],
        ["?:", ["==", "offset", 0], ["?:", reciprocal, ["-", "scaleBy"], "scaleBy"],
         ["?:", ["==", "offset", size], 0, product]],
        pre=["&&", ["!=", "scaleBy", 0], ["<=", "offset", size]])

    require(contract("precedes", [[x, ["string"]] for x in ("a", "b")], [0, 1]) ==
            ["==", "result", ["?:", ["<", "a", "b"], 1, 0]], "incorrect byte order")
    ordered = ["&&", ["!=", "predicate", 2], ["!=", "predicate", 5]]
    side = contract("strictSide", [["predicate", [1, 6, "Predicate"]]], [-1, 1],
                    pre=ordered, uses=["Relation"])
    require(side == ["==", "result", ["?:", ["||", ["==", "predicate", 3],
            ["==", "predicate", 4]], -1, 1]], "incorrect strict sign for distinct strings")

    # A proper extension is strictly greater in byte order. With a
    # possibly empty suffix, preserve both the equal and greater cases.
    rule = contract("prefixOrder", [["reverse", [0, 1]], ["least", [0, 4096]], ["most", [0, 4096]]],
                    [-2, 2], pre=["<=", "least", "most"])
    nonempty = [">", "least", 0]
    orientation = ["?:", ["==", "reverse", 1], ["?:", nonempty, -1, -2], ["?:", nonempty, 1, 2]]
    require(rule == ["==", "result", ["?:", ["==", "most", 0], 0, orientation]],
            "incorrect order of a string and its extension")
    # Positions have just three relevant classes: zero, the smaller
    # positive value and the greater one. Relative order and membership
    # in zero are unchanged by compressing any two nonnegative values.
    positive = ["||", ["==", "side", 1], ["&&", [">=", "side", 0], [">", "peerLo", 0]]]
    empty = ["&&", ["<=", "side", 0], ["==", "peerHi", 0]]
    presence = contract("textPresence", [["side", [-2, 2]], ["peerLo", [0, 2147483647]],
                        ["peerHi", [0, 2147483647]]], [-2, 2])
    require(presence == ["==", "result", ["?:", positive, 1, ["?:", empty, -2, 2]]],
            "incorrect string zero projection")
    consequence = contract("textConsequence", [["prior", [-2, 3]], ["equal", [0, 1]]], [-1, 3],
                           pre=["||", ["==", "prior", -2], [">=", "prior", 2]])
    require(consequence == ["==", "result", ["?:", ["==", "equal", 1], 0,
            ["?:", ["==", "prior", 3], 3, ["?:", ["<", "prior", 0], -1, 1]]]],
            "incorrect order after text equality check")
    skip = ["||", ["||", ["||", ["<", "side", 0], ["==", "side", 3]], ["<", "candidate", "best"]],
            ["&&", ["==", "candidate", "best"], ["||", ["==", "strict", 1], ["!=", "side", 1]]]]
    prefix = contract("choosePrefix", [["best", ["string"]], ["candidate", ["string"]],
                      ["strict", [0, 1]], ["side", [-2, 3]]], [0, 2])
    require(prefix == ["==", "result", ["?:", skip, 0, ["?:", ["==", "side", 1], 2, 1]]],
            "wrong lower endpoint for text trial")

    # A code of zero denotes only the empty sequence. No positive rank
    # can move between two lengths when its symbol changes.
    stride = 1 << 17
    widths, codes = [0, 4096], [0, 4096 * stride]
    size = "sizeInBytes"
    empty, none = ["==", size, 0], ["==", "symbol", 0]
    before, end = ["*", ["-", size, 1], stride], ["*", size, stride]
    valid = ["||", ["&&", empty, none], ["&&", [">", size, 0], [">", "symbol", 0]]]
    # A nonzero handle must be within the caller's table and come from
    # one fixed, nonempty rank. Unusable rows must not be dereferenced.
    full = [str(-(1 << 63)), str((1 << 63)-1)]
    tag = [0, 65535]
    rem = ["%", "lowCode", stride]
    fixed = ["&&", ["==", "lowCode", "highCode"], [">", "lowCode", 0]]
    known = ["&&", ["&&", fixed, ["<=", "lowCode", codes[1]]], ["<=", rem, "known"]]
    contract_rule(functions, ("literalId",), "literal", "i64")("literalId",
        [["lowCode", full], ["highCode", full], ["known", tag]], tag,
        ["&&", ["==", "result", ["?:", known, rem, 0]], ["<=", "result", "known"]], full_post=True)
    rank = contract("textRank", [[size, widths], ["symbol", tag]], codes,
                    pre=valid, uses=["LiteralId", "TextBytes"])
    require(rank == ["&&", ["&&", ["==", "result", ["?:", empty, 0, ["+", before, "symbol"]]],
                     ["<=", "result", end]], ["||", empty, [">", "result", before]]], "bad literal rank")
    require(contract("textBytes", [["code", codes]], widths) ==
            ["==", "result", ["/", ["+", "code", stride-1], stride]], "bad string length")
    require(contract("textEndpoint", [[size, widths], ["upperBound", [0, 1]]], codes) ==
            ["==", "result", ["?:", ["==", "upperBound", 1], end, ["?:", empty, 0, ["+", before, 1]]]],
            "incorrect inverse of string length")
    aligned = ["-", ["+", end, ["-", "symbol", 1]], stride-1]
    require(operations(specs["textRank"]["body"]) == [
        ["if", none, [["assert", ["==", call("literalId", 0, 0, 0), "symbol"]],
                      ["assert", ["==", call("textBytes", 0), size]], ["return", 0]], []],
        ["var", "code", [0, -(1 << 31), (1 << 31)-1], ["+", before, "symbol"]],
        ["assert", ["==", call("literalId", "code", "code", "symbol"), "symbol"]],
        ["assert", ["==", "code", aligned]], ["assert", ["==", call("textBytes", aligned), size]],
        ["return", "code"]], "missing literal round-trip proof")
    fits = ["&&", [">=", "lowValue", -(1 << 31)], ["<=", "highValue", (1 << 31)-1]]
    allowed = ["&&", ["<=", "lowValue", "highValue"], ["||", ["==", "fullWidth", 1], fits]]
    fields = (("lowCell", "lowValue", full), ("highCell", "highValue", full), ("unitCell", "tag", tag))
    args = [[name, bounds, [1]] for name, _, bounds in fields] + [[value, bounds] for _, value, bounds in fields]
    writes = [[name, 0, ["?:", allowed, value, at(name)]] for name, value, _ in fields]
    require(specs["storeBounds"].get("arithmetic") == "i64" and
            contract("storeBounds", [*args, ["fullWidth", [0, 1]]], [0, 1], writes=writes) ==
            ["==", "result", ["?:", allowed, 1, 0]], "incorrect declaration range or unit update")

    # Clamp the exclusive end, then move the interval back by its
    # byte count. The chosen right endpoint must still fit both lows.
    cut = ["<", "endHi", "width"]
    limit = ["?:", cut, "endHi", "width"]
    until = ["+", "beginHi", "sizeInBytes"]
    def positioned(at_start, at_end):
        invalid = ["||", ["<", at_start, "beginLo"], ["<", at_end, "endLo"]]
        return ["?:", invalid, -1, at_start]

    alternatives = [positioned(["-", end, "sizeInBytes"], end) for end in ("endHi", "width")]
    expected = ["?:", [">", limit, until], positioned("beginHi", until), ["?:", cut, *alternatives]]
    finish = ["+", "result", "sizeInBytes"]
    inside = ["&&", ["&&", ["&&", ["<=", "beginLo", "result"], ["<=", "result", "beginHi"]],
                     ["<=", "endLo", finish]], ["<=", finish, limit]]
    positions = ("beginLo", "beginHi", "endLo", "endHi", "width", "sizeInBytes")
    rule = contract("spanPosition", [[p, widths] for p in positions], [-1, 4096])
    require(rule == ["&&", ["==", "result", expected], ["||", ["==", "result", -1], inside]],
            "incorrect proposed span position")
    offset = contract("printableOffset", [["index", full], ["width", widths],
                                          ["first", full], ["last", full]], [-1, 94])
    invalid = ["||", ["<", "index", 0], [">=", "index", "width"]]
    for test in ([">", "first", "last"], [">", "first", 126], ["<", "last", 32]):
        invalid = ["||", invalid, test]
    require(offset == ["==", "result", ["?:", invalid, -1, ["?:", ["<=", "first", 32], 0,
                                                    ["-", "first", 32]]]], "incorrect witness byte selection")

    for name, parts in (("joinText", "ab"), ("assembleText", "abc")):
        contents, length, condition = "a", ["#", "a"], None
        for param in parts[1:]:
            contents = ["+", contents, param]
            length = ["+", length, ["#", param]]
            fits = ["<=", length, 4096]
            condition = ["&&", condition, fits] if condition else fits
        rule = contract(name, [[x, ["string"]] for x in parts], ["string"], pre=condition)
        expected = ["&&", ["==", "result", contents], ["==", ["#", "result"], length]]
        begin = 0
        for param in parts:
            end = ["#", "result"] if param == parts[-1] else ["+", begin, ["#", param]] if begin else ["#", param]
            expected = ["&&", expected, ["==", ["span", "result", begin, end], param]]
            begin = end
        if name == "joinText":
            for part, start, stop in (("a", 0, 1), ("b", ["#", "a"], ["+", ["#", "a"], 1])):
                same = ["==", ["span", "result", start, stop], ["span", part, 0, 1]]
                expected = ["&&", expected, ["||", ["==", ["#", part], 0], same]]
        require(rule == expected, name + ": incorrect ordered contents, length or recovered parts")

    relation = [-2, 3]
    proof = contract_rule(functions, ("spanOrdered", "relativeSpan", "acrossJoin"), "partial span")
    proof("spanOrdered", [["leftHigh", full], ["rightLow", full], ["side", relation]], [0, 1],
          ["?:", ["||", ["<=", "side", 0], ["<=", "leftHigh", "rightLow"]], 1, 0], width="i64")
    fitting = ["&&", ["&&", ["<=", 0, "firstLow"], ["<=", "firstLow", "lastHigh"]], ["<=", "lastHigh", 4096]]
    proof("relativeSpan", [["firstLow", full], ["lastHigh", full], ["ordered", [0, 1]], ["within", [0, 1]]], [0, 1],
          ["?:", ["&&", ["&&", fitting, ["==", "ordered", 1]], ["==", "within", 1]], 1, 0], width="i64")
    right = ["||", ["==", "endsAtWidth", 1], ["&&", [">=", "lastToCut", 0], ["<", "lastToCut", 3]]]
    proof("acrossJoin", [["prior", relation], ["firstToCut", relation], ["lastToCut", relation], ["endsAtWidth", [0, 1]]],
          relation, ["?:", ["&&", ["&&", ["==", "prior", 3], ["<=", "firstToCut", 0]], right], -2, "prior"])
    flags = ("fromBase", "toSplit", "fromSplit", "toEnd")
    left, cut, right, finish = (["==", field, 1] for field in flags)
    route = contract("joinedPart", [[field, [0, 1]] for field in flags] + [["hint", [-1, 1]]], [-2, 2])
    require(route == ["==", "result",
            ["?:", ["&&", left, cut], -1, ["?:", ["&&", right, finish], 1,
             ["?:", ["||", cut, left], -2, ["?:", ["||", right, finish], 2, ["*", "hint", 2]]]]]],
            "incorrect joined span search or exact match")
    bounds = ["&&", ["<=", "begin", "end"], ["<=", "end", ["#", "text"]]]
    rule = contract("spanText", [["text", ["string"]], ["begin", widths], ["end", widths]], ["string"], pre=bounds)
    piece = ["&&", ["==", "result", ["span", "text", "begin", "end"]],
             ["==", ["#", "result"], ["-", "end", "begin"]]]
    restored = ["+", ["+", ["span", "text", 0, "begin"], "result"], ["span", "text", "end", ["#", "text"]]]
    require(rule == ["&&", piece, ["==", restored, "text"]], "incorrect span contents, width or reconstruction")
    rule = contract("spanFits", [["begin", full], ["end", full], ["width", widths]], [0, 1])
    valid = ["&&", ["&&", [">=", "begin", 0], ["<=", "begin", "end"]], ["<=", "end", "width"]]
    require(specs["spanFits"].get("arithmetic") == "i64" and rule == ["==", "result", ["?:", valid, 1, 0]],
            "incorrect concrete span bounds")
    contract("emitSpan", [["needed", [0, 1]]], ["string"])
    span_source(specs["emitSpan"])
    contract("emitJoin", [[x, [0, 1]] for x in ("needed", "module")], ["string"])
    for module in (False, True):
        join_source(specs["emitJoin"], module)

    def shifted(x, y):
        variable = ["&&", ["==", "width"+x, 1], ["!=", "low"+x, "high"+x]]
        constant = ["&&", variable, ["==", "low"+y, "high"+y]]
        return ["&&", ["&&", constant, ["<", 0, "low"+y]], ["<=", "low"+y, 4096]]

    contract_rule(functions, ("widthBase",), "width grouping", "i64")("widthBase",
        [["widthA", [0, 1]], ["widthB", [0, 1]]] + [[t, full] for t in ("lowA", "highA", "lowB", "highB")],
        [0, 2], ["?:", shifted("A", "B"), 1, ["?:", shifted("B", "A"), 2, 0]])
    from prove_strings import prove_width_grouping
    prove_width_grouping()
    size = contract("joinedSize", [[x, [0, 4096]] for x in ("a", "b")], [-1, 4096])
    total = ["+", "a", "b"]
    require(size == ["==", "result", ["?:", ["<=", total, 4096], total, -1]], "incorrect combined length")
    side = contract("joinedSide", [["side", [-2, 3]]], [-1, 1])
    undecided = ["||", ["==", "side", -2], ["==", "side", 3]]
    require(side == ["==", "result", ["?:", ["==", "side", -1], -1, ["?:", undecided, 0, 1]]],
            "incorrect side of joined byte")
    rule = contract("stringRule", [["leftText", [0, 1]], ["rightText", [0, 1]],
                                   ["operation", ["string"]]], [-1, 3])

    def matches(first, *rest):
        test = ["==", "operation", ["text", first]]
        for token in rest:
            test = ["||", test, ["==", "operation", ["text", token]]]
        return test

    numeric = ["&&", ["==", "leftText", 0], ["==", "rightText", 0]]
    text_tag = ["?:", matches("==", "!="), 1,
           ["?:", matches("<", "<=", ">", ">="), 2, ["?:", matches("+"), 3, -1]]]
    require(rule == ["==", "result", ["?:", numeric, 0, ["?:", ["!=", "leftText", "rightText"], -1, text_tag]]],
            "incorrect string operator or slot")
    literal = 65536
    tag, sign, power = [0, literal], [-1, 1], [-32, 32]
    concrete = contract("concreteUnit", [["tag", tag]], [0, 65535])
    require(concrete == ["==", "result", ["?:", ["==", "tag", literal], 0, "tag"]],
            "incorrect unit marker")
    decision = contract("unitRule", [["left", tag], ["right", tag], ["mode", sign], ["textTag", [1, 65535]]],
                        [-3, literal])
    both = ["&&", ["&&", ["==", "mode", 0], ["==", "left", literal]], ["==", "right", literal]]
    require(len(decision) == 3 and decision[0] == "&&" and decision[1][:2] == ["==", "result"]
            and decision[2] == ["||", ["!=", "result", literal], both], "missing unit decision or literal guard")

    # Zero and the literal are fixed. A renaming can map the text marker
    # to 3 and the two remaining distinct unit names to 1 and 2. Permit
    # only equality tests invariant under such a renaming.
    def evaluate(expr, args):
        if not isinstance(expr, list):
            require(expr in ("left", "right", "textTag", 0, literal, -1, -2, -3), "unsupported unit result")
            return args.get(expr, expr)
        require(len(expr) == 4 and expr[0] == "?:", "unsupported unit expression")
        return evaluate(expr[2] if predicate(expr[1], args) else expr[3], args)

    def predicate(expr, args):
        op, a, b = expr
        if op == "||":
            return predicate(a, args) or predicate(b, args)
        require(op == "==" and (a == "mode" and b in (-1, 0, 1) or
                a in ("left", "right") and b in ("left", "right", "textTag", 0, literal)), "unsupported unit predicate")
        return args[a] == args.get(b, b)

    text_tag = 3
    classes = (0, 1, 2, text_tag, literal)
    for a in classes:
        for b in classes:
            x, y = a % literal, b % literal
            expected = (b if a == literal else a if b in (a, literal) else -1,
                        -2 if x and y else x or y,
                        x if not y else 0 if x == y else -2)
            if text_tag in (a, b):
                expected = (text_tag if a == b else -3, -3, -3)
            for mode, result in zip((0, 1, -1), expected):
                require(evaluate(decision[1][2], dict(left=a, right=b, mode=mode, textTag=text_tag)) == result,
                        "inconsistent unit decision")

    change = ["+", at("power"), "change"]
    valid = ["&&", ["&&", ["!=", "change", 0], [">=", change, -32]], ["<=", change, 32]]
    add = contract("addPower", [["power", power, [1]], ["change", sign]], power,
                   pre=valid, writes=["power", 0, change])
    copies = contract("factorCopies", [["power", power], ["side", sign]], [0, 32],
                      pre=["!=", "side", 0])
    size = contract("countFactors", [["prior", [0, 16]], ["power", power]], [-1, 16], uses=("FactorCopies",))
    negative = ["<", "power", 0]
    total = ["+", "prior", ["?:", negative, ["-", "power"], "power"]]
    require(add == ["==", "result", change]
            and copies == ["==", "result", ["?:", ["==", "side", 1],
                ["?:", [">", "power", 0], "power", 0], ["?:", negative, ["-", "power"], 0]]]
            and size == ["==", "result", ["?:", [">", total, 16], -1, total]],
            "incorrect signed factor contract")
    length = ["#", "atom"]
    bounds = ["&&", ["&&", [">", length, 0], ["<=", length, 63]], ["!=", "side", 0]]
    piece = contract("factorPiece", [["atom", ["string"]], ["side", sign], ["written", [0, 1]]],
                     ["string"], pre=bounds)
    first = ["==", "written", 0]
    require(piece == ["==", "result", ["?:", ["==", "side", 1],
            ["?:", first, "atom", ["+", ["text", "*"], "atom"]],
            ["?:", first, ["+", ["text", "1/"], "atom"], ["+", ["text", "/"], "atom"]]]],
            "incorrect normalized unit separator")
    check_factor_steps(functions)


# For two validated inputs, every preceding byte must be equal and
# nonzero before advancing. At the shorter length, at least one is zero.
# The first unsigned difference fits int and determines the order.
TEXT_HELPERS = ("#ifndef CL_TEXT_HELPERS\n#define CL_TEXT_HELPERS\n", """static inline int cl_text_different(const char *a, const char *b) {
    for (int i=0; i<=4096; ++i) {
        if (a[i]!=b[i]) return (int)(unsigned char)a[i]-(int)(unsigned char)b[i];
        if (!a[i]) return 0;
    }
    return 1;
}
""", """static inline int cl_text_length(const char *s) {
    for (int i=0; i<=4096; ++i) if (!s[i]) return i;
    return -1;
}
#endif
""")


def prove_factor_bounds():
    """Lift the single-row contract through the bounded insertion loop."""
    from prove_runtime import ONE, START, N, LEN, POS, OFF, LAST, entails
    # START counts the previous input and N the current input *before*
    # this occurrence. At most one row and one signed unit of exponent
    # can be added per occurrence, even when zero-power rows are retained.
    zero, limit, cap = ONE.times(0), ONE.times(16), ONE.times(32)
    prior, rows, j, power, delta = START + N, LEN, POS, OFF, LAST
    head = (zero - START, START - limit, zero - N, N + ONE - limit,
            zero - rows, rows - prior, zero - j, j - rows)
    entails(head, (prior + ONE - cap, j + ONE - cap, rows + ONE - cap,
                   rows + ONE - (prior + ONE)), "unit slot and append bound")
    # Skipping or swapping retains the row count. The final available
    # slot always appends and returns zero, so j=32 cannot be dereferenced.
    following = j + ONE
    entails(head + (following - rows,), (ONE - following, following + ONE - cap,
            zero - (rows - following), rows - following + ONE - (rows - j)),
            "unit insertion progress")
    # Give each distinct spelling its rank in the lexicographic order
    # checked by Precedes. Strict order on both sides of the current row
    # makes the displaced name smaller than every remaining name.
    left, incoming, current, right = START, N, POS, LEN
    ordered = (left + ONE - current, current + ONE - right)
    # The two strict branches cover distinct names. On a swap the new
    # entry precedes the suffix. The old row (now carried) precedes every
    # later row, even after more than one swap.
    entails(ordered + (left + ONE - incoming, incoming + ONE - current,),
            (incoming + ONE - right, left + ONE - right), "ordered factor swap")
    entails(ordered + (current + ONE - incoming,), (left + ONE - incoming,),
            "ordered factor skip")
    # A displaced row precedes the untouched suffix, so only the initial
    # signed occurrence can merge. Bound both signs of the resulting power.
    change = head + (power - prior, zero - power - prior, delta - ONE, zero - delta - ONE)
    merged = power + delta
    entails(change, (merged - (prior + ONE), zero - merged - (prior + ONE),
                     merged - cap, zero - merged - cap), "unit exponent induction")


def loan_check():
    inputs = [at(key, owner) for owner in ("d", "expected") for key in ("varLo", "varHi")]
    return ["if", "expected", [
        ["var", "invalid", call("loanFault", *inputs, at("indexUnit", "d"), at("indexUnit", "expected"),
                                "expected", ["==", at("lengthName", "d"), at("lengthName", "expected")])],
        ["if", ["!=", "invalid", ["text", ""]], [["do", call("issue", "at", "invalid", "name")]], []]], []]


def check_unit_storage(procedures, buffers):
    """Bind unit decisions to the selected types, source positions and signed factor rows."""
    from prove_runtime import require
    bodies = {p["proc"]: operations(p["body"]) for p in procedures if p["proc"] in UNIT_PROCEDURES}
    require(bodies.keys() == set(UNIT_PROCEDURES) and buffers.get("atoms") == buffers.get("exponent") == 32
            and buffers.get("factorState") == 6, "missing unit processor or factor storage")

    def guard(condition, *actions):
        return ["if", condition, list(actions), []]

    def do(name, *args):
        return ["do", call(name, *args)]

    def text(s):
        return ["text", s]

    def kind(k):
        return ["==", "k", text(k)]

    def pair(a, b, mode=0, pos="at"):
        return call("unitPair", a, b, mode, pos)

    def measure(node):
        return call("measure", node, "f")

    require(buffers.get("strings") == 3, "incorrect string flag storage")
    require(buffers.get("ownedText") == 1409 and buffers.get("joinSize") == 32768,
            "incorrect string storage dimensions")
    owned = ["set", at("ownedText", "f"), 1]
    marker = text("$string")

    bad = do("issue", "at", text("type"), "k")
    require(bodies["unitPair"] == [
        ["var", "tag", call("unitRule", "a", "b", "mode", marker)],
        guard(["==", "tag", -3], do("issue", "at", text("type"), text("string"))),
        guard(["==", "tag", -1], do("issue", "at", text("unit-mismatch"), ["?:", "b", "b", "a"])),
        guard(["!=", "tag", -2], ["return", "tag"]), ["set", at("factorState"), 0],
        guard(call("concreteUnit", "a"), do("parseFactors", "a", 1, "at")),
        do("parseFactors", "b", "mode", "at"), ["return", call("canonicalUnit", "at")]],
        "incorrect unit normalization or rejection")

    step = ["set", "j", ["+", "j", 1]]
    args = ["*", "e", 8]
    slot = at("target", "e")
    out = at("outUnit", at("spec", "f"))
    param = at("paramUnit", ["+", ["*", "s", 8], "j"])
    predicate = call("comparisonCode", call("byte", "k", 0), call("byte", "k", 1))
    comparison = ["?:", ["==", "x", "y"], 0, lex_sign("x", "y")]
    join = ["&&", kind("+"), ["==", at("slot", "e"), 3]]
    require(bodies["applyValue"][2] == guard(kind("span"),
            ["var", "begin", at("evalValue", at("child", args))],
            ["var", "end", at("evalValue", at("child", ["+", args, 1]))],
            ["return", call("spanText", at("env", call("frameSlot", "frame", at("slot", "e"))), "begin", "end")]),
            "incorrect concrete span")
    first = at("evalValue", at("child", args))
    second = at("evalValue", at("child", ["+", args, 1]))
    choice = at("evalValue", at("child", ["+", args, ["?:", "x", 1, 2]]))
    attempt = call("tryArithmetic", ["slice", "evalValue", "e", 1], "code", ["?:", kind("neg"), 0, "x"], "y", 1)
    require(bodies["applyValue"][4:] == [
        ["var", "x", first],
        guard(kind("#"), ["return", call("len", "x")]),
        guard(kind("!"), ["return", ["!", "x"]]),
        guard(kind("?:"), ["return", choice]),
        guard(["&&", kind("&&"), ["!", "x"]], ["return", 0]),
        guard(["&&", kind("||"), "x"], ["return", 1]),
        ["var", "y", ["?:", kind("neg"), "x", second]],
        guard(join, guard(["<", call("joinedSize", call("len", "x"), call("len", "y")), 0],
                          do("error", text("string-length"))),
              ["return", call("joinText", "x", "y")]),
        ["var", "code", call("mathOp", "k")],
        guard("code", ["var", "valid", attempt],
              guard(["!", "valid"], ["return", call("failAt", 0, text("runtime:"), call("arithmeticError", "code"))]),
              ["return", at("evalValue", "e")]),
        guard(["||", kind("&&"), kind("||")], ["return", ["!=", "y", 0]]),
        guard(["==", at("slot", "e"), 2], ["return", call("relation", predicate, comparison)]),
        ["return", call("relation", predicate, call("orderSign", "x", "y"))]], "applyValue: incorrect concrete operands or dispatch")
    # A string comparison uses the same operator family as parsing and
    # binding. A variable slot on an indexed expression is not a type tag.
    def operand(position, mode):
        return do("showExpr", "y" if position else "x", mode)

    def finish(token):
        return ["return", call("put", token)]

    family = call("operatorClass", call("byte", "k", 0), call("byte", "k", 1))
    index_or_slice = ["||", kind("at"), kind("slice")]
    emit_text = guard(["||", ["||", "comparing", kind("span")], ["&&", kind("+"), ["==", "idx", 3]]],
        ["if", kind("span"),
         [do("put", text("cl_text_span(v")), do("num", "idx"), do("put", text(","))],
         [do("put", ["?:", "comparing", text("(cl_text_different("), text("cl_text_join(")])]],
        operand(0, 2), do("put", text(",")), operand(1, 2),
        guard("comparing", ["stream", call("put", call("operatorText", "k", 1))], ["return", 0]),
        finish(["?:", ["==", "mode", 3], text(")"), text(").data")]))
    emit_access = guard(index_or_slice,
        ["var", "byteAt", ["&&", kind("at"), ["!", at("extent", slot)]]],
        do("put", ["?:", "byteAt", text("((long long)(unsigned char)v"), ["?:", kind("slice"), text("(v"), text("v")]]),
        do("num", "idx"), do("put", ["?:", kind("slice"), text("+("), text("[")]),
        operand(0, 2), finish(["?:", "byteAt", text("])"), ["?:", kind("slice"), text("))"), text("]")]]))
    expr = bodies["showExpr"]
    native = "native"
    require(expr[3:4] == [["var", "native", [">=", "mode", 2]]] and expr[1:2] == [["var", "idx", at("slot", "e")]] and expr[9:12] == [
        ["var", "x", at("child", args)], ["var", "y", at("child", ["+", args, 1])],
        guard(kind("#"), do("put", ["?:", native, text("((long long)cl_text_length("), text("#(")]),
              do("showExpr", "x", "mode"), finish(["?:", native, text("))"), text(")")]))],
        "wrong expression slots, operand order or length")
    require(expr[12] == guard(native,
        ["var", "comparing", ["&&", "idx", ["==", family, 3]]], emit_text, emit_access),
        "wrong C string comparison, ownership or index")
    require(expr[13] == guard(["||", index_or_slice, kind("span")],
        do("put", "v"), do("put", text("[")), operand(0, 0),
        guard(["!=", "k", text("at")], do("put", ["?:", kind("span"), text(":"), text(", ")]), operand(1, 0)),
        finish(text("]"))), "wrong source index or slice")
    entry = bodies["emitModule"]
    outer = entry_preamble(entry)
    require(outer[0][3][-1] == guard(at("strings"), do("put", text("".join(TEXT_HELPERS)))),
            "incorrect freestanding byte comparison")
    helper = do("put", call("emitSpan", at("strings", 2)))
    require(bodies["emitProcs"][4] == helper and outer[2] == helper,
            "missing string span helper")
    require(bodies["emitProcs"][3] == do("put", call("emitJoin", at("ownedText"), 0)) and
            outer[1] == do("put", call("emitJoin", at("ownedText"), ["!", "cmd"])) and
            entry[10] == entry_call_site(), "unowned module result")
    require(expr[7][2][-1] == call_close(), "wrong C string value or lifetime")
    require(bodies["measure"] == [
        ["var", "k", at("op", "e")], ["var", "at", at("loc", "e")],
        guard(kind("text"), ["return", marker]), ["var", "d", at("target", "e")],
        guard(kind("num"), ["return", ["?:", "d", "d", 65536]]),
        guard(kind("call"), ["var", "s", at("spec", "d")], ["var", "j", 0],
              ["while", ["<", "j", at("count", "e")], [
                  ["var", "argExpr", at("child", ["+", args, "j"])],
                  ["do", pair(param, measure("argExpr"), pos=at("loc", "argExpr"))], step]],
              ["var", "resultType", at("outUnit", "s")],
              guard(["==", "resultType", marker], owned), ["return", "resultType"]),
        ["var", "a", ["?:", kind("id"), 0, measure(at("child", args))]],
        guard(["||", ["||", kind("id"), kind("span")], ["&&", kind("at"), ["!", at("extent", "d")]]],
              ["var", "idx", at("slot", "e")],
              ["var", "source", ["?:", ["==", at("val", "e"), text("result")], at("outUnit", at("spec", "f")),
                  ["?:", ["<", "idx", at("arity", "f")], at("paramUnit", ["+", ["*", at("spec", "f"), 8], "idx"]),
                   ["?:", "d", at("varUnit", "d"), at("nodeUnit", ["-", ["+", ["*", "f", 32], "idx"], at("arity", "f")])]]]],
              guard(kind("id"), ["return", "source"]),
              guard(["!=", "source", marker], do("issue", "at", text("type"), at("val", "e"))),
              ["do", pair(0, "a")],
              guard(kind("span"), ["do", pair(0, measure(at("child", ["+", args, 1])))],
                    ["set", at("strings", 2), 1], owned, ["return", "source"]), ["return", 0]),
        guard(["||", kind("at"), kind("slice")], ["do", pair(at("indexUnit", "d"), "a")], ["return", at("varUnit", "d")]),
        guard(kind("#"), ["return", ["?:", ["==", "a", marker], 0, call("issue", "at", text("type"), "k")]]),
        guard(["||", kind("neg"), kind("!")], guard(["==", "a", marker], bad), ["return", "a"]),
        ["var", "b", measure(at("child", ["+", args, 1]))],
        guard(kind("?:"), ["return", pair("b", measure(at("child", ["+", args, 2])))]),
        ["var", "textOp", call("stringRule", ["==", "a", marker], ["==", "b", marker], "k")],
        guard(["<", "textOp", 0], bad),
        guard("textOp", ["set", at("slot", "e"), "textOp"],
              guard(["==", "textOp", 3], owned, ["return", marker]), ["return", 0]),
        guard(["||", kind("*"), kind("/")], ["return", pair("a", "b", ["?:", kind("*"), 1, -1])]),
        ["var", "merged", pair("a", "b")],
        guard(["||", ["||", kind("+"), kind("-")], kind("%")], ["return", call("concreteUnit", "merged")]),
        ["return", 0]], "measure: incorrect expression unit")

    require(bodies["measureBlock"] == [["while", "i", [
        ["var", "k", at("action", "i")], ["var", "u", measure(at("rhs", "i"))],
        ["var", "at", at("stLine", "i")],
        guard(["&&", kind("var"), ["==", "u", marker]], owned),
        guard(kind("var"), ["do", pair(at("varUnit", "i"), "u")]),
        guard(kind("set"), ["do", pair(measure(at("lhs", "i")), "u")]),
        guard(kind("return"), ["do", pair(out, "u")]),
        guard(kind("while"), ["do", measure(at("invExpr", "i"))], guard(["==", measure(at("rankExpr", "i")), marker],
              do("issue", "at", text("type"), text("decreases")))),
        *(guard(at(branch, "i"), do("measureBlock", at(branch, "i"), "f")) for branch in ("yes", "no")),
        ["set", "i", at("after", "i")]]], ["return", 0]], "incorrect statement unit")
    line, declared = at("nodeLine", "i"), at("declaredUnit", "i")
    split = at("splitSlot", "f")
    require(bodies["checkUnits"] == [
        guard(["&&", ["&&", at("split", "f"), [">=", split, 0]],
               ["==", at("paramUnit", ["+", ["*", "s", 8], split]), marker]],
              do("issue", at("fnLine", "f"), text("type"), text("split string"))),
        guard(["==", at("outUnit", "s"), marker], owned),
        guard(at("pre", "s"), ["do", measure(at("pre", "s"))]), ["do", measure(at("post", "s"))],
        guard(at("body", "f"), ["return", call("measureBlock", at("body", "f"), "f")]),
        ["var", "j", 0], ["while", ["<", "j", at("nodeCount", "f")], [
            ["var", "i", at("order", ["+", ["*", "f", 32], "j"])], ["var", "u", measure(at("nodeExpr", "i"))],
            guard(["==", "u", marker], owned),
            ["if", ["==", at("nodeName", "i"), text("result")],
             [["set", at("nodeUnit", "i"), pair(at("outUnit", "s"), "u", pos=line)]],
             [guard(declared, ["set", "u", pair(declared, "u", pos=line)]),
              ["set", at("nodeUnit", "i"), call("concreteUnit", "u")]]], step]], ["return", 0]],
        "incorrect contract or dataflow unit")
    require(bodies["bindUpdate"][2][2][-3:-1] == [
        ["do", pair(at("indexUnit", parameter_row("p")), measure(at("updateIndex", "u")))],
        ["do", pair(at("paramUnit", "p"), measure(at("updateValue", "u")))]],
        "incorrect update units")
    require(loan_check() in bodies["bindName"], "incorrect index unit")
    require(flow_body(bodies)[6:9] == extent_binding(), "bindFlow: incorrect length or unit")
    require(buffers.get("entryState") == 48 * 64 and buffers.get("accessState") == 64,
            "incorrect access state dimensions")

    require(any(op[0] == "while" and op[2][-3:] == [
        do("checkUnits", "f", "s"), guard(at("ownedText", "f"), ["set", at("ownedText"), 1]), ["set", "f", ["+", "f", 1]]] for op in bodies["resolve"]),
        "unit checks skipped during resolution")

    # Only the paired name and power at the current position may be
    # exchanged. Both slices are disjoint from the six-cell scan state.
    atom, power = at("atoms", "j"), at("exponent", "j")
    state = "factorState"
    count, start, width, pos = (at(state, i) for i in range(4))
    more = ["<", "j", count]
    insert = ["set", "carry", call("insertFactor", state, cell("atoms", "j"), cell("exponent", "j"),
                                   "j", "carry", call("precedes", atom, "carry"))]
    require([s[1:] for p in procedures if "insertFactor" in p["uses"]
             for s in graph_statements(p["body"]) if "insertFactor" in s[0]]
            == [insert], "parseFactors: incorrect signed factor insertion")
    limit = do("issue", "at", text("unit-limit"), text("unit"))
    bad = ["==", "status", -2]
    reject = do("issue", "at", ["?:", bad, text("unit"), text("unit-limit")],
                ["?:", bad, "text", text("unit")])
    # Reuse the caller induction in prove_name_scan. BeginFactor establishes
    # pos=start+width and ScanFactor preserves it on every successful byte.
    # A malformed separator rejects before probing the next byte.
    signal = ["?:", ["==", "k", 2], -2, call("nameStep", width, call("byte", "text", pos), 0)]
    first = call("beginFactor", state, "scaleBy", call("factorSign", "text", 0, "scaleBy"))
    following = call("beginFactor", state, 0, call("factorSign", "text", pos, "scaleBy"))
    require(bodies["parseFactors"] == [
        ["var", "k", first], ["while", "k", [
            ["var", "status", call("scanFactor", state, signal)], guard(["<", "status", 0], reject),
            guard("status", ["var", "carry", call("part", "text", start, width)],
                  ["var", "j", 0], ["while", "carry", [insert, step]], ["set", "k", following])]],
        ["return", 0]], "parseFactors: incorrect unit factor name or scale")

    def take(symbol):
        return call("readWord", text(symbol))

    def unit(table, index, optional):
        return ["set", at(table, index), call("dimension", optional)]

    check_sites(procedures, "dimension", {
        "bounds": [["set", "tag", call("dimension", 1)]],
        "readRange": [unit("indexUnit", "i", 1),
                      ["set", at("varUnit", "i"), ["?:", take("null"), 0, call("dimension", 0)]],
                      unit("indexUnit", "i", 1), unit("varUnit", "i", 1)],
        "readFn": [unit("declaredUnit", "i", mode) for mode in (0, 1)],
    })
    separator = call("readWord", ["?:", at("wire"), text(","), text("@")])
    require(bodies["dimension"] == [
        guard(["&&", "optional", ["!", separator]], ["return", 0]),
        ["var", "at", call("row", "currentToken")], ["set", count, 0],
        ["if", at("wire"), [do("parseFactors", call("readWord", -1), 1, "at")], [
            ["var", "k", ["?:", take("1"), -1, 1]], guard(["<", "k", 0], do("need", text("/"))),
            ["var", "n", 0], ["while", "k", [
                ["set", "n", ["+", "n", 1]], guard([">", "n", 16], limit),
                do("parseFactors", call("readWord", -2), "k", "at"),
                ["set", "k", ["?:", take("*"), 1, ["?:", take("/"), -1, 0]]]]]]],
        ["var", "u", call("canonicalUnit", "at")],
        guard(["!", "u"], do("issue", "at", text("unit"), text("reduces to scalar"))),
        ["return", "u"]], "dimension: incorrect declared unit scale")

    def publish(index, *names):
        cells = [cell(name, index) for name in names]
        return ["set", "valid", call("storeBounds", *cells, "lowBound", "highBound", "tag", at("wide", "s"))]

    graph_mode = ["var", "json", ["!=", at("wire"), 0]]
    is_string = call("typeToken", "currentToken", "json", text("string"))
    enable = [do("readWord", 0), ["set", at("strings"), 1]]
    require({p["proc"] for p in procedures if "storeBounds" in p["uses"]} == {"bounds", "readRange"}
            and bodies["bounds"] == [
        graph_mode, guard("json", do("need", text("["))),
        ["var", "lowBound", 0], ["var", "highBound", 4096 * 131072], ["var", "tag", marker],
        ["if", is_string, enable, [
            ["set", "lowBound", call("integer", 2)], do("need", ["?:", "json", text(","), text("..")]),
            ["set", "highBound", call("integer", 2)], ["set", "tag", call("dimension", 1)]]],
        guard("json", do("need", text("]"))), ["var", "valid", 0],
        ["if", "p", [publish("p", "lower", "upper", "paramUnit")], [publish("s", "outLo", "outHi", "outUnit")]],
        guard(["!", "valid"], do("error", text("range"))), ["return", 0]], "bounds: incorrect declared interval")

    # Both syntaxes allocate the slot before reading its name. In the
    # graph a view follows its bounds, in source it precedes them.
    def delimiter(graph, source):
        return ["?:", "json", text(graph), text(source)]

    view = do("readRange", "d")
    array = at("extent", "d")
    require(bodies["readParams"] == [
        ["var", "json", at("wire")], ["var", "end", delimiter("]", ")")],
        do("need", delimiter("[", "(")), guard(call("readWord", "end"), ["return", 0]),
        ["while", ["||", ["!", at("inputs", "s")], take(",")], [
            ["var", "p", call("beginParameter", "s", cell("inputs", "s"))],
            guard(["!", "p"], do("error", text("arity"))),
            ["var", "d", parameter_row("p")],
            guard("json", do("need", text("["))),
            ["set", at("argLine", "p"), call("row", "currentToken")],
            ["set", at("parameter", "p"), call("readWord", -2)],
            guard(["!", "json"], view), do("need", delimiter(",", ":")), do("bounds", "s", "p"),
            guard("json", view, do("need", text("]"))),
            guard(["&&", ["==", at("paramUnit", "p"), marker], array], do("error", text("string-array")))]],
        ["return", call("need", "end")]], "readParams: incorrect parameter allocation or ordering")

    # A graph local carries a mandatory width (zero for a scalar); an
    # explicit view must have a positive width in either spelling.
    check_sites(procedures, "readRange", {"procBlock": [do("readRange", "i")],
                                         "readParams": [view, view]})
    local, length, extent, index = ["!", "owner"], at("lengthName", "i"), at("extent", "i"), at("indexUnit", "i")
    low, high = at("varLo", "i"), at("varHi", "i")
    named = ["&&", local, call("typeToken", "currentToken", "json", 0)]
    fixed = [["var", "valid", call("declareWidth", cell("extent", "i"), cell("viewCells", "owner"),
                                   call("integer", 0), "owner", "json")],
             guard(["!", "valid"], do("error", text("array-size")))]
    shape = [guard("json", do("need", text("["))),
             ["if", named, [["set", length, call("readWord", -2)]], fixed],
             ["if", ["&&", "json", local], [do("need", text(","))],
              [unit("indexUnit", "i", 1), do("need", text("]"))]]]
    string = [guard(["||", ["||", extent, length], index], do("error", text("string-array"))), *enable,
              do("storeBounds", cell("varLo", "i"), cell("varHi", "i"), cell("varUnit", "i"),
                 0, 4096 * 131072, marker, 1)]
    tags = guard(take(","), ["set", at("varUnit", "i"), ["?:", take("null"), 0, call("dimension", 0)]],
                 unit("indexUnit", "i", 1),
                 guard(["&&", ["&&", index, ["!", extent]], ["!", length]], do("error", text("index-unit"))))
    numeric = [["set", low, call("integer", 2)], do("need", delimiter(",", "..")),
               ["set", high, call("integer", 2)], guard([">", low, high], do("error", text("range"))),
               ["if", "json", [tags], [unit("varUnit", "i", 1)]]]
    require(bodies["readRange"] == [
        graph_mode, ["var", "owner", call("cellOwner", "i")],
        guard(["?:", "json", ["||", local, take(",")], take("[")], *shape),
        guard(["&&", local, ["||", "json", take(":")]], ["set", at("typed", "i"), 1],
              ["if", is_string, string, numeric], guard("json", do("need", text("]")), do("need", text(",")))),
        ["return", 0]], "readRange: incorrect extent, cell count or type")
    require(bodies["canonicalUnit"] == [
        ["var", "j", 0], ["var", "total", 0], ["while", more, [
            ["set", "total", call("countFactors", "total", power)], guard(["<", "total", 0], limit), step]],
        guard(["!", "total"], ["return", 0]), do("capture"), ["var", "side", 1], ["var", "written", 0],
        ["while", [">=", "side", -1], [
            ["set", "j", 0], ["while", more, [
                ["var", "times", call("factorCopies", power, "side")],
                ["while", [">", "times", 0], [
                    ["stream", call("put", call("factorPiece", atom, "side", "written"))],
                    ["set", "written", 1], ["set", "times", ["-", "times", 1]]]], step]],
            ["set", "side", ["-", "side", 2]]]], ["return", call("finish")]],
        "incorrect normalized unit output")

    # Only the two input owners reset the count. Each owner parses at
    # most 16 + 16 names, including repeated or cancelled occurrences.
    owners = {"unitPair", "dimension"}
    readers = {"parseFactors", "canonicalUnit"}
    signatures = {"unitPair": ["a", "b", "mode", "at"], "dimension": ["optional"],
                  "parseFactors": ["text", "scaleBy", "at"], "canonicalUnit": ["at"]}
    require({p["proc"]: p["args"] for p in procedures if p["proc"] in signatures} == signatures,
            "incorrect unit factor arguments")
    clients = {state: owners | readers, "atoms": readers, "exponent": readers, "addPower": set(),
               "parseFactors": owners, "canonicalUnit": owners, "factorPiece": {"canonicalUnit"},
               **{name: {"parseFactors"} for name in FACTOR_STEPS}}
    for name, expected in clients.items():
        require({p["proc"] for p in procedures if name in p["uses"]} == expected,
                name + ": unexpected unit factor clients")
    prove_factor_bounds()


def check_registration(functions):
    """The two maps, count and location must all observe the same prior key."""
    from functools import reduce
    rule = contract_rule(functions, ("registerSymbol",), "symbol registration")
    cells = (("forward", 1408, "id"), ("reverse", 65535, "key"),
             ("total", 1408, "id"), ("location", 129048577, "at"))
    fresh = ["==", at("forward"), 0]
    ready = reduce(lambda x, y: ["&&", x, y], (
        ["==", "id", ["+", at("total"), 1]], ["<=", at("forward"), at("total")],
        ["==", at("reverse"), 0], ["==", at("location"), 0]))
    inputs = [[name, [0, limit], [1]] for name, limit, _ in cells]
    inputs.extend([["key", [1, 65535]], ["id", [1, 1408]], ["at", [1, 129048577]]])
    writes = [[name, 0, ["?:", fresh, value, at(name)]] for name, _, value in cells]
    rule("registerSymbol", inputs, [0, 1408], ["?:", fresh, "id", 0], pre=ready, writes=writes)


def check_declarations(procedures):
    """Bind each reservation to the right namespace, name token and source row."""
    from prove_runtime import require
    declarations = {p["proc"]: p for p in procedures if p["proc"] in ("readDeclaration", "graphProcs")}
    require(len(declarations) == 2 and declarations["readDeclaration"]["args"] == ["isIntent"]
            and declarations["graphProcs"]["args"] == ["json"], "missing declaration reader")

    def reservation(row, used, capacity):
        return [["var", row, call("nextIndex", used, capacity)],
                ["if", ["!", row], [["do", call("error", ["text", "limit"])]], []],
                ["var", "at", call("row", "currentToken")], ["var", "name", call("readWord", -2)]]

    def register(prefix, count, row):
        return call("registerSymbol", cell(prefix + "Index", "name"), cell(prefix + "Name", row),
                    count, cell(prefix + "Line", row), "name", row, "at")

    duplicate = [["do", call("issue", "at", ["text", "duplicate"], "name")]]
    def reject(slot):
        return ["if", ["!", slot], duplicate, []]
    used = ["?:", "isIntent", at("ns"), at("nf")]
    require(operations(declarations["readDeclaration"]["body"]) == reservation("id", used, 1409) + [
        ["if", "isIntent", [["set", "id", register("intent", "ns", "id")]],
         [["set", "id", register("fn", "nf", "id")]]],
        reject("id"), ["return", "id"]], "readDeclaration: incorrect symbol registration")
    # Only the buffer arm can publish to the global buffer tables.
    listing = operations(declarations["graphProcs"]["body"])
    branch = ["||", "json", call("readWord", ["text", "buffer"])]
    require(len(listing) == 5 and listing[2][0] == "while" and len(listing[2][2]) == 1
            and listing[2][2][0][:2] == ["if", branch], "graphProcs: incorrect declaration selection")
    arm = listing[2][2][0][2]
    require(arm[1:8] == reservation("b", at("nb"), 513) + [
        ["var", "inserted", 0],
        ["if", ["<", builtin_lookup("name"), 0], [["set", "inserted", register("buf", "nb", "b")]], []],
        reject("inserted")], "graphProcs: incorrect symbol registration")

    clients = {"graphFn": ["f", "s", "f"], "readProcs": ["f"]}
    for proc in procedures:
        name = proc["proc"]
        if "readDeclaration" in proc["uses"] or name in clients:
            sites = [s[1:] for s in graph_statements(proc["body"]) if "readDeclaration" in s[0]]
            require(name in clients and sites == [
                ["set" if name == "graphFn" and key == "f" else "var", key,
                 call("readDeclaration", int(key == "s"))] for key in clients[name]],
                name + ": incorrect declaration namespace")
        if "registerSymbol" in proc["uses"]:
            require(name in declarations, name + ": unexpected symbol registration")


LEX_FUNCTIONS = ("sourceAction", "actionError", "digit", "alpha", "wordByte", "nameStep", "wordMode", "wordError", "scanKind", "documentMode",
                 "symbolWidth", "literalWidth", "memberLength", "memberStep")


def extent_binding():
    # Resolve a length only in the immutable parameter prefix. Its width
    # must be available before classifying the initializer or assigning cells.
    name = "key"
    lookup = call("localIndex", ["slice", "local", "start", 64],
                  at("arity", "f"), name, at("nameSlots", ["/", name, 2]))
    resolution = call("resolveExtent", cell("extent", "i"), cell("lengthSlot", "i"), lookup,
                      ["slice", "declSlot", 0, 8], ["slice", "lower", "base", 8], ["slice", "upper", "base", 8],
                      ["slice", "paramUnit", "base", 8], at("indexUnit", "i"))
    return [["var", name, at("lengthName", "i")], ["if", name, [
        ["do", call("has", "list", name, "at", 1, 0)],
        ["var", "base", ["*", at("spec", "f"), 8]], ["var", "status", resolution],
        ["if", ["!=", "status", ["text", ""]], [["do", call("issue", "at", "status", name)]], []]], []],
        ["var", "width", at("extent", "i")]]


BINDING_FUNCTIONS = ("viewFault", "loanFault", "mentionsResult", "setExtent", "resolveExtent", "prepareLocal", "accessRow", "changeAccess", "saveAccess", "mergeAccess",
                     "localGate", "localInitializer", "placeLocal",
                     "transition", "bindingFault", "beginBinding", "beginExpression", "writeGate", "writeContext", "publishLocal", "requireWrite",
                     "parameterRow", "formalPosition", "viewSlot", "traceSiteId", "operatorClass", "graphTag", "saveDirect", "readyTag", "attachOperand",
                     "operandShape", "operatorType", "referenceScope", "referenceMark",
                     "referenceView", "prec", "operandFloor", "retSlot", "markResult", "recordDependency", "finishEdges",
                     "scanEdge", "edgeStart", "indexEdge", "declareEdge", "indexedEdge", "edgeFault")


def check_binding_rules(functions):
    """Pin the parser and binder to the same numeric signatures and name ranges."""
    from functools import reduce
    rule = contract_rule(functions, BINDING_FUNCTIONS, "binding")
    byte, bit, count = [0, 255], [0, 1], [0, 8]
    chars = [["a", byte], ["b", byte]]

    def either(*parts):
        return reduce(lambda a, b: ["||", a, b], parts)

    def both(*parts):
        return reduce(lambda a, b: ["&&", a, b], parts)

    def cases(items, default):
        for condition, value in reversed(items):
            default = ["?:", condition, value, default]
        return default

    full = [str(-(1 << 63)), str((1 << 63) - 1)]
    minimum, maximum, unit = (at(name, "j") for name in ("minimum", "maximum", "units"))
    descriptor = at("descriptors", "j")
    valid = both([">=", "j", 0], ["==", descriptor, 0], [">=", minimum, 0], [">=", maximum, 1], ["<=", maximum, 1024],
                 either(["==", unit, 0], ["==", unit, "index"]))
    bounds = either(["<", minimum, 0], ["<", maximum, 1], [">", maximum, 1024])
    mismatch = both(["!=", unit, 0], ["!=", unit, "index"])
    rule("setExtent", [["width", [0, 1024], [1]], ["position", [-1, 7], [1]], ["j", [-1, 7]],
                       ["descriptors", [0, DECLARATION_ROWS - 1], [8]], ["minimum", full, [8]], ["maximum", full, [8]],
                       ["units", [0, 65535], [8]], ["index", [0, 65535]]], ["string"],
         cases([(["<", "j", 0], ["text", "unknown-value"]), (["!=", descriptor, 0], ["text", "array-length"]),
                (bounds, ["text", "array-size"]), (mismatch, ["text", "index-unit"])], ["text", ""]),
         writes=[["position", 0, "j"], ["width", 0, ["?:", valid, maximum, at("width")]]], width="i64")
    # Named stack and heap lengths have different upper bounds. A move
    # keeps its sentinel until ownership is obtained from its source.
    signed = [-1048577, 1024]
    width = at("width")
    heap = ["<", width, 0]
    limit = ["?:", heap, 1048576, 1024]
    valid = both(["!=", width, -1048577], [">=", "j", 0], ["==", descriptor, 0],
                 [">=", minimum, 0], [">=", maximum, 1], ["<=", maximum, limit],
                 either(["==", unit, 0], ["==", unit, "index"]))
    bounds = either(["<", minimum, 0], ["<", maximum, 1], [">", maximum, limit])
    rule("resolveExtent", [["width", signed, [1]], ["position", [-1, 7], [1]], ["j", [-1, 7]],
                           ["descriptors", [0, DECLARATION_ROWS - 1], [8]], ["minimum", full, [8]], ["maximum", full, [8]],
                           ["units", [0, 65535], [8]], ["index", [0, 65535]]], ["string"],
         cases([(["<", "j", 0], ["text", "unknown-value"]), (["!=", descriptor, 0], ["text", "array-length"]),
                (bounds, ["text", "array-size"]), (mismatch, ["text", "index-unit"])], ["text", ""]),
         pre=either(*[["==", width, n] for n in (-1048577, -1, 0)]),
         writes=[["position", 0, "j"], ["width", 0, ["?:", valid, ["?:", heap, ["-", maximum], maximum], width]]],
         width="i64")
    marked = ["==", at("marked"), 1]
    too_wide = either(["<", at("lowCell"), -(1 << 31)], [">", at("highCell"), (1 << 31) - 1])
    limit = ["==", "n", 64]

    def default_bound(name, end, narrow):
        return [name, 0, ["?:", marked, at(name), ["?:", ["==", "big", 1], full[end], narrow]]]

    rule("prepareLocal", [["marked", bit, [1]], ["lowCell", full, [1]], ["highCell", full, [1]],
                          ["big", bit], ["reserved", bit], ["home", [0, 63], [1]], ["n", [0, 64]]], ["string"],
         cases([(both(marked, ["==", "big", 0], too_wide), ["text", "range"]),
                (["==", "reserved", 1], ["text", "reserved"]), (limit, ["text", "limit"])], ["text", ""]),
         writes=[["marked", 0, 1], default_bound("lowCell", 0, -(1 << 31)),
                 default_bound("highCell", 1, (1 << 31) - 1),
                 ["home", 0, ["?:", limit, at("home"), "n"]]], width="i64")
    state = [0, 3, "Access"]
    offset = ["+", ["*", "depth", 64], "position"]
    rule("accessRow", [["depth", [0, 47]], ["position", [0, 63]]], [0, 3071],
         both(["==", "result", offset], ["==", ["/", "result", 64], "depth"],
              ["==", ["%", "result", 64], "position"]), full_post=True)
    released, release = ["==", at("prior"), 3], ["==", "sealing", 0]
    scalar = ["==", at("prior"), 0]
    rule("changeAccess", [["prior", state, [1]], ["sealing", bit]], state,
         cases([(either(scalar, released), 0), (release, 3), (["==", at("prior"), 1], 2)], 0),
         writes=["prior", 0, cases([(scalar, 0), (either(released, release), 3)], 2)])

    # A parameter cannot inherit a prior local's access. Only an eligible
    # transfer retains a destination for the dependency check on failure.
    descriptors, pos = [0, DECLARATION_ROWS - 1], [-1, 63]
    access, missing = at("access", "j"), ["<", "j", 0]
    parameter = (["==", descriptor, 0], [">=", descriptor, STATEMENT_ROWS])
    plain, array = ["==", access, 0], ["!=", access, 0]
    setting, closed = ["==", "transfer", 0], ["==", access, 3]
    invalid = either(missing, *parameter, ["?:", ["==", "transfer", 1], plain, array])
    unchanged = either(*parameter, setting, plain)
    rule("transition", [["position", pos, [1]], ["dest", descriptors, [1]], ["access", state, [64]],
                        ["descriptors", descriptors, [64]], ["j", pos], ["transfer", bit], ["sealing", bit]],
         [0, 5], cases([(missing, 1), (setting, ["?:", either(*parameter, array), 2, 0]),
                        (either(*parameter, plain), 3), (closed, 4),
                        (both(["==", "sealing", 1], ["==", access, 2]), 5)], 0),
         writes=[["position", 0, "j"], ["dest", 0, ["?:", invalid, 0, descriptor]],
                 ["access", ["?:", missing, 0, "j"],
                  cases([(missing, at("access")), (unchanged, access), (either(closed, release), 3)], 2)]],
         uses=["ChangeAccess"])
    faults = ("unknown-value", "immutable", "resource", "released")
    rule("bindingFault", [["code", [1, 5]]], ["string"],
         cases([(["==", "code", i], ["text", msg]) for i, msg in enumerate(faults, 1)], ["text", "read-only"]))
    borrowed, tally = both([">=", "descriptor", STATEMENT_ROWS], ["<", "descriptor", FORMAL_ROWS]), at("tally")
    rule("requireWrite", [["tally", [0, 131071], [1]], ["descriptor", descriptors],
                          ["declared", [0, 16]], ["stateCode", [0, 3]]], bit,
         cases([(["==", "descriptor", 0], 0),
                (["<", "descriptor", STATEMENT_ROWS], ["?:", ["==", "stateCode", 1], 1, 0]),
                ([">=", "descriptor", FORMAL_ROWS], 1),
                (["==", "declared", 0], 0)], 1), pre=["<", tally, 131071],
         writes=["tally", 0, ["?:", both(borrowed, ["!=", "declared", 0]), ["+", tally, 1], tally]])

    def named(spelling):
        return ["==", "k", ["text", spelling]]

    # A released local wins over either shape error. Slice index typing
    # takes place between the shape and the interval/unit checks.
    length = [-1048576, 1024]
    released = both(["==", "status", 3], [">", "descriptor", 0], ["<", "descriptor", STATEMENT_ROWS])
    move_error = either(["!=", "k", ["text", "id"]], [">=", "physical", 0], ["==", "descriptor", 0],
                        [">=", "descriptor", STATEMENT_ROWS], ["==", "status", 0])
    invalid = either(both(["!=", "window", "required"], ["!=", "window", ["-", "required"]]),
                     both(["<", "physical", "required"], [">", "physical", ["-", "required"]]))
    wrong_kind = both(["!=", "k", ["text", "at"]], ["!=", "physical", 0])
    rule("viewFault", [["k", ["string"]], ["descriptor", descriptors], ["status", [0, 3]],
                       ["physical", length], ["required", signed], ["window", length]], ["string"],
         cases([(released, ["text", "released"]),
                (["<", "required", 0], ["?:", move_error, ["text", "move-source"], ["text", ""]]),
                ([">", "required", 0], ["?:", invalid, ["text", "array-length"], ["text", ""]]),
                (wrong_kind, ["text", "type"])], ["text", ""]))
    outside = either(["<", "actualLow", "minimum"], [">", "actualHigh", "maximum"])
    # A moved buffer may be written through its new name. Both element
    # ranges must match, while a read-only loan only needs containment.
    unequal = either(["!=", "actualLow", "minimum"], ["!=", "actualHigh", "maximum"])
    wrong_unit = (["!=", "actual", "required"], ["text", "index-unit"])
    moved = cases([(["==", "sameLength", 0], ["text", "move-length"]), wrong_unit,
                   (unequal, ["text", "array-range"])], ["text", ""])
    rule("loanFault", [[name, full] for name in ("actualLow", "actualHigh", "minimum", "maximum")] +
         [["actual", [0, 65535]], ["required", [0, 65535]], ["view", [1, DECLARATION_ROWS - 1]], ["sameLength", bit]], ["string"],
         cases([(["<", "view", STATEMENT_ROWS], moved), (outside, ["text", "array-range"]), wrong_unit],
               ["text", ""]), width="i64")
    heights = ("indexHeight", "valueHeight")
    rule("mentionsResult", [[n, [-64, 64]] for n in heights], bit,
         ["?:", either(*(["<", n, 0] for n in heights)), 1, 0],
         both(*(["!=", n, 0] for n in heights)), uses=["Mentions"])

    # Only equality and logic can preserve the current eligibility for
    # merging signs. A text token also raises the known literal ceiling.
    unordered = either(*(named(op) for op in ("num", "id", "at", "==", "!=", "?:", "!", "&&", "||")))
    reference = either(*(named(op) for op in ("id", "at", "span", "call")))
    overflow = both(["==", "wideMode", 0],
                    either(["<", "payload", -(1 << 31)], [">", "payload", (1 << 31)-1]))
    rule("beginExpression", [["k", ["string"]], ["payload", full], ["wideMode", bit], ["ordered", bit, [1]],
                             ["enabled", bit, [1]], ["known", [0, 65535], [1]]], [-2, 2],
         cases([(named("num"), ["?:", overflow, -1, 0]), (named("text"), 0),
                (named("slice"), -2), (reference, 1)], 2),
         pre=either(["!=", "k", ["text", "text"]], both([">=", "payload", 0], ["<=", "payload", 65535])),
         writes=[["ordered", 0, ["?:", unordered, at("ordered"), 1]],
                 ["enabled", 0, ["?:", named("text"), 1, at("enabled")]],
                 ["known", 0, ["?:", both(named("text"), [">", "payload", at("known")]), "payload", at("known")]]],
         width="i64")
    scope, site = [0, 64], [1, LAST_STATEMENT]
    rule("beginBinding", [["ordered", bit, [1]], ["scope", scope, [1]], ["n", scope],
                          ["k", ["string"]], ["saved", scope, [1]]], bit,
         ["?:", either(named("seal"), named("release")), 1, 0],
         writes=[["ordered", 0, ["?:", either(named("set"), named("while")), 1, at("ordered")]],
                 ["scope", 0, "n"], ["saved", 0, ["?:", named("while"), "n", at("saved")]]])
    zero = ["==", "width", 0]
    writable = either(named("return"), both(named("var"), zero), both(named("set"), ["==", "direct", 1]))
    writable = either(writable, both(["==", "raw", 1], named("do")))
    rule("writeGate", [["root", [0, LAST_STATEMENT], [1]], ["site", site], ["k", ["string"]],
                       ["width", [0, 1024]], ["direct", bit], ["raw", bit]], bit, ["?:", either(named("if"), named("while")), 1, 0],
         writes=["root", 0, ["?:", writable, "site", 0]])
    direct = both(named("set"), ["==", "targetKind", ["text", "id"]])
    writable = either(named("return"), both(named("var"), zero), direct)
    rule("localGate", [["root", [0, LAST_STATEMENT], [1]], ["site", site], ["k", ["string"]],
                       ["width", signed], ["targetKind", ["string"]]], bit,
         ["?:", either(named("if"), named("while")), 1, 0], writes=["root", 0, ["?:", writable, "site", 0]])
    invalid = both(["!=", "width", 0], ["!=", "width", -1048577],
                   either(["!=", "kind", ["text", "num"]], ["!=", "payload", 0]))
    rule("localInitializer", [["countSlots", scope], ["width", signed], ["kind", ["string"]], ["payload", full]],
         bit, ["?:", either(["==", "countSlots", 0], invalid), 0, 1], width="i64")
    rule("writeContext", [["writes", [0, 8]], ["site", [0, LAST_STATEMENT]], ["rootId", [0, 262143]],
                          ["expr", [1, 262143]]], [-1, LAST_STATEMENT],
         ["?:", ["==", "writes", 0], 0, ["?:", either(["==", "site", 0], ["!=", "rootId", "expr"]), -1, "site"]])
    cells, index = [0, 1024, "Cells"], ["-", "sizeInSlots", 1]
    end, peak = ["+", "used", "width"], at("cellPeak")
    grows = both([">", "width", 0], ["<=", end, 1024], [">", end, peak])
    rule("publishLocal", [["declared", descriptors, [64]], ["access", state, [64]], ["offsetCell", cells, [1]],
                          ["cellPeak", cells, [1]], ["sizeInSlots", [1, 64]], ["width", cells],
                          ["i", site], ["used", cells]], [-1, 1024, "Cells"], ["?:", [">", end, 1024], -1, end],
         writes=[["declared", index, "i"], ["access", index, ["?:", zero, 0, 1]],
                 ["offsetCell", 0, ["?:", zero, at("offsetCell"), "used"]],
                 ["cellPeak", 0, ["?:", grows, end, peak]]], width="i64", uses=["ReserveCells"])
    # Transfers preserve the original descriptor and permissions, then
    # invalidate the donor. Only a stack allocation consumes frame space.
    move = ["==", "width", -1048577]
    no_frame = ["<=", "width", 0]
    src, access = at("declared", "site"), at("access", "site")
    eligible = both(["<", "site", index], [">", src, 0], ["<", src, STATEMENT_ROWS],
                    either(["==", access, 1], ["==", access, 2]))
    other = ["?:", ["==", "sizeInSlots", 1], 63, 0]
    rule("placeLocal", [["declared", descriptors, [64]], ["access", state, [64]], ["offsetCell", cells, [1]],
                        ["cellPeak", cells, [1]], ["sizeInSlots", [1, 64]], ["width", [*signed, "Cells"]],
                        ["site", [0, LAST_STATEMENT]], ["used", cells]], [-1, 1024, "Cells"],
         ["?:", no_frame, "used", ["?:", [">", end, 1024], -1, end]],
         pre=["?:", move, eligible, [">", "site", 0]],
         writes=[["declared", index, ["?:", move, src, "site"]],
                 ["access", index, ["?:", move, access, ["?:", zero, 0, 1]]],
                 ["access", ["?:", move, "site", other], ["?:", move, 3, at("access", other)]],
                 ["offsetCell", 0, ["?:", no_frame, at("offsetCell"), "used"]],
                 ["cellPeak", 0, ["?:", grows, end, peak]]], width="i64", uses=["ReserveCells"])
    cursor = [["j", [0, 63]], ["first", count], ["limit", [1, 64]]]
    visible = both(["<=", "first", "j"], ["<", "j", "limit"])
    advance = ["+", "j", 1]
    bound = ["<=", "result", "limit"]
    rule("saveAccess", [["saved", state, [1]], ["active", state, [1]], ["restore", bit], *cursor], [1, 64],
         both(["==", "result", advance], [">", "result", "first"], bound), pre=visible, full_post=True,
         writes=[["saved", 0, at("active")], ["active", 0, ["?:", ["==", "restore", 1], at("saved"), at("active")]]])
    conflict = both(["==", "exitsA", 0], ["==", "exitsB", 0], ["!=", "a", at("b")])
    address = ["+", ["*", "owner", 64], "j"]
    decoded = both(["==", ["/", ["-", "result"], 64], "owner"], ["==", ["%", ["-", "result"], 64], "j"])
    rule("mergeAccess", [["a", state], ["b", state, [1]], ["exitsA", bit], ["exitsB", bit],
                         *cursor, ["owner", [1, 1408]]], [-90175, 64],
         both(["==", "result", ["?:", conflict, ["-", address], advance]], ["?:", ["<", "result", 0], decoded, bound]),
         pre=visible, full_post=True, writes=["b", 0, ["?:", ["==", "exitsB", 1], "a", at("b")]])

    def pair(head, tail="\0"):
        return both(*(either(*[["==", key, ord(c)] for c in options])
                      for key, options in zip("ab", (head, tail))))

    less, equal = pair("<>", "\0="), pair("!=", "=")
    rule("prec", chars, [0, 7], cases([(pair("|", "|"), 2), (pair("&", "&"), 3),
         (pair("=!", "="), 4), (less, 5), (pair("+-"), 6), (pair("*/%"), 7)], 0))
    floor = cases([([">=", "priority", "threshold"], ["+", "priority", 1]),
                   (both(["==", "conditional", 1], ["==", "threshold", 1]), 1)], 0)
    rule("operandFloor", [["priority", [0, 7]], ["threshold", [1, 8]], ["conditional", bit]], count,
         both(["==", "result", floor], either(["<=", "result", 1], [">", "result", "threshold"])),
         pre=both(["!=", "priority", 1], either(["==", "conditional", 0], ["==", "priority", 0])),
         full_post=True)
    rule("operatorClass", chars, [0, 7], cases([(pair("?", ":"), 1),
         (either(pair("&", "&"), pair("|", "|")), 2), (either(less, equal), 3),
         (pair("+*/%"), 4), (pair("!"), 5), (pair("-"), 6), (pair("#"), 7)], 0), uses=["Precedence"])

    # Group the exact graph spellings according to the byte table above.
    spellings = (("?:",), ("&&", "||"), ("<", ">", "<=", ">=", "!=", "=="),
                 ("+", "*", "/", "%"), ("!",), ("-",), ("#",))
    classes = [(either(*(named(k) for k in group)), i) for i, group in enumerate(spellings, 1)]
    rule("graphTag", [["k", ["string"]]], [0, 11],
         cases([(named("text"), 11), (named("call"), 8), (named("at"), 9),
                (either(named("slice"), named("span")), 10), *classes], 0))

    def tag(n):
        return ["==", "family", n]

    def width(n):
        return ["==", "width", n]

    binary = either(both([">=", "family", 2], ["<=", "family", 4]), tag(6), tag(10))
    normal = either(both(tag(1), width(3)), both(either(tag(5), tag(7), tag(9)), width(1)), both(binary, width(2)))
    rule("operandShape", [["family", [0, 10]], ["width", count], ["graphInput", bit]], [0, 3],
         cases([(tag(8), 1), (both(tag(6), width(1)), 2),
                (both(tag(9), ["==", "graphInput", 0], width(2)), 3), (normal, 1)], 0))

    # Direct operands must cover a nonempty prefix of the three slots
    # in postorder and end at the latest allocated node.
    node, maybe = [1, 262143], [0, 262143]
    first = ["-", "first"]
    unary, binary_only = ["==", "second", 0], ["==", "third", 0]
    finish = ["?:", binary_only, ["==", "second", "latest"], both(["<", "second", "third"], ["==", "third", "latest"])]
    order = ["?:", unary, both(binary_only, ["==", first, "latest"]), both(["<", first, "second"], finish)]
    rule("saveDirect", [["cells", maybe, [3]], ["first", [-262143, -1]], ["second", maybe],
                        ["third", maybe], ["latest", node]], [1, 3], ["?:", binary_only, ["?:", unary, 1, 2], 3],
         pre=both(*[["==", at("cells", i), 0] for i in range(3)], order),
         writes=[["cells", i, value] for i, value in enumerate((first, "second", "third"))])

    # A signed height also records references to result. An excessive
    # child height rejects the attachment without publishing any cell.
    size, height, sub = at("sizeCell"), at("levelCell"), "subHeight"
    tall = either(["==", sub, -64], ["==", sub, 64])

    def negative(h, s):
        return ["?:", ["<", h, s], h, ["-", s, 1]]

    merged = ["?:", ["<", height, 0],
              ["?:", ["<", sub, 0], negative(height, sub), negative(height, ["-", sub])],
              ["?:", ["<", sub, 0], negative(["-", height], sub),
               ["?:", [">", height, sub], height, ["+", sub, 1]]]]
    writes = [[key, 0, ["?:", tall, at(key), value]] for key, value in
              (("edgeCell", "operand"), ("levelCell", merged), ("sizeCell", ["+", size, 1]))]
    rule("attachOperand", [["sizeCell", count, [1]], ["levelCell", [-64, 64], [1]], ["edgeCell", maybe, [1]],
                           ["parentNode", node], ["lastNode", node], ["operand", node],
                           [sub, [-64, 64]], ["offset", [8, 2097151]]], maybe,
         both(["==", "result", ["?:", tall, 0, "parentNode"]], either(["==", "result", 0], ["<", "operand", "result"])),
         pre=both(["!=", height, 0], ["!=", sub, 0], ["==", "parentNode", "lastNode"],
                  ["<", "operand", "parentNode"], ["<", size, 8],
                  ["==", "offset", ["+", ["*", "parentNode", 8], size]], ["==", at("edgeCell"), 0]),
         writes=writes, full_post=True)

    def form(*codes):
        return either(*[["==", "form", code] for code in codes])

    slice_width = both(either(form(-9), both(form(10), ["==", "kind", "sliceName"])), width(2))
    literal = both(["==", "literal", 1], [">=", "extentValue", 1], ["<=", "extentValue", 1024])
    two = either(both([">=", "form", 2], ["<=", "form", 4]), form(6), form(10), form(-10))
    rest = either(both(form(1), width(3)), both(form(5, 7, 9, -9), width(1)), both(two, width(2)))
    spelling = [1, 65535]
    rule("readyTag", [["kind", spelling], ["form", [-10, 10]], ["width", count], ["literal", bit],
                      ["extentValue", full], ["negative", spelling], ["sliceName", spelling]], [-1, 65535],
         cases([(form(8, -8), "kind"), (both(form(6), width(1)), "negative"),
                (slice_width, ["?:", literal, "sliceName", -1]), (rest, "kind")], 0),
         pre=either(["<=", "form", -8], [">", "form", 0]), uses=["OperandShape"], width="i64")
    signatures = [(1, 3, 4, 0), (1, 3, 7, 1), (2, 2, 3, 1), (3, 2, 0, 1),
                  (4, 2, 0, 0), (5, 1, 1, 1), (6, None, 0, 0), (7, 1, 0, 0)]
    types = [(both(tag(k), width(n) if n else either(width(1), width(2)), ["==", "flags", mask]), result)
             for k, n, mask, result in signatures]
    rule("operatorType", [["family", [0, 7]], ["width", count], ["flags", byte]], [-1, 1],
         cases(types, -1), uses=["OperandShape"])

    ctx, params, nodes = ["ctx", [-65536, 45087]], ["params", count], ["nodes", [1, 32]]
    total = ["+", "params", "nodes"]
    from prove_runtime import require
    result = next(f for f in functions if f["fn"] == "retSlot")
    require(result.get("unverified") is False and result["inputs"] == [params, nodes] and
            result["output"] == [0, 39] and not result["uses"] and result.get("requires") is None and
            result["ensures"] == ["==", ["+", "result", 1], total], "retSlot: incorrect binding contract")
    body = [">", "ctx", 0]
    rule("referenceScope", [ctx, params, nodes, ["active", [0, 64]], ["bare", bit]], [0, 64],
         ["?:", ["<", "ctx", -1], "active", ["?:", both(body, ["==", "bare", 1]), ["-", total, 1], "params"]])
    rule("referenceMark", [ctx, ["invoked", bit], ["position", [-1, 63]]], [1, 65],
         ["?:", both(body, ["==", "invoked", 0]), ["+", "position", 2], 1])
    # The same rows are shared by the parser, binder and import cache.
    # Check the mathematical rules independently of the compiler's lock.
    row, field, mark = [1, 65535], [0, 65535], [0, 1408]
    first, stop = ["first", row], ["stop", row]
    position, declared = ["position", row], ["declared", field]
    successor = ["+", "position", 1]
    cursor = at("cursorCell")
    rule("finishEdges", [["cursorCell", field, [1]], first, stop, ["terminal", field], ["marker", mark]], row,
         both(["==", "result", "first"], [">", "result", cursor], ["<=", "result", "stop"]),
         both(["==", "first", ["+", cursor, 1]], ["<", "first", ["+", "stop", 1]],
              ["==", "terminal", 0], ["==", "marker", 0]), ["cursorCell", 0, "stop"], full_post=True)
    empty = ["==", "declared", 0]
    hit = either(both(["==", "requested", 0], ["==", "binding", 0]), ["==", "requested", "declared"])
    indexed = both(["!=", "requested", 0], [">=", "position", ["+", "first", 8]])
    cached = both(["!=", "requested", 0], ["==", "cached", "first"])
    scan = cases([(cached, -65536), (empty, 0), (indexed, -65535), (hit, ["-", "position"])], successor)
    rule("scanEdge", [first, position, declared, ["requested", field], ["binding", mark], ["cached", field]], [-65536, 65535],
         both(["==", "result", scan], either(["!=", "result", -65535], ["<=", "first", 65526])),
         both(["<", "first", successor], ["?:", empty, ["==", "binding", 0], ["<", "position", 65535]]),
         full_post=True)
    rule("edgeStart", [["probe", [-65536, 0]], ["first", field]], [0, 65526],
         ["?:", ["==", "probe", -65535], "first", 0],
         either(["!=", "probe", -65535], both([">", "first", 0], ["<=", "first", 65526])))
    bound = at("binding")
    closing, lookup = ["==", "requested", 0], [">", "requested", 0]
    sentinel = ["==", "position", 0]
    absent, before = ["==", "first", 0], ["<", "position", "first"]
    wrong = ["!=", "declared", "requested"]
    preserve = either(sentinel, absent, before, empty, wrong, ["<=", "reference", 0], ["!=", bound, 0])
    miss = cases([(either(["!=", "declared", 0], ["!=", bound, 0]), -3), ([">", "reference", 0], -1)], 0)
    accepted = either(["==", "reference", -1], ["==", bound, 0], ["==", bound, "reference"])
    rule("recordDependency", [["binding", mark, [1]], declared, ["requested", field], ["reference", [-1, 1408]],
                              ["position", [0, 65534]], ["first", field]], [-3, 65534],
         cases([(sentinel, miss), (either(absent, before, empty), -3), (closing, -2), (wrong, -3),
                (accepted, "position")], -1),
         either(both(closing, ["==", "reference", 0]), both(lookup, ["!=", "reference", 0])),
         writes=["binding", 0, ["?:", preserve, bound, "reference"]])
    rule("edgeFault", [["status", [-3, -1]]], ["string"],
         cases([(["==", "status", -1], ["text", "missing-dependency"]),
                (["==", "status", -2], ["text", "unused-dependency"])], ["text", "internal-edge"]))
    packed, owner = [0, (1 << 32) - 1], ["owner", bit]
    positions = ["positions", packed, [1]]
    low, high = ["%", at("positions"), 65536], ["/", at("positions"), 65536]
    local = ["+", ["*", high, 65536], "position"]
    outer = ["+", ["*", "position", 65536], low]
    rule("indexEdge", [positions, owner, ["position", [1, 65534]]], [2, 65535], successor,
         writes=["positions", 0, ["?:", ["==", "owner", 1], outer, local]], width="i64")
    duplicate, full = [">=", low, "first"], ["==", "position", 65535]
    rejected = either(duplicate, full)
    rule("declareEdge", [positions, ["entry", field, [1]], first, position, ["key", row]], [-1, 65535],
         cases([(duplicate, -1), (full, 0)], successor),
         both(["==", at("entry"), 0], ["<", "first", successor], ["<", low, "position"]),
         [["entry", 0, ["?:", rejected, 0, "key"]], ["positions", 0, ["?:", rejected, at("positions"), local]]],
         width="i64")

    publish = ["==", "probe", -65535]
    last = ["+", "owner", 2]
    end = ["?:", publish, "stop", at("active", last)]
    valid = both([">", "first", 0], ["==", at("active", "owner"), "first"], ["<", "first", at("active", last)])

    def inside(operator):
        candidate = [operator, "packed", 65536]
        return ["?:", both(["<=", "first", candidate], ["<", candidate, end]), candidate, 0]

    rule("indexedEdge", [["packed", packed], owner, ["first", field], ["active", field, [4]],
                         ["probe", [-65536, 0]], ["stop", field]], [0, 65534],
         cases([([">=", "probe", -65534], ["-", "probe"]), (["==", "owner", 0], inside("%"))], inside("/")),
         both(["?:", publish, both([">", "first", 0], ["<", "first", "stop"]), ["==", "stop", 0]],
              either(["!=", "probe", -65536], valid)),
         [["active", "owner", ["?:", publish, "first", at("active", "owner")]], ["active", last, end]], width="i64")
    rule("parameterRow", [["position", [8, 1409 * 8 - 1]]], [STATEMENT_ROWS + 8, FORMAL_ROWS - 1],
         both(["==", "result", ["+", "position", STATEMENT_ROWS]],
              ["==", ["-", "result", STATEMENT_ROWS], "position"], [">", "result", LAST_STATEMENT]), full_post=True)
    local = both([">=", "descriptor", STATEMENT_ROWS + 8], ["<", "descriptor", FORMAL_ROWS])
    rule("formalPosition", [["descriptor", [1, DECLARATION_ROWS - 1]]], [0, 1409 * 8 - 1],
         ["?:", local, ["-", "descriptor", STATEMENT_ROWS], 0],
         either(["<=", "descriptor", LAST_STATEMENT], [">=", "descriptor", STATEMENT_ROWS + 8]))
    rule("viewSlot", [["specId", [1, 1408]], ["position", [0, 7]], ["width", [0, 1024]]],
         [0, FORMAL_ROWS - 1], ["?:", ["==", "width", 0], 0,
         ["+", ["+", STATEMENT_ROWS, ["*", "specId", 8]], "position"]], uses=["ParameterRow"])
    sites, next_site = at("siteCount"), ["+", at("siteCount"), 1]
    rule("traceSiteId", [["siteCount", [0, LAST_SITE], [1]], ["parent", [0, LAST_SITE]]], [1, LAST_SITE],
         both(["==", "result", next_site], [">", "result", "parent"]),
         both(["<=", "parent", sites], ["<", sites, LAST_SITE]), ["siteCount", 0, next_site], full_post=True)
    rule("referenceView", [ctx, params, ["position", [0, 63]], ["descriptor", [0, DECLARATION_ROWS - 1]]], [0, DECLARATION_ROWS - 1],
         ["?:", both([">=", "ctx", -1], [">=", "position", "params"]), 0, "descriptor"])
    symbol, full = [1, 65535], [str(-(1 << 63)), str((1 << 63) - 1)]
    tags = ("identifier", "indexTag", "spanTag")
    read = either(*[["==", "kind", tag] for tag in tags])
    marked = ["?:", both(read, ["==", "payload", "resultName"]), ["-", "kind"], "kind"]
    magnitude = ["?:", ["<", "result", 0], ["-", "result"], "result"]
    rule("markResult", [["kind", symbol], ["payload", full], *[[t, symbol] for t in tags], ["resultName", symbol]],
         [-65535, 65535], both(["==", "result", marked], ["==", magnitude, "kind"]), width="i64", full_post=True)


def check_lex_rules(functions):
    """Describe accepted bytes independently of token storage and text IDs."""
    from functools import reduce
    rule = contract_rule(functions, LEX_FUNCTIONS, "lexical")
    bit, byte = [0, 1], [0, 255]

    def either(*parts):
        return reduce(lambda a, b: ["||", a, b], parts)

    def word(name):
        return ["==", "k", ["text", name]]

    safe = ["==", "safe", 1]
    head = either(*(word(name) for name in ("if", "while", "var", "return")),
                  ["&&", ["&&", safe, word("assert")], ["==", "destination", 0]],
                  ["&&", ["==", "following", 1], ["?:", safe, either(word("seal"), word("release")), word("stream")]])
    context = [["k", ["string"]], ["safe", bit]]
    rule("sourceAction", [*context, ["following", [0, 7]], ["destination", bit]], bit, ["?:", head, 1, 0])
    invoke = either(word("do"), ["&&", ["&&", ["==", "safe", 0], ["==", "json", 1]], word("stream")])
    valid = either(["==", "json", 0], word("var"), word("set"), word("return"),
                   ["&&", safe, either(word("seal"), word("release"), word("assert"))])
    empty = ["text", ""]
    rule("actionError", [*context, ["json", bit], ["invoked", bit]], ["string"],
         ["?:", invoke, ["?:", ["==", "invoked", 1], empty, ["text", "statement"]],
          ["?:", valid, empty, ["text", "action"]]])

    def one_of(name, chars):
        return either(*[["==", name, ord(c)] for c in chars])

    def between(start, end):
        return ["&&", ["<=", ord(start), "c"], ["<=", "c", ord(end)]]

    digit = between("0", "9")
    underscore = one_of("c", "_")
    upper, lower = between("A", "Z"), between("a", "z")
    alpha = either(underscore, upper, lower)
    char = [["c", byte]]
    rule("digit", char, bit, ["?:", digit, 1, 0])
    rule("alpha", char, bit, ["?:", alpha, 1, 0])
    uses = ["IdentifierStart", "Digit"]
    rule("wordByte", char, bit, ["?:", either(underscore, digit, upper, lower), 1, 0], uses=uses)
    subsequent_digit = ["&&", ["&&", [">", "used", 0], digit[1]], digit[2]]
    invalid = ["||", ["==", "used", 0], ["&&", ["==", "quoted", 1], ["!=", "c", 0]]]
    rule("nameStep", [["used", [0, 63]], *char, ["quoted", bit]], [-3, 63],
         ["?:", ["||", alpha, subsequent_digit], ["?:", ["==", "used", 63], -3, ["+", "used", 1]],
          ["?:", invalid, -2, -1]], uses=["IdentifierStart", "WordByte"])
    name = ["==", "request", -2]
    bare = ["&&", name, ["==", "json", 0]]
    rule("wordMode", [["request", [-2, 65535]], ["json", [0, 2]], ["kind", [0, 7]]], [-5, 0],
         ["?:", [">=", "request", 0], -1, ["?:", bare, ["?:", ["==", "kind", 1], -1, -4],
          ["?:", ["!=", "kind", 3], -5, ["?:", name, 0, -1]]]])
    rule("wordError", [["code", [-5, -1]]], ["string"],
         ["?:", ["==", "code", -1], ["text", "unexpected-eof"],
          ["?:", ["==", "code", -4], ["text", "expected-name"],
           ["?:", ["==", "code", -5], ["text", "graph-string"], ["text", "identifier"]]]])
    kind = ["?:", one_of("c", '"'), 3, ["?:", digit, 2, ["?:", alpha, 1, 4]]]
    rule("scanKind", char, [-1, 4], ["?:", one_of("c", "\n"), -1,
                                    ["?:", one_of("c", "\t\r "), 0, kind]], uses=uses)
    rule("documentMode", [["prior", [0, 2]], *char], [0, 2],
         ["?:", ["!=", "c", ord("{")], 1, ["?:", ["==", "prior", 1], 0, 2]])

    def pair(a, b):
        return ["&&", one_of("a", a), one_of("b", b)]

    graph = ["==", "mode", 2]
    sign = ["&&", ["&&", one_of("a", "-"), graph], either(["<", "b", ord("0")], [">", "b", ord("9")])]
    double = either(pair("=!<>", "="), pair("|", "|"), pair("&", "&"), pair(".", "."), pair("-", ">"))
    rule("symbolWidth", [["a", byte], ["b", byte], ["mode", [1, 2]]], [-1, 2],
         ["?:", pair("/", "/"), ["?:", graph, -1, 0], ["?:", sign, -1, ["?:", double, 2, 1]]])
    invalid = either(["==", "decoded", 4096], ["<", "c", 32], one_of("c", '"'))
    escape = ["?:", one_of("afterByte", '"\\nrt'), 2, 0]
    rule("literalWidth", [*char, ["afterByte", byte], ["decoded", [0, 4096]]], [0, 2],
         ["?:", invalid, 0, ["?:", ["!=", "c", ord("\\")], 1, escape]])

    def extension(suffix):
        n = ["#", "name"]
        end = ["span", "name", ["-", n, len(suffix)], n]
        return ["?:", ["&&", [">", n, len(suffix)], ["==", end, ["text", suffix]]], n, 0]

    rule("memberLength", [["name", ["string"]], ["baseline", bit]], [0, 4096],
         ["?:", ["==", "baseline", 1], extension(".json"), extension(".cl")])
    invalid = either(["<", "c", 32], one_of("c", ":"), one_of("c", "\\"),
                     ["&&", ["==", "first", 1], one_of("c", "./")])
    rule("memberStep", [["first", bit], *char], [-1, 1],
         ["?:", invalid, -1, ["?:", one_of("c", "/"), 1, 0]])


def check_cursor_contracts(functions):
    """Pin the cursor and node contracts used by the two parser front ends."""
    from prove_runtime import require

    check_binding_rules(functions)
    check_loan_rules(functions)
    check_lex_rules(functions)
    specs = {f["fn"]: f for f in functions if f["fn"] in TOKEN_FUNCTIONS}
    require(set(specs) == set(TOKEN_FUNCTIONS), "missing token cursor contracts")

    def contract(name, inputs, output, uses, result, updates=None):
        f = specs[name]
        require(f.get("unverified") is False and f.get("arithmetic") == "i64"
                and f["inputs"] == inputs and f["output"] == output and f["uses"] == uses
                and f.get("requires") is None and f.get("updates") == updates
                and f.get("ensures") == ["==", "result", result], name + ": incorrect cursor contract")

    index, word = [0, 1048575], [524288, 67658620665855]
    pos, cur = ["position", index, [1]], ["current", word, [1]]
    header = ["/", at("current"), 65536]
    kind, spelling = ["%", header, 8], ["%", at("current"), 65536]
    stop = ["||", ["==", kind, 0], ["==", at("position"), index[1]]]
    contract("nextToken", [pos, cur], index, ["TokenKind"],
             ["?:", stop, at("position"), ["+", at("position"), 1]])
    contract("setToken", [pos, ["current", [0, word[1]], [1]], ["index", index], ["word", word]],
             [0, 65535], [], spelling, [["position", 0, "index"], ["current", 0, "word"]])
    contract("row", [cur], [1, 129048577], ["TokenPosition"], ["/", header, 8])
    matches = ["&&", ["==", kind, ["?:", ["==", "json", 1], 3, 1]],
               ["||", ["==", "keyword", 0], ["==", spelling, "keyword"]]]
    contract("typeToken", [cur, ["json", [0, 1]], ["keyword", [0, 65535]]], [0, 1],
             ["TokenKind", "TokenText"], ["?:", matches, 1, 0])
    contract("peek", [cur, ["marker", [1, 65535]]], [0, 65535], ["TokenKind", "TokenText"],
             ["?:", ["==", kind, 3], "marker", spelling])

    # Quoted text cannot start the buffer or procedure section.
    key = [1, 65535]
    ordinary = ["&&", ["!=", spelling, 0], ["!=", spelling, "bufferKey"]]
    not_raw = ["||", ["!=", spelling, "skipKey"], ["!=", ["%", "following", 65536], "procKey"]]
    pure = ["||", ["==", kind, 3], ["&&", ordinary, not_raw]]
    contract("sourceSection", [cur, ["following", word], ["bufferKey", key], ["skipKey", key], ["procKey", key]],
             [0, 1], ["TokenKind", "TokenText"], ["?:", pure, 1, 0])

    # Scan errors take priority over EOF and a failed probe. All three
    # keep the cursor and the offending word together for diagnostics.
    failed = ["<", "scan", -1]
    mismatch = ["&&", [">", "expected", 0], ["||", ["==", kind, 3], ["!=", spelling, "expected"]]]
    hold = ["||", ["||", ["||", failed, stop[1]], stop[2]], mismatch]
    accepted = ["?:", ["<=", "expected", 0], spelling, 1]
    response = ["?:", failed, "scan", ["?:", mismatch, 0, ["?:", stop, -1, accepted]]]
    contract("pop", [pos, cur, ["following", word], ["expected", [-2, 65535]], ["scan", [-5, -1]]], [-5, 65535],
             ["NextToken", "TokenKind", "TokenText"], response,
             [["position", 0, ["?:", hold, at("position"), ["+", at("position"), 1]]],
              ["current", 0, ["?:", hold, at("current"), "following"]]])

    # Pin both the per-owner index and the full-table no-op. In particular,
    # a zero result must leave the last line intact for diagnostics.
    node = next((f for f in functions if f["fn"] == "node"), None)
    used = at("used")
    full = ["==", used, 32]
    slots = ["+", ["*", "owner", 32], used]
    require(node and node.get("unverified") is False and node.get("uses") == []
            and node["inputs"] == [["owner", [1, 1408]], ["used", [0, 32], [1]],
                                   ["lines", [0, 129048577], [32]], ["position", [1, 129048577]]]
            and node["output"] == [0, 45087] and node.get("requires") is None
            and node.get("updates") == [
                ["lines", ["?:", full, 31, used], ["?:", full, at("lines", 31), "position"]],
                ["used", 0, ["?:", full, 32, ["+", used, 1]]]]
            and node.get("ensures") == ["&&", ["==", "result", ["?:", full, 0, slots]],
                ["||", ["==", "result", 0], ["&&", ["==", ["/", "result", 32], "owner"],
                                              ["==", ["%", "result", 32], used]]]],
            "incorrect dataflow node contract")


def name_scan(source, start=None, cursor=None, initial=0):
    """Bind the verified step to the same byte offset on every iteration."""
    offset = cursor or "used"
    move = [["set", cursor, ["+", start, "used"]]] if cursor else []
    advance = call("nameStep", "used", call("byte", source, offset), int(cursor is None))
    return [["var", "used", initial], ["while", [">=", "used", 0], [*move, ["set", "used", advance]]]]


def check_lexer(bodies):
    """Check source offsets, token categories, line transitions and quote boundaries."""
    from prove_runtime import require

    def guard(test, *body):
        return ["if", test, list(body), []]

    def issue(code, detail):
        return ["do", call("issue", "lineNo", ["text", code], ["text", detail])]

    def store(category, spelling):
        return ["set", at("tokens", "n"), call("encodeToken", "lineNo", category, spelling)]

    def byte(index):
        return call("byte", "src", index)

    line = call("sourcePosition", "file", "lineIndex")
    more = ["set", "i", ["+", "i", 1]]
    current = byte("i")
    bom = ["&&", ["&&", ["==", byte(0), 239], ["==", byte(1), 187]], ["==", byte(2), 191]]
    space = guard(["<", "category", 0], ["set", "lineIndex", ["+", "lineIndex", 1]], ["set", "lineNo", line])
    start = guard(["==", "n", "start"], ["set", "mode", call("documentMode", "mode", "c")],
                  guard(["!", "mode"], issue("syntax", "graph comment")))
    width = ["var", "width", ["?:", ["==", "category", 4], call("symbolWidth", "c", current, "mode"), 1]]
    comment = ["while", ["&&", current, ["!=", current, 10]], [more]]
    after = ["?:", ["==", "ch", 92], byte(["+", "i", 1]), 0]
    step = call("literalWidth", "ch", after, "decoded")
    size = ["-", "i", "a"]
    text = [["var", "decoded", 0], ["var", "ch", current],
            ["while", ["!=", "ch", 34], [
                ["var", "step", step], guard(["!", "step"], issue("syntax", "string")),
                ["set", "i", ["+", "i", "step"]], ["set", "decoded", ["+", "decoded", 1]],
                ["set", "ch", current]]],
            ["set", "spelling", call("decode", call("part", "src", ["+", "a", 1], ["-", size, 1]))], more]
    name = [*name_scan("src", "a", "i", 1), guard(["<", "used", -1], issue("limit", "name"))]
    other = ["if", ["==", "category", 2], [["while", call("digit", current), [more]]],
             [["set", "i", ["+", "a", "width"]]]]
    plain = [["if", ["==", "category", 1], name, [other]], ["set", "spelling", call("part", "src", "a", size)]]
    limit = issue("limit", "tokens")
    emit = [guard([">=", "n", 1048575], limit), ["var", "spelling", 0],
            ["if", ["==", "category", 3], text, plain], store("category", "spelling"), ["set", "n", ["+", "n", 1]]]
    active = [start, width, guard(["<", "width", 0], issue("syntax", "graph punctuation")),
              ["if", ["!", "width"], [comment], emit]]
    scan = [["var", "a", "i"], ["var", "c", current], more, ["var", "category", call("scanKind", "c")],
            ["if", ["<=", "category", 0], [space], active]]
    require(bodies["lex"] == [
        ["var", "i", 0], ["var", "lineIndex", 1], ["var", "lineNo", line],
        ["var", "n", "start"], guard([">", "n", 1048575], limit), guard(bom, ["set", "i", 3]),
        ["var", "end", call("len", "src")], ["var", "mode", 0], ["while", ["<", "i", "end"], scan],
        store(0, 0), ["return", "n"]], "lex: incorrect token scan")

    token = at("currentToken")
    mode = call("wordMode", "request", at("wire"), call("tokenKind", token))
    require(bodies["readWord"][:2] == name_scan(call("tokenText", token), initial=mode),
            "readWord: incorrect identifier validation")


def check_token_requests(procedures):
    """Check explicit zero reads, negative word commands and syntax probes."""
    from prove_runtime import require

    read = call("readWord", 0)
    consume = ["do", read]
    reads = {
        "integer": [consume], "bounds": [consume], "readRange": [consume],
        "primary": [consume, ["return", call("make", ["text", "text"], read, "at")]],
        "parseExpr": [["var", "k", read]], "procBlock": [["set", "k", read]],
    }

    def requests(expr):
        if isinstance(expr, list) and expr[:1] != ["text"]:
            if expr[:1] == ["call"] and expr[1] in ("readWord", "need"):
                yield expr
            for child in expr:
                yield from requests(child)

    def syntax(expr):
        return isinstance(expr, list) and (expr[:1] == ["text"] and bool(expr[1]) or
            expr[:1] == ["?:"] and syntax(expr[2]) and syntax(expr[3]))

    for proc in procedures:
        if not {"readWord", "need"}.intersection(proc["uses"]):
            continue
        name = proc["proc"]
        explicit = []
        # Each delimiter variable selects between two nonempty literals.
        delimiter = {"readParams": "end", "readOperands": "close", "readProcs": "close"}.get(name)
        for statement in graph_statements(proc["body"]):
            step = statement[1:3] if statement[1] in ("if", "while") else statement[1:]
            if delimiter and step[0] in ("var", "set") and step[1] == delimiter:
                # The invalid graph tag exits with error before using a delimiter.
                valid = step[2]
                if name == "readOperands":
                    require(isinstance(valid, list) and valid[:2] == ["?:", "form"]
                            and valid[3:] == [call("error", ["text", "operator"])],
                            "incorrect graph operator rejection")
                    valid = valid[2]
                require(step[0] == "var" and syntax(valid), name + ": incorrect closing delimiter")
            for request in requests(step):
                if request == read:
                    explicit.append(step)
                else:
                    require(syntax(request[2]) or delimiter and request[2] == delimiter or
                            name in WORD_INPUTS and request[1] == "readWord" and request[2] in (-1, -2) or
                            name == "need" and request == call("readWord", "s") or
                            name == "field" and request == call("need", "lead"), name + ": invalid syntax request")
        require(explicit == reads.pop(name, []), name + ": incorrect unconditional token reads")
    require(not reads, "missing unconditional token reader")


def check_members(procedures, bodies, buffers):
    """Check each member before storing it, including both baseline paths."""
    from prove_runtime import require
    from prove_strings import prove_member_scan
    prove_member_scan()
    require(buffers.get("files") == 65 and buffers.get("projectPolicy") == 3 and buffers.get("fileCount") == 1,
            "incorrect project storage")
    for name, caller in (("memberLength", "memberPath"), ("memberStep", "memberPath"),
                         ("memberPath", "manifest"), ("manifest", "loadProgram")):
        require([p["proc"] for p in procedures if name in p["uses"]] == [caller], name + ": incorrect project caller")
    args = {p["proc"]: p["args"] for p in procedures if p["proc"] in ("memberPath", "manifest")}
    require(args == {"memberPath": ["directory", "name", "baseline"], "manifest": ["root"]},
            "incorrect project inputs")

    def do(name, *args):
        return ["do", call(name, *args)]

    def fail(test, code, value=None):
        error = do("error", ["text", code]) if value is None else do(
            "issue", call("row", "currentToken"), ["text", code], value)
        return ["if", test, [error], []]

    def take(text):
        return call("readWord", ["text", text])

    def path(kind):
        return call("memberPath", "directory", call("readWord", -1), kind)

    require(bodies["memberPath"] == [
        ["var", "n", call("memberLength", "name", "baseline")], ["var", "i", 0], ["var", "first", 1],
        ["while", ["&&", ["<", "i", "n"], [">=", "first", 0]], [
            ["set", "first", call("memberStep", "first", call("byte", "name", "i"))],
            ["set", "i", ["+", "i", 1]]]],
        fail("first", "source-path", "name"), do("capture"), do("put", "directory"), do("put", "name"),
        ["return", call("finish")]], "memberPath: incorrect member scan")

    prev = ["-", "prefix", 1]
    last = call("byte", "root", prev)
    more = ["&&", ["&&", "prefix", ["!=", last, ord("/")]], ["!=", last, ord("\\")]]
    policy = at("projectPolicy", "fieldIndex")
    require(bodies["manifest"] == [
        do("need", ["text", "["]), ["var", "prefix", call("len", "root")],
        ["while", more, [["set", "prefix", prev]]], ["var", "directory", call("part", "root", 0, "prefix")],
        ["var", "more", 1], ["while", "more", [
            ["var", "i", ["+", at("fileCount"), 1]], fail([">", "i", 64], "limit"),
            ["var", "path", path(0)], ["var", "j", 1],
            ["while", ["<", "j", "i"], [fail(["==", at("files", "j"), "path"], "duplicate-source", "path"),
                                        ["set", "j", ["+", "j", 1]]]],
            ["set", at("files", "i"), "path"], ["set", at("fileCount"), "i"], ["set", "more", take(",")]]],
        do("need", ["text", "]"]), do("need", ["text", ";"]),
        ["while", call("peek", "currentToken", ["text", "$string"]), [
            ["var", "fieldIndex", 0],
            ["if", ["!", take("strict")], [
                ["if", take("contracts"), [["set", "fieldIndex", 1]],
                 [fail(["!", take("effects")], "trailing-data"), ["set", "fieldIndex", 2]]]], []],
            fail(policy, "duplicate-policy"), ["set", policy, ["?:", "fieldIndex", path(1), 1]],
            do("need", ["text", ";"])]], ["return", 0]], "manifest: incorrect project member binding")


def check_token_storage(procedures, buffers):
    """Bind the one-word cursor to the packed table at every transfer."""
    from prove_runtime import require
    require(buffers.get("tokens") == 1048576 and buffers.get("tails") == 65 and
            buffers.get("cursor") == buffers.get("currentToken") == 1, "incorrect token capacity")
    tables = {"cursor", "tokens", "currentToken", "tails"}
    bodies = {p["proc"]: operations(p["body"]) for p in procedures if tables.intersection(p["uses"])}
    require(bodies.keys() == set(TOKEN_PROCEDURES), "unexpected token clients")
    check_lexer(bodies)
    check_token_requests(procedures)
    check_members(procedures, bodies, buffers)
    from prove_strings import prove_name_scan
    prove_name_scan()
    for rule, clients in (("nameStep", {"lex", "readWord", "parseFactors"}), ("factorSign", {"parseFactors"})):
        require({p["proc"] for p in procedures if rule in p["uses"]} == clients, rule + ": unexpected scan callers")
    for p in procedures:
        if p["proc"] == "lex":
            require(p["args"] == ["src", "start", "file"], "incorrect lexer arguments")
        elif p["proc"] == "readWord":
            require(p["args"] == ["request"], "incorrect word arguments")
        elif "tokens" in p["uses"]:
            require(not any(s[1] == "set" and isinstance(s[2], list) and s[2][:2] == ["at", "tokens"]
                            for s in graph_statements(p["body"])), "unexpected token write")
    current = at("currentToken")
    ahead = call("nextToken", "cursor", "currentToken")
    row = call("row", "currentToken")
    peek = call("peek", "currentToken", ["text", "$string"])

    def select(index):
        return call("setToken", "cursor", "currentToken", index, at("tokens", index))

    consume = call("pop", "cursor", "currentToken", at("tokens", ahead), "request", "used")
    require(bodies["readWord"][2:] == [
        ["var", "value", consume],
        ["return", ["?:", ["<", "value", 0], call("error", call("wordError", "value")), "value"]]],
        "readWord: incorrect token match or consumption")

    require(bodies["need"] == [
        ["return", ["?:", call("readWord", "s"), 0, call("issue", row, ["text", "expected"], "s")]]],
        "incorrect required token handling")

    # A delimiter is fixed by the grammar. Zero is only for fields whose
    # delimiter has already been consumed by their caller.
    def field(key, lead=None):
        return ["do", call("field", ["text", key] if isinstance(key, str) else key, ["text", lead] if lead else 0)]

    post = ["?:", at("multiResult", "s"), ["text", "allows"], ["text", "ensures"]]
    check_sites(procedures, "field", {
        "loadProgram": [field("version")], "readPure": [field("functions")],
        "graphFn": [field("fn", "{"), field("intent", ","), field("arithmetic"), field("unverified"),
                    field("updates"), field(post), field("split")],
        "readIntent": [field("uses", ","), field("inputs", ","), field("output", ","), field("requires")],
        "readFn": [field("id", "{"), field("unit"), field("depends"), field("expr", ",")],
        "graphProcs": [field("buffers"), field("procedures", ","), field("unverified", "{"),
                       field("proc", ",")],
        "readProcs": [field(key, ",") for key in ("args", "uses", "body")],
    })
    require(bodies["field"] == [
        ["if", "lead", [["do", call("need", "lead")]], []],
        ["return", ["?:", ["==", call("readWord", -1), "key"], call("need", ["text", ":"]),
                    call("issue", row, ["text", "expected-field"], "key")]]], "field: incorrect graph delimiter")

    # A member can overwrite the manifest tokens. Reload the first word
    # after scanning, and reload the saved word before parsing each tail.
    load = bodies["loadProgram"]
    first = ["!=", at("fileCount"), 0]
    present = call("peek", "currentToken", ["text", "$string"])
    require(load[1:4] == [["do", call("lex", call("read", "root"), 0, 0)], ["do", select(0)], ["var", "seq", 0]]
            and load[4][:3] == ["if", call("readWord", ["text", "project"]), [["do", call("manifest", "root")]]],
            "missing first token")
    require(load[5:8] == [["var", "next", 0], ["var", "total", 0], ["var", "i", first]]
            and load[8][:2] == ["while", ["<=", "i", at("fileCount")]], "incorrect member loop")
    scan = load[8][2]
    require(scan[0][:2] == ["if", "i"] and not scan[0][3] and scan[0][2][3:6] == [
        ["var", "end", call("lex", "src", "next", "i")], ["do", select("next")], ["set", "next", ["+", "end", 1]]]
        and scan[1:] == [["do", call("readPure")], ["set", at("tails", "i"), at("cursor")],
                          ["set", "seq", ["||", ["||", "seq", ["==", at("wire"), 2]], present]],
                          ["set", "i", ["+", "i", 1]]], "incorrect member cursor")
    def reject_if(condition, reason):
        return ["if", condition, [["do", call("error", ["text", reason])]], []]

    require(load[10:] == [
        ["set", at("pureCount"), at("nf")], ["do", call("resolve")], ["do", call("verify")],
        ["if", "seq", [
            ["var", "j", first],
            ["while", ["<=", "j", at("fileCount")], [
                ["do", select(at("tails", "j"))], ["do", call("graphProcs", at("wire"))],
                ["set", "j", ["+", "j", 1]]]],
            ["if", at("wire"), [["do", call("need", ["text", "}"])], reject_if(present, "trailing-data")], []],
            reject_if(["==", at("nf"), at("pureCount")], "missing-procedure"), ["do", call("checkProcs")]], []],
        ["return", "seq"]], "incorrect tail restoration")

    # The shared reader must stop before indexing with a rejected allocation.
    # Check the row origin as well as the extent. A shifted window may fit
    # in the global table while silently writing another function's line.
    reserve = ["set", "i", call("node", "f", cell("nodeCount", "f"),
                               ["slice", "nodeLine", ["*", "f", 32], 32], row)]
    reject = ["if", ["!", "i"], [["do", call("error", ["text", "limit"])]], []]
    def take(keyword):
        return call("readWord", ["text", keyword])

    def need(keyword):
        return ["do", call("need", ["text", keyword])]

    # Graph fields require quoted keys and punctuation, source requires
    # both explicit keywords. Neither path can enter the wrong body reader.
    raw_reader = bodies["readProcs"]
    require(raw_reader[:4] == [
        ["var", "f", call("readDeclaration", 0)], ["if", "json", [field("args", ",")], []],
        ["do", call("need", ["?:", "json", ["text", "["], ["text", "("]])],
        ["var", "close", ["?:", "json", ["text", "]"], ["text", ")"]]]]
        and raw_reader[5:] == [
            ["if", "json", [field("uses", ",")], [need("uses")]],
            ["set", at("uses", "f"), call("edges")],
            ["if", "json", [field("body", ",")], []],
            ["set", at("body", "f"), call("graphBlock", 0, 0)], ["return", 0]],
        "readProcs: incorrect raw signature, edges or body")
    tail = bodies["graphProcs"]
    source_arm = [need("unverified"), need("proc"), ["do", call("readProcs", 0)]]
    listing = tail[2][2][0]
    size = at("size", "b")
    require(tail[:2] == [
        ["if", "json", [field("buffers"), need("[")], []],
        ["var", "more", ["&&", "json", ["!", take("]")]]]]
        and tail[2][:2] == ["while", ["?:", "json", "more", present]]
        and listing[3] == source_arm and listing[2][0] == ["if", "json", [need("[")], []]
        and listing[2][8:] == [
            ["do", call("need", ["?:", "json", ["text", ","], ["text", "["]])],
            ["set", size, call("integer", 0)],
            reject_if(["||", ["<", size, 1], [">", size, 1048576]], "buffer-size"), need("]"),
            ["if", "json", [["set", "more", take(",")], ["if", ["!", "more"], [need("]")], []]], [need(";")]]]
        and tail[3:] == [
            ["if", "json", [field("procedures", ","), need("["), ["set", "more", 1],
                ["while", "more", [field("unverified", "{"), need("true"), field("proc", ","),
                                    ["do", call("readProcs", 1)], need("}"), ["set", "more", take(",")]]],
                need("]")], []], ["return", 0]], "graphProcs: incorrect raw declaration sequence")

    def typed(key, mode=1):
        return call("typeToken", "currentToken", mode, ["text", key])

    # The source reader leaves raw declarations for the second pass.
    # Graph versions 1 and 2 both start expression depth at one.
    section = call("sourceSection", "currentToken", at("tokens", ahead),
                   ["text", "buffer"], ["text", "unverified"], ["text", "proc"])
    graph_item = ["do", call("graphFn", 1)]
    require(bodies["readPure"] == [
        ["if", at("wire"), [field("functions"), need("["),
            ["if", ["!", take("]")], [graph_item, ["while", take(","), [graph_item]], need("]")], []],
            ["if", ["==", at("wire"), 1], [need("}"), reject_if(peek, "trailing-data")], [need(",")]]],
         [["while", section, [["do", call("graphFn", 0)]]]]], ["return", 0]],
        "readPure: incorrect declaration boundary or format")
    check_sites(procedures, "graphFn", {"readPure": [graph_item, graph_item, ["do", call("graphFn", 0)]]})
    signature = ["do", call("readIntent", "s", "json")]
    check_sites(procedures, "readIntent", {"graphFn": [signature]})
    uses = ["set", at("uses", "s"), call("edges")]
    separator = call("need", ["?:", "json", ["text", ","], ["text", ";"]])
    require(bodies["readIntent"] == [
        ["if", "json", [field("uses", ","), uses, field("inputs", ",")], []],
        ["do", call("readParams", "s")], ["if", "json", [field("output", ",")], [need("->")]],
        ["do", call("bounds", "s", 0)],
        ["if", "json", [need(",")], [need("{"), need("uses"), uses, need(";")]],
        ["set", at("preLine", "s"), row], ["if", "json", [field("requires")], []],
        ["if", ["?:", "json", ["!", take("null")], take("requires")], [
            ["set", at("pre", "s"), call("graphExpr", "json")], ["return", separator]], []],
        ["if", "json", [need(",")], []], ["return", 0]],
        "readIntent: incorrect signature or precondition")

    clause = call("readClause", "s")
    updates = ["if", typed("updates"), [
        field("updates"), need("["), ["var", "list", take("[")], ["do", clause], ["if", "list", [
            need(","), ["while", ["||", ["==", at("updateSize", "s"), 1], take(",")],
                        [need("["), ["do", clause]]], need("]")], []], need(",")], []]
    check_sites(procedures, "readClause", {"graphFn": [["while", clause, []], ["do", clause], ["do", clause]]})
    declare = ["set", "f", call("readDeclaration", 0)]
    definition = bodies["graphFn"]
    require(definition[:2] == [["var", "f", 0], ["var", "dataflow", 1]]
            and definition[2][:2] == ["if", ["||", "json", take("intent")]], "graphFn: incorrect form selector")
    intent, source = definition[2][2:]
    require(intent == [
        ["if", "json", [field("fn", "{"), declare, field("intent", ",")], []],
        ["var", "s", call("readDeclaration", 1)],
        ["if", "json", [
            ["set", at("contract", "f"), at("intentName", "s")], need(","),
            ["if", typed("arithmetic"), [field("arithmetic"),
                ["set", at("wide", "s"), ["?:", ["==", call("readWord", -1), ["text", "i64"]], 1,
                    call("error", ["text", "arithmetic"])]], need(",")], []],
            field("unverified"), ["set", at("exempt", "f"), ["?:", take("true"), 1, need("false")[1]]]],
         [["if", take("<"), [["set", at("wide", "s"), ["?:", take("i64"), 1, need("i32")[1]]], need(">")], []]]],
        signature, ["if", ["!", "json"], [["while", clause, []]], [updates]],
        ["set", at("postLine", "s"), row], ["set", at("multiResult", "s"), typed("allows", "json")],
        ["if", "json", [field(post)], [["do", call("need", post)]]],
        ["set", at("post", "s"), call("graphExpr", "json")], ["do", separator],
        ["if", ["!", "json"], [["return", need("}")[1]]], []],
        ["var", "form", call("readWord", -1)], need(":"),
        ["set", "dataflow", ["?:", ["==", "form", ["text", "nodes"]], 1,
            ["?:", ["==", "form", ["text", "body"]], 0, call("error", ["text", "expected-field"])]]]],
        "graphFn: incorrect contract declaration")
    require(source == [
        ["var", "skip", take("unverified")], ["set", "dataflow", ["||", "skip", ["!", take("proc")]]],
        ["if", "dataflow", [need("fn")], []], declare, ["set", at("exempt", "f"), "skip"], need("implements"),
        ["set", at("contract", "f"), call("readWord", -2)]], "graphFn: incorrect source definition")
    nodes = ["do", call("readFn", "f", "json")]
    check_sites(procedures, "readFn", {"graphFn": [nodes]})
    require({p["proc"]: p["args"] for p in procedures if p["proc"] in ("readFn", "graphFn", "readClause", "readIntent")} ==
            {"readFn": ["f", "json"], "graphFn": ["json"], "readClause": ["s"], "readIntent": ["s", "json"]},
            "incorrect declaration reader arguments")
    require(definition[3] == ["if", "dataflow", [nodes], [
        reject_if(at("exempt", "f"), "contract"), ["set", at("nodeCount", "f"), 1],
        ["set", at("body", "f"), call("graphBlock", 0, 1)],
        reject_if(["!", at("body", "f")], "missing-return")]], "graphFn: incorrect definition form")
    require({p["proc"] for p in procedures if "node" in p["uses"]} == {"readFn"}, "unexpected node allocator client")
    reader = bodies["readFn"]
    require(reader[1:3] == [["var", "more", 1], ["var", "i", 0]] and reader[3][:2] == ["while", "more"] and
            reader[3][2][:5] == [reserve, reject,
                ["if", "json", [field("id", "{")], [["set", "more", ["!", take("return")]],
                                                   ["if", "more", [need("let")], []]]],
                ["set", at("nodeIdLine", "i"), ["?:", "more", row, at("nodeLine", "i")]],
                ["set", at("nodeName", "i"), ["?:", "more", call("readWord", -2), ["text", "result"]]]] and
            reader[3][2][-1] == ["if", "json", [["set", "more", take(",")]], []] and
            reader[4] == ["if", "json", [reject_if(["!=", at("nodeName", "i"), ["text", "result"]], "missing-return"),
                                        need("]")], []] and
            [s[1:] for s in graph_statements(next(p["body"] for p in procedures if p["proc"] == "readFn"))
             if s[1] in ("var", "set") and s[2] in ("f", "i")] == [["var", "i", 0], reserve],
            "readFn: incorrect dataflow node allocation")

    # Resolve statement keywords against a single token before any take.
    def keyword(name):
        return ["==", "k", ["text", name]]

    def when(test, *body):
        return ["if", test, list(body), []]

    def delimiter(graph, source):
        return ["do", call("need", ["?:", "json", ["text", graph], ["text", source]])]

    heads = ["||", keyword("if"), keyword("while")]
    ahead_text = call("tokenText", "ahead")
    destination = ["||", ["==", ahead_text, ["text", "="]], ["==", ahead_text, ["text", "["]]]
    match = call("sourceAction", call("tokenText", current), "safe", call("tokenKind", "ahead"), destination)
    parse = call("graphExpr", "json")
    comma = when("json", need(","))
    invoked = ["==", at("op", at("rhs", "i")), ["text", "call"]]
    args = {p["proc"]: p["args"] for p in procedures}
    statement = bodies["procBlock"]
    require(args["procBlock"] == ["safe", "json"] and statement[:1] == [when("json", need("["))]
            and statement[3:10] == [
                ["set", at("stLine", "i"), row], ["set", at("deps", "i"), call("edges")],
                ["var", "k", 0], ["var", "first", 0],
                ["if", "json", [need(","), ["set", "k", call("readWord", -1)], need(",")], [
                    ["var", "ahead", at("tokens", ahead)],
                    ["if", ["&&", ["==", call("tokenKind", current), 1], match],
                     [["set", "k", call("readWord", 0)]],
                     [["set", "first", parse], ["set", "k", ["?:", take("="), ["text", "set"], ["text", "do"]]]]]]],
                ["set", at("action", "i"), "k"],
                when(keyword("var"), ["set", at("varLine", "i"), row], ["set", at("variable", "i"), call("readWord", -2)],
                     comma, when("safe", ["do", call("readRange", "i")]), when(["!", "json"], need("=")))]
            and statement[10][:2] == ["if", keyword("set")] and statement[11:] == [
                ["var", "branch", heads], when(["&&", "branch", ["!", "json"]], need("(")),
                ["set", at("rhs", "i"), ["?:", ["&&", ["!", "json"], keyword("do")], "first", parse]],
                ["if", "branch", [delimiter(",", ")")], [
                    ["var", "fault", call("actionError", "k", "safe", "json", invoked)],
                    when(["!=", "fault", ["text", ""]], ["do", call("error", "fault")]),
                    when(["!", "json"], need(";"))]], ["return", "i"]],
            "procBlock: incorrect statement lookahead or action")

    # The parent checks depth and links each allocated row once. Proof
    # clauses and the optional else precede the next statement in both formats.
    proof = []
    for prefix, label in (("inv", "invariant"), ("rank", "decreases")):
        missing = ["!", take(label)]
        check = (["if", "json", [need("[")], [reject_if(missing, "loop-invariant")]]
                 if prefix == "inv" else reject_if(["&&", ["!", "json"], missing], "loop-decreases"))
        proof.extend([["set", at(prefix + "Line", "i"), row], check,
                      ["set", at(prefix + "Deps", "i"), call("edges")], comma,
                      ["set", at(prefix + "Expr", "i"), parse]])
        if prefix == "rank":
            proof.append(when("json", need("]")))
        proof.append(delimiter(",", ";"))
    block = bodies["graphBlock"]
    nested = call("graphBlock", ["+", "depth", 1], "safe")
    more = ["?:", ["&&", "safe", ["!", "depth"]], ["==", peek, ["text", "["]], ["!", take("}")]]
    require(args["graphBlock"] == ["depth", "safe"] and block[1:6] == [
        ["var", "json", ["!=", at("wire"), 0]], delimiter("[", "{"), ["var", "first", 0], ["var", "tail", 0],
        ["var", "more", ["||", ["!", "json"], ["!", take("]")]]]]
        and block[6][:2] == ["while", ["?:", "json", "more", more]] and block[6][2][3:] == [
            ["var", "k", at("action", "i")],
            when(heads, when(["&&", "safe", keyword("while")], *proof), ["set", at("yes", "i"), nested],
                 when(["&&", keyword("if"), ["||", "json", take("else")]], comma, ["set", at("no", "i"), nested])),
            when("json", need("]"), ["set", "more", take(",")])]
        and block[7:] == [when(["&&", "json", "first"], need("]")), ["return", "first"]],
        "graphBlock: incorrect block structure or proof")

    # Every table use is a complete, checked operation. Do not descend
    # into one after matching it: its operand tree is compared in full.
    def accesses(node):
        if isinstance(node, list):
            if node[:1] == ["text"]:
                return
            if (node[:1] == ["at"] and node[1] in tables or
                    node[:1] == ["call"] and node[1] in (*TOKEN_FUNCTIONS, "tokenKind", "tokenText", "tokenPosition", "lex")):
                yield node
                return
            for part in node:
                yield from accesses(part)
        else:
            require(node not in tables, "raw token table access")

    special = {
        "lex": [at("tokens", "n")] * 2,
        "traceDictionary": [call(field, at("traceRows", "j")) for field in ("tokenText", "tokenKind", "tokenPosition")],
        "readWord": [*[call(field, current) for field in TOKEN_READERS["readWord"]], consume],
        "readPure": [section],
        "graphFn": [typed("arithmetic"), typed("updates"), typed("allows", "json")],
        "bounds": [call("typeToken", "currentToken", "json", ["text", "string"])],
        "readRange": [call("typeToken", "currentToken", "json", t) for t in (0, ["text", "string"])],
        "procBlock": [at("tokens", ahead), call("tokenKind", current), call("tokenText", current),
                      *[call(field, "ahead") for field in TOKEN_READERS["procBlock"]]],
        "loadProgram": [call("lex", call("read", "root"), 0, 0), select(0), call("lex", "src", "next", "i"),
                        select("next"), at("tails", "i"), at("cursor"),
                        select(at("tails", "j"))],
    }
    for proc in procedures:
        name = proc["proc"]
        # A caller missing from the table list could still substitute
        # a different buffer for the cursor or call lex with another base.
        refs = list(accesses(bodies[name] if name in bodies else operations(proc["body"])))
        lines, looks = TOKEN_QUERIES.get(name, (0, 0))
        require(refs.count(row) == lines and refs.count(peek) == looks, name + ": incorrect cursor query")
        fields = TOKEN_READERS.get(name, ())
        expected = special.get(name, [call(field, current) for field in fields])
        require([r for r in refs if r != row and r != peek] == expected, name + ": incorrect token access")


def check_coefficient(procedures):
    """Accept only literal leaves reached through the counted unary signs."""
    from prove_runtime import require
    owners = [p for p in procedures if "signedCoefficient" in p["uses"]]
    require([p["proc"] for p in owners] == ["isolate"], "unexpected signed coefficient client")
    loops = [s for s in graph_statements(owners[0]["body"])
             if s[1] == "while" and s[2] == ["&&", ["<=", "pos", "last"], ["!", "term"]]]
    require(len(loops) == 1, "missing coefficient scan")
    product = ["*", "b", 8]
    require(operations(loops[0][3]) == [
        ["var", "atom", ["?:", "pos", at("child", ["-", ["+", product, "pos"], 1]), "common"]],
        ["var", "signs", 0],
        ["while", ["==", at("op", "atom"), ["text", "neg"]], [
            ["set", "atom", at("child", ["*", "atom", 8])], ["set", "signs", ["+", "signs", 1]]]],
        ["if", ["==", at("op", "atom"), ["text", "num"]], [
            ["var", "m", call("signedCoefficient", at("val", "atom"), "signs", at("wide", "s"))],
            ["if", ["!", "pos"], [["set", "coefficient", "m"]], [
                ["if", ["&&", "coefficient", ["==", "m", "coefficient"]],
                 [["set", "term", at("child", ["-", ["+", product, 2], "pos"])]], []]]]], []],
        ["set", "pos", ["+", "pos", 1]]], "incorrect signed coefficient scan")


LOAN_FUNCTIONS = ("loanShift", "relativeGuard", "publishGuards", "literalOffset",
                  "knownAlias", "loanGuard", "appendGuard", "viewStarts", "elementAt")


def check_loan_rules(functions):
    """Only bounded literals or a cancelling scalar base may discharge a guard."""
    from functools import reduce
    from prove_runtime import require
    rule = contract_rule(functions, LOAN_FUNCTIONS, "slice guard")
    bit, ident, site = [0, 1], [0, 65535], [0, LAST_STATEMENT]
    mask, width, capacity = [0, (1 << 28) - 1], [0, 1024], [1, 1 << 21]
    bounded, delta = [-1, (1 << 20) - 1], [1 - (1 << 20), (1 << 20) - 1]

    def both(*parts):
        return reduce(lambda a, b: ["&&", a, b], parts)

    def nonzero(name):
        return ["!=", name, 0]

    def choose(predicate, yes, no):
        return ["?:", predicate, yes, no]

    left_key, right_key = ["firstKey", ident], ["secondKey", ident]
    direct = nonzero("direct")
    first = both(nonzero("signOp"), nonzero("firstKey"), [">=", "right", 0])
    second = both(["==", "signOp", 1], nonzero("secondKey"), [">=", "left", 0])
    displacement = choose(["==", "signOp", 1], "right", ["-", "right"])
    origins = choose(direct, "direct", choose(first, "firstKey", choose(second, "secondKey", 0)))
    rule("loanShift", [["originCell", ident, [1]], ["direct", ident], ["signOp", [-1, 1]], left_key,
                       right_key, ["left", bounded], ["right", bounded]], delta,
         choose(direct, 0, choose(first, displacement, choose(second, "left", 0))),
         writes=["originCell", 0, origins])
    a, b = ["+", "left", "leftWidth"], ["+", "right", "rightWidth"]
    gap = ["||", ["<=", a, "right"], ["<=", b, "left"]]
    rule("relativeGuard", [left_key, right_key, ["left", delta], ["right", delta],
         ["leftWidth", [1, 1024]], ["rightWidth", [1, 1024]]], bit,
         choose(both(nonzero("firstKey"), ["==", "firstKey", "secondKey"], gap), 0, 1))
    last = at("lastCell")
    installed = choose(["==", "mask", 0], 0, "site")
    rule("publishGuards", [["siteCell", site, [1]], ["pairCell", mask, [1]], ["lastCell", site, [1]],
         ["site", [1, LAST_STATEMENT]], ["mask", mask]], site, installed,
         both(["==", at("siteCell"), 0], ["==", at("pairCell"), 0]),
         [["siteCell", 0, installed], ["pairCell", 0, "mask"],
          ["lastCell", 0, choose(both(nonzero("mask"), [">", "site", last]), "site", last)]])
    rule("literalOffset", [["literal", bit], ["offset", [str(-(1 << 63)), str((1 << 63) - 1)]]], bounded,
         choose(both(["==", "literal", 1], [">=", "offset", 0], ["<", "offset", 1 << 20]), "offset", -1),
         width="i64")
    inputs = [["capacityLimit", capacity], ["leftWidth", width], ["rightWidth", width],
              ["left", bounded], ["right", bounded]]
    # Widths are nonnegative and their product fits i32. A zero factor
    # means a whole buffer even when the other offset is unknown.
    whole = ["==", ["*", "leftWidth", "rightWidth"], 0]
    unknown = ["||", ["==", "left", -1], ["==", "right", -1]]
    outside = ["||", ["||", unknown, [">", a, "capacityLimit"]], [">", b, "capacityLimit"]]
    rule("knownAlias", inputs, bit, choose(whole, 1, choose(outside, 0, choose(gap, 0, 1))))
    unrelated = ["||", ["!=", "firstOwner", "secondOwner"], ["==", "writes", 0]]
    rule("loanGuard", [["firstOwner", [1, 512]], ["secondOwner", [1, 512]], ["writes", [0, 16]], *inputs],
         [-1, 1], choose(unrelated, 0, choose(whole, -1, choose(outside, 1, choose(gap, 0, -1)))), uses=["KnownAlias"])
    ok = both(["==", "window", "expected"], ["<=", "window", "physical"])
    rule("viewStarts", [["physical", capacity], ["window", width], ["expected", [1, 1024]]], [0, 1 << 21],
         choose(["==", "window", 0], choose(["==", "physical", "expected"], 1, 0),
                choose(ok, ["+", ["-", "physical", "window"], 1], 0)), uses=["SliceLimit"])
    # The same half-open index test rejects all zero-width windows.
    local = ["<", "owner", STATEMENT_ROWS]
    owner = ["||", [">", "owner", STATEMENT_ROWS+7], both(local, ["<", "startCell", 1024])]
    frame = ["*", "baseFrame", 16]
    end = ["+", "startCell", "width"]
    ancestor = ["||", ["<", "startCell", frame], [">=", "startCell", 1 << 20]]
    fits = both(ancestor, ["<=", end, 1049600], ["<=", ["+", ["%", "startCell", 1024], "width"], 1024])
    invalid = ["||", ["<", "subscript", 0], [">=", "subscript", "width"]]
    rule("elementAt", [["owner", [1, DECLARATION_ROWS-1]], ["baseFrame", [0, 65472]], ["startCell", [0, 1049599]],
         ["width", width], ["subscript", [-(1 << 31), (1 << 31)-1]]], [-1, 1049599],
         choose(invalid, -1, choose(local,
                choose(["<=", end, 1024], ["+", ["+", frame, "startCell"], "subscript"], -1),
                choose(fits, ["+", "startCell", "subscript"], -1))),
         both(["==", ["%", "baseFrame", 64], 0], owner), uses=["CellAddress", "ViewAddress"])
    packed = next(f for f in functions if f["fn"] == "appendGuard")
    require(packed["inputs"] == [["saved", [0, (1 << 27) - 1]], ["needed", bit]] and packed["output"] == mask
            and not packed.get("requires") and not packed.get("unverified") and not packed.get("uses")
            and packed.get("ensures") == both(["==", "result", ["+", ["*", "saved", 2], "needed"]],
                ["==", ["/", "result", 2], "saved"], ["==", ["%", "result", 2], "needed"]),
            "appendGuard: incorrect guard mask")


def write_context():
    site = at("writeRoot")
    return call("writeContext", at("writeCount", "s"), site, at("rhs", site), "e")


def check_guard_plan(bodies):
    """Link each pair and each eliminated check to the exact original argument."""
    from prove_runtime import require

    def guard(test, *body):
        return ["if", test, list(body), []]

    def kind(node, op):
        return ["==", at("op", node), ["text", op]]

    def literal(node):
        return call("literalOffset", kind(node, "num"), at("val", node))

    def local(node):
        return ["?:", kind(node, "id"), at("val", node), 0]

    def issue(node, code, name):
        return ["do", call("issue", at("loc", node), ["text", code], name)]

    def child(node, pos=None):
        base = ["*", node, 8]
        return at("child", base if pos is None else ["+", base, pos])

    def extent(p):
        return at("extent", parameter_row(p))

    def param(pos):
        return ["+", ["*", "s", 8], pos]

    def step(i, change):
        return ["set", i, [change, i, 1]]

    count = at("count", "e")
    left, right = at("target", "a"), at("target", "b")
    sign = ["?:", kind("start", "+"), 1, ["?:", kind("start", "-"), -1, 0]]
    shift = call("loanShift", cell("loanTerms", "j"), local("start"), sign, local("lhsId"), local("rhsId"),
                 literal("lhsId"), literal("rhsId"))
    offset = guard(["&&", "sliced", "site"], ["var", "start", child("a")],
                   ["var", "lhsId", child("start")], ["var", "rhsId", child("start", 1)],
                   ["var", "shift", shift], ["set", at("loanTerms", ["+", 8, "j"]), "shift"])
    pos = at("loc", "a")
    mode = cell("edgeMode", "idx")
    window = ["?:", "sliced", at("val", child("a", 1)), 0]
    bind = [
        ["var", "a", child("e", "j")], ["var", "name", at("val", "a")], ["var", "sliced", kind("a", "slice")],
        ["var", "b", ["?:", ["||", kind("a", "id"), "sliced"], at("bufIndex", "name"), 0]],
        guard(["!", "b"], issue("a", "array-boundary", at("val", "e"))),
        guard(["!", call("viewStarts", at("size", "b"), window, "width")], issue("a", "array-length", "name")),
        offset, ["do", call("has", "d", "name", pos, 1, 0)],
        ["var", "idx", call("has", at("uses", "f"), "name", pos, 1, 1)],
        ["set", left, "b"], ["do", call("mergeUse", mode, ["?:", at("updateCount", "p"), 3, 1])]]
    require(bodies["bindBuffers"] == [
        ["var", "j", 0], ["var", "site", write_context()], guard(["<", "site", 0], issue("e", "update-context", at("val", "e"))),
        ["while", ["<", "j", count], [["var", "p", param("j")], ["var", "width", extent("p")],
                                      guard("width", *bind), step("j", "+")]],
        guard("site", ["do", call("planGuards", "e", "f", "s")]), ["return", 0]],
        "bindBuffers: incorrect slice arguments")
    terms = [at("loanTerms", i) for i in ("i", "j", ["+", 8, "i"], ["+", 8, "j"])]
    pair = guard(["&&", extent("p"), extent("q")],
        ["var", "leftWidth", ["?:", kind("a", "slice"), extent("p"), 0]],
        ["var", "rightWidth", ["?:", kind("b", "slice"), extent("q"), 0]],
        ["var", "x", child("a")], ["var", "y", child("b")],
        ["var", "left", literal("x")], ["var", "right", literal("y")],
        ["set", "guard", call("loanGuard", left, right, ["+", at("updateCount", "p"), at("updateCount", "q")],
                              at("size", left), "leftWidth", "rightWidth", "left", "right")],
        guard(["==", "guard", 1], ["set", "guard", call("relativeGuard", *terms, "leftWidth", "rightWidth")]),
        guard(["<", "guard", 0], issue("e", "update-alias", at("val", "e"))))
    require(bodies["planGuards"] == [
        ["var", "mask", 0], ["var", "j", ["-", count, 1]], ["while", [">", "j", 0], [
            ["var", "q", param("j")], ["var", "b", child("e", "j")], ["var", "i", "j"],
            ["while", "i", [step("i", "-"), ["var", "p", param("i")], ["var", "a", child("e", "i")],
                            ["var", "guard", 0], pair, ["set", "mask", call("appendGuard", "mask", "guard")]]],
            step("j", "-")]], ["var", "site", at("writeRoot")],
        ["return", call("publishGuards", cell("writeSite", "e"), cell("guardPairs", "site"),
                        cell("lastGuard", "f"), "site", "mask")]], "planGuards: incorrect slice guards")

    def put(s):
        return ["do", call("put", ["text", s])]

    index = at("guardPairs", "i")
    first = at("body", "f")
    # uses points to the first contiguous name. Following edge[d] as
    # a cursor can cycle or skip a directly imported string result.
    string = ["text", "$string"]
    dep = at("seen", "d")
    key = bodies["bodyKey"]
    require(key[1] == ["var", "s", at("spec", "f")] and key[2][2][0] == guard(at("ownedText", "f"),
            guard(["==", at("outUnit", "s"), string], put("t")),
            ["var", "d", at("uses", "s")],
            ["while", at("edge", "d"), [
                guard(["==", at("outUnit", dep), string], put("+"),
                      ["do", call("quote", at("fnName", at("impl", dep)))]), step("d", "+")]]),
            "bodyKey: incorrect string dependency traversal")
    require(key[3] == ["var", "i", first] and key[4][2][1:] == [
        ["while", ["&&", ["!", "s"], ["<=", "i", at("lastGuard", "f")]], [
            guard(index, put("!"), ["do", call("num", ["-", "i", first])], put("="), ["do", call("num", index)]),
            step("i", "+")]]], "bodyKey: incorrect slice guard key")
    callee = at("spec", "g")
    failure = ["?:", ["<", "a", 0], ["text", "unknown-function"], ["text", "arity"]]
    require(bodies["checkProcExpr"][4] == guard(["==", "k", ["text", "span"]],
            ["do", call("issue", at("loc", "e"), ["text", "type"], ["text", "use part in an unverified procedure"])])
            and bodies["checkProcExpr"][5] == guard(["==", "k", ["text", "#"]],
            ["do", call("issue", at("loc", "e"), ["text", "type"], ["text", "use len in an unverified procedure"])])
            and bodies["checkProcExpr"][6][2][-1][-1][-1][-1] == [
                ["var", "g", at("fnIndex", "name")],
                ["var", "a", ["?:", "g", at("arity", "g"), builtin_lookup("name")]],
                guard(["!=", "a", at("count", "e")], ["do", call("issue", at("loc", "e"), failure, "name")]),
                ["set", at("target", "e"), "g"],
                guard(callee, ["do", call("mergeUse", cell("boundaryUse", "g"), ["+", at("slot", "e"), 1])],
                      guard(at("viewCells", callee), ["do", call("bindBuffers", "e", "f", "d", callee)]))],
            "checkProcExpr: incorrect call boundary or slice binding")
    emit = bodies["procExpr"]
    require(emit[1:4] == [["var", "base", ["*", "e", 8]], ["var", "x", at("child", "base")],
                          ["var", "y", at("child", ["+", "base", 1])]], "procExpr: incorrect slice bounds")


LITERAL_PROCEDURES = ("checkProcExpr", "showC", "procExpr",
                      "bindBuffers", "planGuards", "bodyKey")


def check_literal_layout(procedures):
    """Bind the allocation, extent and address to the same procedure and node."""
    from prove_runtime import require
    bodies = {p["proc"]: operations(p["body"]) for p in procedures if p["proc"] in LITERAL_PROCEDURES}
    require(bodies.keys() == set(LITERAL_PROCEDURES), "missing literal procedure")
    check_guard_plan(bodies)
    kind = ["var", "k", at("op", "e")]
    text = ["==", "k", ["text", "text"]]
    value = at("val", "e")
    position = at("slot", "e")
    require(bodies["checkProcExpr"][:3] == [kind, ["var", "name", value],
            ["if", ["&&", text, "name"],
             [["var", "cell", call("literalSlot", cell("literalCount", "f"))],
              ["set", position, "cell"]], []]], "incorrect literal allocation")

    def put(s, action="do"):
        return [action, call("put", ["text", s])]

    count = at("literalCount", "f")
    require(bodies["showC"][0][2][3] ==
            ["stream", call("put", call("literalDeclaration", DECIMAL_DIGITS, count))],
            "incorrect literal extent")
    emit = bodies["procExpr"]
    require(emit[0] == kind and emit[6] == ["if", text, [
        ["if", ["!", value], [put("(0LL)", "return")], []],
        put("cl_literal(&l["), ["do", call("num", position)], put("],"),
        ["do", call("showExpr", "e", 2)], put(")", "return")], []], "incorrect literal address")
    check_temp_layout(procedures, bodies, put)


def check_temp_layout(procedures, bodies, put):
    """Keep the same argument, tag and binding during planning, saving and reloading."""
    from prove_runtime import require

    def step(cursor, node):
        return call("advanceTemp", cursor, ["==", at("op", node), ["text", "id"]], at("target", node))

    def child(index):
        return at("child", ["+", ["*", "e", 8], index])

    count = at("count", "e")
    eager = call("saveOperands", "k", count)
    more = ["<", "j", count]
    inc = ["set", "j", ["+", "j", 1]]
    arg = ["var", "argNode", child("j")]
    require(bodies["checkProcExpr"][7:] == [
        ["var", "save", eager], ["var", "words", 0], ["var", "held", 0], ["var", "j", 0],
        ["while", more, [arg, ["var", "next", step("held", "argNode")], ["if", ["!=", "next", "held"], [
            ["var", "sub", call("checkProcExpr", "argNode", "f", "n", "d", 0)],
            ["set", "words", call("peak", "words", "held", "sub")], ["if", "save", [["set", "held", "next"]], []],
            ["set", "words", call("tempUse", "words", "held")],
            ["if", ["<", "words", 0], [["do", call("issue", at("loc", "e"), ["text", "limit"],
                                                  ["text", "temporary slots"])]], []]], []], inc]],
        ["return", "words"]], "checkProcExpr: incorrect temporary allocation")

    emit = bodies["procExpr"]
    capacity = at("capacity")
    require(bodies["showC"][0][2][1:3] == [
        ["set", capacity, at("scratch", "f")],
        ["stream", call("put", call("tempDeclaration", DECIMAL_DIGITS, capacity))]],
        "showC: incorrect temporary capacity")

    def ref(index):
        return ["stream", call("put", call("tmp", DECIMAL_DIGITS, index, capacity))]

    def before(node, left, right):
        width = at("val", at("child", ["+", ["*", node, 8], 1]))
        return ["stream", call("put", call("emitBefore", DECIMAL_DIGITS, capacity, left, width, right))]

    tmp = ref("next")
    check_sites(procedures, "tmp", {"procExpr": [tmp, tmp], "emitBlock": [ref(0), ref(0)]})

    def operand(node, cursor="t"):
        return ["do", call("procExpr", node, cursor)]

    def token(op):
        return ["==", "k", ["text", op]]

    def choose(condition, yes, no, action="do"):
        return [action, call("put", ["?:", condition, ["text", yes], no])]

    def guard(condition, *items):
        return ["if", condition, list(items), []]

    def stream(fn, *args):
        return ["stream", call("put", call(fn, *args))]

    # The eager path must not run on lazy or unary nodes.
    name = at("val", "e")
    unary = ["||", ["||", ["||", token("at"), token("slice")], token("neg")], token("!")]
    bound = stream("sliceBoundText", name, at("val", "y"), DECIMAL_DIGITS)
    require(emit[5] == guard(token("id"), stream_name("v_", name), ["return", 0]) and emit[7:10] == [
        guard(unary, stream("rawOperation", "k", name, 0), operand("x"), guard(token("slice"), bound), put(")", "return")),
        put("("), guard(["!", eager], operand("x"), choose(token("?:"), "?", "k"), operand("y"),
                        guard(token("?:"), put(":"), operand(at("child", ["+", "base", 2]))), put(")", "return"))],
        "procExpr: incorrect lazy or unary evaluation")

    # Save, check non-overlap, then reload using the same cursor walk.
    # Only an empty mask permits skipping the middle pass.
    save = guard(["!=", "end", "next"], tmp, put("="), operand("b", "next"), put(","))
    pairs = [["var", "i", 0], ["var", "left", "t"], ["while", ["<", "i", "j"], [
        ["var", "a", at("child", ["+", "base", "i"])],
        guard(["%", "mask", 2], put("(("), before("a", "left", "next"), put("||"),
              before("b", "next", "left"), put(')?0:cl_stop("update-alias")),')),
        ["set", "mask", ["/", "mask", 2]], ["set", "left", step("left", "a")], ["set", "i", ["+", "i", 1]]]]]
    base = stream_name("b_", at("val", "b"))
    sliced = guard(["==", at("op", "b"), ["text", "slice"]], base, put("+"))
    reload = [guard("j", choose("apply", ",", "k")), ["if", ["==", "end", "next"], [base], [sliced, tmp]]]
    walk = ["while", more, [
        ["var", "b", at("child", ["+", "base", "j"])], ["var", "end", step("next", "b")],
        ["if", ["!", "pass"], [save], [["if", ["==", "pass", 1], pairs, reload]]], ["set", "next", "end"], inc]]
    family = call("operatorClass", call("byte", "k", 0), call("byte", "k", 1))
    require(emit[10:] == [
        ["var", "apply", ["!=", family, 3]], ["var", "mask", at("guardPairs", at("writeSite", "e"))],
        ["var", "pass", 0], ["while", ["<", "pass", 3], [
            guard(["==", "pass", 2], stream("rawOperation", "k", name, at("slot", "e"))),
            ["var", "j", 0], ["var", "next", "t"], walk,
            ["set", "pass", ["?:", ["||", "pass", "mask"], ["+", "pass", 1], 2]]]],
        choose("apply", "))", ["text", ")"], "return")], "procExpr: incorrect temporary order")


ARGUMENT_PROCEDURES = ("runPure", "emitModule", "boundary")


def entry_preamble(entry):
    """Only the runtime wrapper bypasses the external entry gate."""
    from prove_runtime import require
    require(entry[:6] == [
        ["var", "cmd", ["<", "mode", 0]], ["var", "i", 1], ["var", "s", at("spec", "f")],
        ["var", "writes", at("writeCount", "s")], ["var", "asText", ["==", at("outUnit", "s"), ["text", "$string"]]],
        ["var", "raw", [">=", "mode", 3]]] and entry[6][:2] == ["if", ["!", "raw"]] and
        not entry[6][3] and entry[6][2][0][:2] == ["if", "cmd"], "emitModule: wrong module exemption gate")
    return entry[6][2]


def entry_call_site():
    invocation = call("entryCall", at("fnName", "f"), entry_fields("abi"), at("arity", "f"), "asText", "writes", "abi")
    return ["stream", call("put", invocation)]


def check_argument_layout(procedures, functions):
    """Verify prefix selection, decoding and the order of post-call array reads."""
    from prove_runtime import require
    bodies = {p["proc"]: operations(p["body"]) for p in procedures if p["proc"] in ARGUMENT_PROCEDURES}
    require(bodies.keys() == set(ARGUMENT_PROCEDURES), "missing entry procedure")
    arity = at("arity", "f")
    row = ["*", "s", 8]
    declaration = ["var", "s", at("spec", "f")]
    width = at("extent", parameter_row("p"))
    arg = at("env", call("argumentSlot", 0, "j"))

    def offset(header, count):
        return call("entryOffset", header, count, ["slice", "extent", parameter_row(row), 8])

    def loop(index, end, *body):
        return ["while", ["<", index, end], [*body, ["set", index, ["+", index, 1]]]]

    def branch(condition, yes, no=None):
        return ["if", condition, yes, no or []]

    def action(name, *args):
        return ["do", call(name, *args)]

    def put(text):
        return action("put", ["text", text])

    def num(value):
        return action("num", value)

    slot = ["var", "p", ["+", row, "j"]]
    cell_address = call("entryCell", "base", "width", "idx")
    invalid = ["||", ["<", "x", at("lower", "p")], [">", "x", at("upper", "p")]]
    reject = action("issue", at("fnLine", "f"), ["text", "argument-range"], at("parameter", "p"))
    read = loop("idx", "width", ["var", "x", call("number", call("arg", ["+", "offset", "idx"]))],
                branch(invalid, [reject]), ["var", "address", cell_address],
                ["set", at("entryMemory", call("entrySlot", "address")), "x"])
    text_param = ["==", at("paramUnit", "p"), ["text", "$string"]]
    text_out = ["==", at("outUnit", "s"), ["text", "$string"]]

    def select(condition, yes, no):
        return ["?:", condition, ["text", yes], ["text", no]]

    decode = branch(text_param, [["var", "inputText", call("arg", "offset")],
                    branch([">", call("len", "inputText"), 4096], [
                        action("issue", at("fnLine", "f"), ["text", "string-length"], at("parameter", "p"))]),
                    ["set", arg, "inputText"]], [["set", arg, call("number", call("arg", "offset"))]])
    load = branch("width", [["set", arg, "base"], ["var", "idx", 0], read,
                            ["set", "base", call("entryEnd", "base", "width")]],
                  [decode])
    output = loop("idx", "width", ["var", "current", cell_address], put(" "), num(at("entryMemory", call("entrySlot", "current"))))
    updates = branch(at("updateCount", "p"), [["set", "base", arg], ["var", "width", width],
                                              ["var", "idx", 0], output])
    require(bodies["runPure"] == [
        declaration, branch(["!=", "argc", offset(4, arity)], [["return", 2]]),
        ["var", "j", 0], ["var", "base", 1048576],
        loop("j", arity, slot, ["var", "width", width], ["var", "offset", offset(4, "j")], load),
        ["set", at("steps"), 0], ["var", "answer", call("invoke", "f")],
        branch(text_out, [action("put", "answer")], [num("answer")]), ["set", "j", 0],
        loop("j", arity, slot, updates), ["return", call("put", ["text", "\n"])]],
        "runPure: incorrect argument layout")

    # check_trace_storage pins the four opening operations in the non-CLI
    # arm to the exemption gate, dependency scan and module header.
    entry = bodies["emitModule"]
    outer = entry_preamble(entry)
    require(outer[0][3][4:] == [branch(["==", "mode", 1], [["return", 0]]),
                                    branch(at("strings"), [put("".join(TEXT_HELPERS))])],
            "emitModule: incorrect entry selection")
    require(outer[0][2] == [put("#include <stdio.h>\n#include <stdlib.h>\n#include <errno.h>\n"),
        branch(at("strings"), [put(
            '#include <string.h>\n#define cl_text_different strcmp\n#define cl_text_length strlen\n#ifdef _WIN32\n#define WIN32_LEAN_AND_MEAN\n#include <windows.h>\n'
            '#include <shellapi.h>\n#ifdef _MSC_VER\n#pragma comment(lib,"shell32.lib")\n#endif\n'
            'static inline const char *cl_text_arg(int n, int i, char *out) {\n    int count = 0;\n'
            '    LPWSTR *args = CommandLineToArgvW(GetCommandLineW(), &count);\n    if (!args) return NULL;\n'
            '    int ok = count == n && i > 0 && i < count && WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, '
            'args[i], -1, out, 4097, NULL, NULL);\n    LocalFree(args);\n    return ok ? out : NULL;\n}\n#endif\n')])],
        "emitModule: incorrect Windows string conversion")

    reset = ["set", "i", 0]
    pre = at("pre", "s")
    parallel = ["&&", ["==", "mode", 2], ["==", "g", "f"]]
    schedule = loop("i", at("pureCount"), ["var", "g", at("schedule", "i")],
                    branch(["||", "cmd", at("reached", "g")], [
                        branch(parallel, [action("showC", "f", 1)], [action("emitUnit", "g")])]))
    cli = [put("int main(int argc,char **argv) {\n    if (argc!="), num(offset(1, arity)),
           put(") return 2;\n"), branch(arity, [put("    char *end;\n")]),
           branch(at("strings"), [put("    (void)argv;\n"), branch(arity, [put("    (void)sizeof end;\n")])])]
    initial = call("resultDeclaration", at("fnName", "f"), "asText", "writes", RESULT_FILL)
    module = [action("moduleSignature", "f", 0), ["stream", call("put", initial)]]
    check = branch(pre, [
        action("put", ["?:", "raw", ["text", "if(!("], select("cmd", "    if (!(", "    r.status = 2;\n    if (!(")]),
        action("showExpr", pre, 2), action("put", ["?:", "raw", ["text", ')) cl_stop("precondition");\n'],
                                                 select("cmd", ")) return 2;\n", ")) return r;\n")])])
    output = branch(at("updateCount", "p"), [update_output("i", width, ["+", "cmd", 2])])
    finish = select("cmd", "    return putchar('\\n')==EOF || fflush(stdout) ? 2 : 0;\n}\n",
                    "    r.status = 0;\n    return r;\n}\n")
    position = ["+", row, "i"]
    require(outer[1:] == [
        action("put", call("emitJoin", at("ownedText"), ["!", "cmd"])), action("put", call("emitSpan", at("strings", 2))),
        reset, schedule, branch("cmd", cli, module)] and entry[7:] == [
        ["var", "abi", ["?:", "raw", ["-", "mode", 1], "cmd"]], action("boundary", "f", "abi"),
        check, entry_call_site(), branch(["||", "raw", ["&&", "cmd", ["!", "writes"]]], [["return", 0]]), reset,
        loop("i", arity, ["var", "p", position], output), ["return", call("put", finish)]],
        "emitModule: incorrect argument layout")

    # The wrapper sits between an unverified caller and a verified body.
    # Its input declarations, guards and actuals must all use the same
    # parameter order. No precondition depends on the range optimization.
    full = [str(-(1 << 63)), str((1 << 63) - 1)]
    guard = next((f for f in functions if f["fn"] == "rangeGuard"), None)
    require(guard is not None and {k: v for k, v in guard.items() if k != "body"} == {
        "fn": "rangeGuard", "intent": "RangeGuard", "arithmetic": "i64", "unverified": False,
        "uses": [], "inputs": [["left", full], ["right", full]], "output": [0, 1], "requires": None,
        "ensures": ["==", "result", ["?:", ["&&", ["==", "left", full[0]], ["==", "right", full[1]]], 0, 1]]
    }, "rangeGuard: incorrect boundary contract")

    def stream(name, *args):
        return ["stream", call("put", call(name, DECIMAL_DIGITS, "j", *args))]

    view = ["var", "width", width]
    writes = at("updateCount", "p")
    signature = branch("raw", [
        stream_name(select(["==", "mode", 3], "static V w_", "static V z_"), at("fnName", "f")),
        action("put", select("args", "(", "(void")),
        action("moduleSignature", "f", 2), put("{\n")])

    # Only command lines consume argv. Windows and ordinary argv paths
    # must consume the same offset and compare the same value or cell.
    text = [stream("textInput", "mode"), branch("offset", [
        num("offset"), stream("textInput", 4), num("offset"), stream("textInput", 5)])]
    parse = [num("offset"), branch("width", [put("+j")]), put("],&end,10);\n    if (errno || end==argv["),
             num("offset"), action("put", select("width", "+j] || *end || v", "] || *end || v"))]
    failure = ["?:", "raw", ["text", ') cl_stop("argument-range");\n'], ["?:", ["!", "offset"], ["text", ") return r;\n"],
               select("width", ") return 2;\n    }\n", ") return 2;\n")]]
    left, right = at("lower", "p"), at("upper", "p")
    bounds = [view, stream("numberInput", "width", writes, "mode"), branch("offset", parse),
              stream("boundOperator", "width", "mode", 0), stream_number(left, 2),
              action("put", select("raw", "||v", " || v")),
              stream("boundOperator", "width", "mode", 1), stream_number(right, 2), action("put", failure)]
    require(bodies["boundary"] == [
        declaration, ["var", "raw", [">=", "mode", 2]], ["var", "args", arity], signature,
        ["var", "j", 0], loop("j", "args", slot,
            ["var", "offset", ["?:", ["==", "mode", 1], offset(1, "j"), 0]],
            branch(text_param, text, [branch(["||", ["!", "raw"], call("rangeGuard", left, right)], bounds)])),
        ["return", 0]],
        "boundary: incorrect argument guards")


HISTORY_FUNCTIONS = ("outputAccess", "wholeConflict", "sameName", "writeTarget", "nextIndex", "writeBorrow", "writePosition", "recordWrite",
                     "historyPrevious", "historyFirst", "historySecond", "beginWrites", "writeDebt", "finishWrites",
                     "storeStart", "storeIndex", "storeStep", "updatePosition", "updateRow", "updateSlot",
                     "stageWrite", "updateCheck", "nextUpdateCheck",
                     "writeBound", "projectRegion", "encodeRegion", "maskRegion", "regionParent", "maskMatch",
                     "historyWindow", "takeHistory", "walkStep", "historyParent",
                     "localProof", "loopPredicate", "loopOperands", "loopTurn", "beginLoopEpoch")


def check_write_rules(functions):
    """Both write paths must reserve and publish exactly the same row."""
    rule = contract_rule(functions, HISTORY_FUNCTIONS, "write history")
    full = [str(-(1 << 63)), str((1 << 63) - 1)]
    descriptor = [1, DECLARATION_ROWS-1]
    denied = ["?:", ["<", "descriptor", STATEMENT_ROWS], ["!=", "stateCode", 1], ["&&", ["<", "descriptor", FORMAL_ROWS], ["==", "declared", 0]]]
    mismatch = ["||", ["!=", "actualLow", "formalLow"], ["!=", "actualHigh", "formalHigh"]]
    outward = ["&&", ["&&", [">=", "descriptor", STATEMENT_ROWS], ["<", "descriptor", FORMAL_ROWS]], [">", "declared", 0]]
    count = ["&&", ["&&", outward, ["==", "actualLow", "formalLow"]], ["==", "actualHigh", "formalHigh"]]
    rule("outputAccess", [["tally", [0, 131071], [1]], ["descriptor", descriptor], ["declared", [0, 16]],
                          ["stateCode", [0, 3]], ["actualLow", full], ["actualHigh", full],
                          ["formalLow", full], ["formalHigh", full]], [0, 2],
         ["?:", denied, 0, ["?:", mismatch, 2, 1]], ["<", at("tally"), 131071],
         writes=["tally", 0, ["?:", count, ["+", at("tally"), 1], at("tally")]], uses=["WriteAccess"], width="i64")
    shared = ["&&", ["&&", ["!=", "writer", "other"], [">", "width", 0]], ["==", "owner", "peer"]]
    whole = ["||", ["!=", "firstKind", ["text", "slice"]], ["!=", "secondKind", ["text", "slice"]]]
    rule("wholeConflict", [["writer", [0, 7]], ["other", [0, 7]], ["width", [0, 1024]], ["owner", descriptor],
                           ["peer", full], ["firstKind", ["string"]], ["secondKind", ["string"]]],
         [0, 1], ["?:", ["&&", shared, whole], 1, 0], width="i64")
    delta = ["-", "name", "candidate"]
    rule("sameName", [["name", [1, 65535]], ["candidate", [0, 65535]]], [0, 1],
         ["?:", ["==", ["*", delta, delta], 0], 1, 0], width="i64")
    # A zero cell has no name. In a malformed declaration repeated
    # spellings still select the first row, before duplicate diagnostics.
    target = 0
    for j in reversed(range(8)):
        delta = ["-", "name", at("names", j)]
        target = ["?:", ["==", ["*", delta, delta], 0], ["+", ["*", "owner", 8], j], target]
    rule("writeTarget", [["names", [0, 65535], [8]], ["owner", [1, 1408]], ["name", [1, 65535]]],
         [0, 11271], target, uses=["SameName"], width="i64")
    predicate = 0
    for token, code in reversed((("==", 2), ("!=", 5), ("<", 1), ("<=", 3), (">", 4), (">=", 6))):
        value = code if code in (2, 5) else ["?:", ["==", "orderedText", 1], -1, code]
        predicate = ["?:", ["==", "kind", ["text", token]], value, predicate]
    rule("loopPredicate", [["kind", ["string"]], ["orderedText", [0, 1]]], [-1, 6, "Predicate"], predicate)

    def simple(side):
        return ["||", ["==", side, ["text", "num"]], ["==", side, ["text", "id"]]]

    rule("loopOperands", [["left", ["string"]], ["right", ["string"]]], [0, 1],
         ["?:", ["&&", simple("left"), simple("right")], 1, 0])
    rule("loopTurn", [["mode", [0, 2]], ["remaining", [1, 17]], ["condition", [0, 1]]], [-1, 2],
         ["?:", ["==", "condition", 0], 0, ["?:", ["!=", "mode", 2], 1, ["?:", ["==", "remaining", 1], -1, 2]]])
    can_step = ["&&", ["<", at("stamp"), 8191], ["<", at("epochCell"), 2147483647]]
    rule("beginLoopEpoch", [["stamp", [0, 8191], [1]], ["epochCell", [0, 2147483647], [1]]], [0, 8191],
         ["?:", can_step, ["+", at("stamp"), 1], 0],
         writes=[["stamp", 0, ["?:", can_step, ["+", at("stamp"), 1], at("stamp")]],
                 ["epochCell", 0, ["?:", can_step, ["+", at("epochCell"), 1], at("epochCell")]]])
    candidate = ["+", "used", 1]
    rule("nextIndex", [["used", [0, 1048576, "Slot"]], ["capacityLimit", [1, 1048576, "Slot"]]],
         [0, 1048575, "Slot"], ["?:", ["<", candidate, "capacityLimit"], candidate, 0])
    # Packed history rows are decoded in the same units as recordWrite.
    radix = 32768
    packed = [["entry", [1 << 30, 158313568272383]]]
    upper = ["/", "entry", radix]
    rule("historyPrevious", packed, [-16383, 131056], ["-", ["/", upper, radix], 16384], width="i64")
    rule("historyFirst", packed, [0, radix - 1], ["%", upper, radix], width="i64")
    rule("historySecond", packed, [0, radix - 1], ["%", "entry", radix], width="i64")
    link = [0, 131056]
    rule("beginWrites", [["head", link, [1]], ["remaining", [0, 16], [1]], ["declared", [0, 16]]],
         [0, 0], 0, writes=[["head", 0, 0], ["remaining", 0, "declared"]])
    def debt(declared, remaining, head):
        empty = ["/", ["-", radix - 1, head], radix - 1]
        return ["*", declared, ["+", remaining, empty]]

    clear = ["==", "result", 0]
    missing = ["||", [">", "remaining", 0], ["==", "head", 0]]
    rule("writeDebt", [["declared", [0, 16]], ["remaining", [0, 16]], ["head", [0, radix - 1]]],
         [0, 16 * 17], ["&&", ["==", "result", debt("declared", "remaining", "head")],
                         ["?:", ["==", "declared", 0], clear, ["?:", missing, [">", "result", 0], clear]]],
         full_post=True)

    first = 0
    for i in reversed(range(8)):
        pending = debt(at("declared", i), at("remaining", i), at("head", i))
        first = ["?:", [">", pending, 0], ["+", "start", i] if i else "start", first]
    def cursor(first, current):
        return ["+", ["*", first, radix], current]

    maximum = radix**2 - 1
    high, low = ["/", "result", radix], ["%", "result", radix]
    start = ["==", "result", cursor("first", "first")]
    start = ["&&", ["&&", start, ["==", high, "first"]], ["==", low, "first"]]
    rule("storeStart", [["first", [0, radix - 1]]], [0, maximum],
         ["&&", start, ["||", ["==", "result", 0], [">", low, 0]]], full_post=True)
    snapshots = [["saved", i, cursor(at("head", i), at("head", i))] for i in range(8)]
    rule("finishWrites", [["head", [0, radix - 1], [8]], ["saved", [0, maximum], [8]],
                          ["remaining", [0, 16], [8]], ["declared", [0, 16], [8]], ["start", [8, 11264]]],
         [0, 11271], first, writes=snapshots + [["head", i, 0] for i in range(8)], uses=["WriteDebt", "StoreStart"])

    pos = ["?:", ["<", "pass", "total"], "pass", ["-", "pass", "total"]]
    rule("updatePosition", [["pass", [0, 31]], ["total", [1, 16]]], [0, 15],
         ["&&", ["==", "result", pos], ["<", "result", "total"]],
         ["<", "pass", ["*", 2, "total"]], full_post=True)
    owner = ["owner", [1, 1408]]
    count = ["total", [1, 16]]
    group, prior = ["groupId", [1, 16]], ["priorId", [0, 15]]
    position = ["position", [0, 15]]
    limit = ["*", 2, "total"]
    row_owner = ["==", ["/", "result", 16], "owner"]
    slot = ["%", "result", 16]

    def selection(offset):
        address = ["+", ["*", "owner", 16], offset]
        return ["&&", ["&&", ["&&", ["==", "result", address], row_owner],
                       ["<", slot, "total"]], ["==", slot, offset]]

    rule("updateRow", [owner, position], [16, 22543],
         ["&&", ["&&", ["==", "result", ["+", ["*", "owner", 16], "position"]], row_owner],
          ["==", slot, "position"]], full_post=True)
    rule("updateSlot", [owner, ["pass", [0, 31]], count], [16, 22543], selection(pos),
         ["<", "pass", limit], uses=["UpdatePosition", "UpdateRow"], full_post=True)

    # The second pass is unreachable during a definition check. A real
    # call must stage exactly one matching key/value pair before advancing.
    step = ["+", "position", 1]
    following = ["?:", ["<", step, "total"], step, ["?:", ["==", "frame", 0], limit, "total"]]
    boundary = ["?:", ["==", "result", "total"], ["&&", [">", "frame", 0], ["==", step, "total"]],
                ["||", ["<", "result", "total"], ["==", "result", limit]]]
    rule("stageWrite", [["keys", [0, 32767], [16]], ["values", [0, 32767], [16]], position, count,
                        ["frame", [0, 65472]], ["indexId", [33, 32767]], ["valueId", [33, 32767]]],
         [1, 32], ["&&", ["&&", ["&&", ["==", "result", following], [">", "result", "position"]],
                           ["<=", "result", limit]], boundary], ["<", "position", "total"],
         writes=[["keys", "position", "indexId"], ["values", "position", "valueId"]], full_post=True)
    earlier = ["<", "priorId", "groupId"]
    rule("updateCheck", [owner, group, prior, count], [16, 22543],
         selection(["?:", ["==", "groupId", "total"], "priorId", "groupId"]),
         ["&&", earlier, ["<=", "groupId", "total"]], uses=["UpdateRow"], full_post=True)
    column = ["+", "priorId", 1]
    end = ["==", column, "groupId"]
    new_group = ["+", "groupId", 1]
    first = ["*", "groupId", 16]
    group_out = ["/", "result", 16]
    transition = ["?:", end, ["*", new_group, 16], ["+", first, column]]
    progress = ["&&", ["==", "result", transition], [">", "result", ["+", first, "priorId"]]]
    row_check = ["==", group_out, ["?:", end, new_group, "groupId"]]
    col_check = ["==", slot, ["?:", end, 0, column]]
    rule("nextUpdateCheck", [group, prior], [17, 272],
         ["&&", ["&&", ["&&", progress, row_check], col_check], ["<", slot, group_out]], earlier, full_post=True)
    row = ["%", "current", radix]
    rule("storeIndex", [["current", [1, maximum]]], [1, radix - 1], row, [">", row, 0])
    # The high field survives a miss until the oldest record. Carrying
    # the saved head into the low field then prevents a second restart.
    prior = ["-", ["/", upper, radix], 16384]
    value = ["%", "entry", radix]
    valid = ["||", ["==", "first", 0], ["<=", "current", "first"]]
    pre = ["&&", ["&&", valid, [">=", value, 33]], ["<", prior, "current"]]
    miss = ["?:", ["==", prior, 0], "first", cursor("first", prior)]
    step = ["?:", ["==", "verdict", 1], ["-", value], miss]
    next_head = ["||", ["==", high, 0], ["&&", ["==", high, "first"], ["<=", low, high]]]
    live = ["||", ["<=", "result", 0], ["&&", [">", low, 0], next_head]]
    post = ["==", "result", step]
    for bound in (["<", "result", cursor("first", "current")], live,
                  ["||", [">=", "result", 0], [">=", ["-", "result"], 33]]):
        post = ["&&", post, bound]
    limits = [16384 * radix**2, (16384 + radix) * radix**2 - 1]
    rule("storeStep", [["first", [0, radix - 1]], ["current", [1, radix - 1]],
                       ["entry", limits], ["verdict", [-1, 1]]], [-32767, maximum], post, pre,
         uses=["HistoryPrevious", "HistorySecond"], width="i64", full_post=True)

    radix = 32768 - 32
    matches = ["==", "descriptor", ["/", "binding", radix]]
    rule("writeBorrow", [["site", [0, STATEMENT_ROWS - 1]], ["descriptor", [0, DECLARATION_ROWS - 1]],
                         ["indexId", [0, 32767]], ["binding", [radix, DECLARATION_ROWS * radix - 1]]], [0, 1],
         ["?:", ["&&", ["&&", [">", "site", 0], matches], [">=", "indexId", 33]], 1, 0], uses=["ViewOwner"])

    owner = [["owner", [1, 1408]], ["descriptor", [1, DECLARATION_ROWS - 1]]]
    local = ["||", ["<", "descriptor", STATEMENT_ROWS], [">=", "descriptor", FORMAL_ROWS]]
    external = ["&&", [">=", "descriptor", STATEMENT_ROWS], ["<", "descriptor", FORMAL_ROWS]]
    base = ["+", STATEMENT_ROWS, ["*", "owner", 8]]
    end = ["+", STATEMENT_ROWS + 8, ["*", "owner", 8]]
    valid = ["||", local, ["&&", ["<=", base, "descriptor"], ["<", "descriptor", end]]]
    pos = ["?:", local, 8, ["-", "descriptor", base]]
    rule("writePosition", owner, [0, 8], pos, valid, width="i64")

    head, used, quota = at("head"), at("used"), at("remaining", pos)
    space = ["<", used, 32767]
    spent = ["&&", ["&&", ["&&", space, [">=", "descriptor", STATEMENT_ROWS]], ["<", "descriptor", FORMAL_ROWS]], [">", quota, 0]]
    accepted = ["&&", space, ["||", local, ["!=", quota, 0]]]
    exhausted = ["&&", external, ["==", quota, 0]]
    status = ["?:", ["==", used, 32767], -1, ["?:", exhausted, 0, 1]]
    entry = ["+", ["+", ["*", ["+", head, STATEMENT_ROWS], 1 << 30], ["*", "indexId", 32768]], "valueId"]
    writes = [["remaining", pos, ["?:", spent, ["-", quota, 1], quota]],
              ["record", 0, ["?:", accepted, entry, at("record")]],
              ["head", 0, ["?:", accepted, ["+", used, 1], head]],
              ["used", 0, ["?:", accepted, ["+", used, 1], used]]]
    rule("recordWrite", [["remaining", [0, 16], [9]], ["head", [1 - STATEMENT_ROWS, 32767], [1]],
                         ["record", [0, 158313568272383], [1]], ["used", [0, 32767], [1]], *owner,
                         ["indexId", [33, 32767]], ["valueId", [33, 32767]]], [-1, 1], status,
         ["&&", ["<=", head, used], valid], writes, ["HistoryEntry", "WritePosition"], width="i64")

    # Ordinary writes store two symbolic rows. A loop region instead
    # holds a first index and an exclusive end, which can equal 2^20.
    cells, stride, bank = 1 << 20, 1 << 21, 1 << 41
    def nonempty(name):
        start, end = ["/", name, stride], ["%", name, stride]
        return ["&&", ["<", start, end], ["<=", end, cells]]

    def span_ok(name):
        return ["||", ["==", name, 0], nonempty(name)]

    def pack(start, end, size):
        return ["+", ["+", ["*", start, stride], end], size]

    invalid = ["||", ["<", "startLow", 0], ["<", "startHigh", "startLow"]]
    for start in ("startHigh", "startLow"):
        invalid = ["||", invalid, [">", ["+", start, "width"], "cellLimit"]]
    inside = ["&&", ["<", "firstIndex", "pastIndex"], ["<=", "pastIndex", "width"]]
    window = pack("startLow", "startHigh", "width")
    subset = pack(["+", "startLow", "firstIndex"], "startHigh", "pastIndex")
    bounds = ["?:", invalid, 0, ["?:", inside, subset, window]]
    offset, span = [-1, cells - 1], [0, (cells - 1) * stride + cells]
    # Intersect the two bounds in signed arithmetic before encoding any
    # offset. Neither an unknown actual nor an absent formal is evidence.
    wide = [str(-(1 << 63)), str((1 << 63) - 1)]
    choose_actual = ["&&", ["==", "known", 1], ["||", ["==", "declared", 0],
        ["?:", ["==", "upperSide", 0], [">=", "actual", "formal"], ["<=", "actual", "formal"]]]]
    valid_actual = ["&&", [">=", "actual", 0], ["<", "actual", 1048576]]
    valid_formal = ["&&", ["&&", ["==", "declared", 1], [">=", "formal", 0]], ["<", "formal", 1048576]]
    rule("writeBound", [["actual", wide], ["formal", wide], ["known", [0, 1]], ["declared", [0, 1]],
                        ["upperSide", [0, 1]]], offset, ["?:", choose_actual,
         ["?:", valid_actual, "actual", -1], ["?:", valid_formal, "formal", -1]], uses=["LiteralOffset"], width="i64")
    cell = [0, cells - 1]
    rule("projectRegion", [["startLow", offset], ["startHigh", offset], ["width", [1, 1024]],
                           ["firstIndex", cell], ["pastIndex", [0, cells]], ["cellLimit", [1024, cells]]], span,
         ["&&", ["==", "result", bounds], span_ok("result")], width="i64", full_post=True)
    links = [1 - STATEMENT_ROWS, 131056]
    top = str((links[1] + STATEMENT_ROWS + 1) * bank - 1)
    entries = [bank, top]
    def record(link):
        return ["+", ["*", ["+", link, STATEMENT_ROWS], bank], "span"]

    def parent(entry):
        return ["-", ["/", entry, bank], STATEMENT_ROWS]

    post = ["==", "result", record("prior")]
    payload = ["%", "result", bank]
    for check in (["==", parent("result"), "prior"], ["==", payload, "span"],
                  ["==", ["/", payload, stride], ["/", "span", stride]],
                  ["==", ["%", payload, stride], ["%", "span", stride]]):
        post = ["&&", post, check]
    rule("encodeRegion", [["prior", links], ["span", span]], entries, post, nonempty("span"),
         width="i64", full_post=True)
    whole = ["||", ["==", "span", 0], ["==", used, 8191]]
    prior = ["||", ["<=", head, -8193], [">=", head, ["-", used]]]
    rule("maskRegion", [["head", links, [1]], ["record", [0, top], [1]],
                       ["used", [0, 8191], [1]], ["site", [1, 8191]], ["span", span]], [0, 0], 0,
         ["&&", prior, span_ok("span")],
         [["head", 0, ["?:", whole, ["-", -8192, "site"], ["-", -1, used]]],
          ["record", 0, ["?:", whole, at("record"), record(head)]],
          ["used", 0, ["?:", whole, used, ["+", used, 1]]]], ["EncodeRegion"], width="i64")
    rule("regionParent", [["entry", entries]], links, parent("entry"), width="i64")
    payload = ["%", "entry", bank]
    begin, end = ["/", payload, stride], ["%", payload, stride]
    invalid = ["||", ["||", ["<", "left", 0], [">", "right", cells - 1]], [">", "left", "right"]]
    overlap = ["&&", ["<", "left", end], [">=", "right", begin]]
    rule("maskMatch", [["left", wide], ["right", wide], ["entry", entries]], [-1, 0],
         ["?:", ["||", invalid, overlap], -1, 0],
         ["&&", ["<", begin, end], ["<=", end, cells]], width="i64")
    # A mixed chain has two independent high-water marks. The radix,
    # table capacities, meter and both failure paths are part of the ABI.
    radix = 1 << 15
    limits = [["regions", [0, 8191]], ["writes", [0, radix-1]]]
    largest = 8192 * radix - 1
    def unpack(value):
        return ["/", value, radix], ["%", value, radix]

    r, w = unpack("result")
    packed = ["+", ["*", "regions", radix], "writes"]
    rule("historyWindow", limits, [0, largest],
         ["&&", ["&&", ["==", "result", packed], ["==", r, "regions"]], ["==", w, "writes"]], full_post=True)
    meter = ["meter", [0, 10000000], [1]]
    tick = ["meter", 0, ["?:", ["<", at("meter"), 10000000], ["+", at("meter"), 1], at("meter")]]
    full = ["==", at("meter"), 10000000]
    positive = [">", "head", 0]
    region_index = ["-", -1, "head"]
    store_index = ["-", "head", 1]

    def consume(regions, stores):
        valid_store = ["&&", positive, ["<=", "head", stores]]
        valid_region = ["&&", ["<", "head", 0], ["<=", ["-", "head"], regions]]
        return ["?:", valid_store, ["-", ["+", ["*", regions, radix], "head"], 1],
                ["?:", valid_region, ["+", ["*", region_index, radix], stores], -1]]

    progress = ["<", ["+", r, w], ["+", "regions", "writes"]]
    store = ["&&", ["&&", ["==", r, "regions"], ["==", w, store_index]], ["<=", "head", radix-1]]
    mask = ["&&", ["&&", ["==", w, "writes"], ["==", r, region_index]], ["<", region_index, 8191]]
    post = ["==", "result", ["?:", full, -1, consume("regions", "writes")]]
    safe = ["||", ["<", "result", 0], ["&&", progress, ["?:", positive, store, mask]]]
    rule("takeHistory", [meter, *limits, ["head", links]], [-1, largest], ["&&", post, safe],
         writes=tick, uses=["HistoryWindow", "ChargeSteps"], full_post=True)
    fresh = consume(at("counts"), at("counts", 1))
    rule("walkStep", [meter, ["prior", [-1, largest]], ["counts", [0, radix-1], [3]], ["head", links]],
         [-1, largest], ["?:", full, -1, ["?:", ["==", "prior", -1], fresh, consume(*unpack("prior"))]],
         ["<=", at("counts"), 8191], tick, ["TakeHistory"])
    mask_layout = ["&&", ["<", "head", 0], [">=", "entry", bank]]
    store_layout = ["&&", positive, ["<=", "entry", 158313568272383]]
    rule("historyParent", [["head", [-8191, radix-1]], ["entry", [1 << 30, top]]], links,
         ["-", ["?:", ["<", "head", 0], ["/", "entry", bank], ["/", upper, radix]], STATEMENT_ROWS],
         ["||", mask_layout, store_layout], uses=["HistoryPrevious", "RegionParent"], width="i64")

    def action(k):
        return ["==", "k", ["text", k]]

    store = ["||", action("set"), ["&&", action("var"), ["!=", "width", -1048577]]]
    decision = ["?:", store, 5, 0]
    for code, k in reversed(list(enumerate(("while", "return", "assert", "if"), 1))):
        decision = ["?:", action(k), code, decision]
    rule("localProof", [["k", ["string"]], ["width", [-1048577, 1024]]], [0, 5], decision)


HISTORY_PROCEDURES = ("readClause", "checkPath", "proveBlock", "checkStore", "applyUpdate",
                      "proveUpdate", "storedCell", "havocBlock", "sameTermOperand",
                      "bindFlow", "bindWriteCall", "bindBranches", "symbolic", "proveLoop")


def check_proof_block(block):
    """Check all paths from a classified statement to the next instruction or return."""
    from prove_runtime import require
    kind = call("localProof", at("action", "i"), at("extent", "i"))
    failed = ["&&", ["==", "k", 3], ["!", at("lo", "v")]]
    arm = ["?:", at("lo", "v"), at("yes", "i"), at("no", "i")]
    result = ["?:", ["==", "k", 2], "v", ["?:", ["==", "k", 4], call("proveBlock", arm), 0]]
    evaluated = [
        ["var", "v", call("symbolic", at("rhs", "i"), 0, 0)],
        ["if", failed, [["do", call("issue", at("stLine", "i"), ["text", "assertion"], ["text", "proof required"])]], []],
        ["set", "out", result],
        ["if", ["==", "k", 5], [["do", call("checkStore", "i", "v", 0, 0, 0, 0)]], []]]
    require(block == [["while", "i", [
        ["var", "k", kind], ["var", "out", 0],
        ["if", ["==", "k", 1], [["set", "out", call("proveLoop", "i")]], [["if", "k", evaluated, []]]],
        ["if", "out", [["return", "out"]], []], ["set", "i", at("after", "i")]]], ["return", 0]],
        "proveBlock: unchecked return expression or incorrect direct store arguments")


def check_write_history(procedures):
    """Connect the verified counter and history operations to actual owners."""
    from prove_runtime import require
    bodies = {p["proc"]: operations(p["body"]) for p in procedures if p["proc"] in HISTORY_PROCEDURES}
    require(bodies.keys() == set(HISTORY_PROCEDURES), "missing write history procedure")
    for resource, owners in (
        ("writeTarget", {"readClause"}), ("remainingWrites", {"checkPath", "checkStore", "proveUpdate"}),
        ("stores", {"checkStore", "storedCell", "proveUpdate"}),
        ("regionHistory", {"storedCell", "havocBlock"}), ("regionCount", {"checkPath", "havocBlock", "checkStore", "proveLoop", "storedCell"}),
        ("storeRow", {"interval", "checkPath", "procBlock"}),
        ("loopPredicate", {"symbolic"}), ("loopOperands", {"symbolic"}),
        ("loopKind", {"bindBranches", "proveLoop"}), ("loanCount", {"bindFlow", "bindWriteCall", "bindBranches"}),
        ("transition", {"bindFlow"}), ("bindingFault", {"bindFlow"}),
        ("beginBinding", {"bindFlow"}), ("writeGate", {"checkBlock"}), ("localGate", {"bindFlow"}),
        ("writeContext", {"bindWriteCall", "bindBuffers"}),
        ("publishLocal", set()), ("placeLocal", {"bindFlow"}), ("changeAccess", set()),
        ("localInitializer", {"bindFlow"}), ("localProof", {"proveBlock"}),
        ("accessRow", {"bindBranches"}), ("saveAccess", {"bindBranches"}), ("mergeAccess", {"bindBranches"}),
        ("requireWrite", {"bindFlow"}), ("outputAccess", {"bindWriteCall"}), ("wholeConflict", {"bindWriteCall"}),
        ("loopTurn", {"proveLoop"}), ("beginLoopEpoch", {"proveLoop"}), ("loopPlan", {"bindBranches"}),
        ("writeBound", {"havocBlock"}), ("projectRegion", {"havocBlock"}), ("maskRegion", {"havocBlock"}),
        ("regionParent", set()), ("maskMatch", {"storedCell"}), ("encodeRegion", set()),
        ("historyParent", {"storedCell"}), ("walkStep", {"storedCell"}), ("takeHistory", set()), ("historyWindow", set()),
        ("historyFirst", {"storedCell", "proveUpdate"}), ("historyPrevious", set()),
        ("storeIndex", {"proveUpdate"}), ("storeStep", {"proveUpdate"}), ("updatePosition", set()),
        ("stageWrite", {"applyUpdate"}), ("updateSlot", {"applyUpdate"}), ("updateRow", {"proveUpdate"}),
        ("updateCheck", {"proveUpdate"}), ("nextUpdateCheck", {"proveUpdate"}),
        ("plannedKey", {"applyUpdate", "proveUpdate"}), ("plannedValue", {"applyUpdate", "proveUpdate"}),
        ("historySecond", {"storedCell"}),
        ("recordWrite", {"checkStore"}), ("writeBorrow", {"checkStore"}),
        ("checkStore", {"proveBlock", "applyUpdate"}), ("applyUpdate", {"symbolicCall", "proveUpdate"}),
        ("finishWrites", {"proveUpdate"}), ("updateHead", {"proveUpdate"})):
        require({p["proc"] for p in procedures if resource in p["uses"]} == owners,
                resource + ": incorrect write history dependencies")

    def action(name, *args):
        return ["do", call(name, *args)]

    def fail(condition, line, code, detail):
        return ["if", condition, [action("issue", line, ["text", code], detail)], []]

    def advance(i):
        return ["set", i, ["+", i, 1]]

    def loop(i, end, *body):
        return ["while", ["<", i, end], [*body, advance(i)]]

    start, base = ["*", "s", 8], ["*", "s", 16]
    param, clause = ["+", start, "j"], ["+", base, "k"]
    inputs, total = at("inputs", "s"), at("updateSize", "s")
    desc, name = parameter_row("p"), at("parameter", "p")
    require(bodies["readClause"] == [
        ["var", "at", call("row", "currentToken")], ["var", "json", ["!=", at("wire"), 0]],
        ["if", ["&&", ["!", "json"], ["!", call("readWord", ["text", "updates"])]], [["return", 0]], []],
        ["var", "name", ["?:", ["<", total, 16], call("readWord", -2),
                         call("issue", "at", ["text", "update-limit"], at("intentName", "s"))]],
        ["var", "p", call("writeTarget", ["slice", "parameter", start, 8], "s", "name")],
        fail(["||", ["!", "p"], ["!", at("extent", desc)]], "at", "update-parameter", "name"),
        ["var", "u", call("declareWrite", cell("updateSize", "s"), cell("writeCount", "s"),
                          cell("updateCount", "p"), "s")],
        ["set", at("updateLine", "u"), "at"], ["set", at("updateParam", "u"), "p"],
        action("need", ["?:", "json", ["text", ","], ["text", "["]]),
        ["set", at("updateIndex", "u"), call("graphExpr", "json")],
        ["if", ["!", "json"], [action("need", ["text", "]"])], []],
        action("need", ["?:", "json", ["text", ","], ["text", "="]]),
        ["set", at("updateValue", "u"), call("graphExpr", "json")],
        action("need", ["?:", "json", ["text", "]"], ["text", ";"]]), ["return", 1]],
        "readClause: incorrect write declaration")

    path = bodies["checkPath"]
    init = path[6][2]
    require(path[5] == ["var", "j", 0] and path[6][:2] == ["while", ["<", "j", at("arity", "f")]]
            and len(init) == 3 and init[0] == ["var", "descriptor", parameter_row(["+", start, "j"])]
            and init[1][:3] == ["if", at("extent", "descriptor"), [
                action("beginWrites", cell("lastStore", "descriptor"), cell("remainingWrites", "j"),
                       at("updateCount", param)), ["set", at("env", "j"), "descriptor"]]]
            and init[2] == advance("j") and path[15] == action("proveUpdate", "s"),
            "checkPath: incorrect write initialization or exit")

    params = {p["proc"]: p["args"] for p in procedures if p["proc"] in HISTORY_PROCEDURES}
    require(params["checkStore"] == ["i", "v", "e", "d", "x", "binding"] and
            params["applyUpdate"] == ["e", "s", "base"], "incorrect write parameters")
    check_proof_block(bodies["proveBlock"])

    forwarded = fail(["!", call("writeBorrow", "i", "d", "x", "binding")], at("loc", "e"),
                     "update-context", ["text", "borrow"])
    external = [">=", "d", STATEMENT_ROWS]
    parameter = at("parameter", ["-", "d", STATEMENT_ROWS])
    bad_value = action("issue", at("stLine", "i"),
                       ["?:", external, ["text", "update-value"], ["text", "local-range"]],
                       ["?:", "l", at("val", "l"), at("variable", "i")])
    direct = [
        ["var", "l", at("lhs", "i")], ["set", "d", ["?:", "l", at("target", "l"), "i"]],
        ["if", ["!", call("inRange", "v", at("varLo", "d"), at("varHi", "d"))], [bad_value], []],
        ["if", at("extent", "d"), [
            ["if", "l", [["set", "x", call("proveWindow", "l", 0)]], [["set", at("lastStore", "d"), 0]]]],
            [["set", at("env", at("varSlot", "d")), "v"]]]]
    candidate = call("nextIndex", at("regionCount", 1), 32768)
    publish = [
        ["var", "ok", call("recordWrite", "remainingWrites", cell("lastStore", "d"), cell("stores", candidate),
                           cell("regionCount", 1), at("spec", at("currentFn")), "d", "x", "v")],
        ["return", ["?:", ["==", "ok", 1], 0, call("issue", at("stLine", "i"),
                   ["?:", "ok", ["text", "proof-budget"], ["text", "update-multiple"]],
                   ["?:", "ok", ["text", "write history"], parameter])]]]
    require(bodies["checkStore"] == [["if", "e", [forwarded], direct], ["if", "x", publish, []], ["return", 0]],
            "checkStore: incorrect direct store or forwarding guard")

    # Resolve every index and value before recording any callee write.
    line, key, value = at("updateLine", "u"), at("plannedKey", "k"), at("plannedValue", "k")
    done = ["return", 0]
    read_total = ["var", "total", total]
    label = at("parameter", ["-", "d", 16384])
    argument = ["%", "d", 8]
    binding = at("env", ["+", "base", argument])
    index = ["?:", "base", call("add", call("viewOffset", binding), "x", 0, line), "x"]
    stage = [
        ["var", "x", call("symbolic", at("updateIndex", "u"), "base", 0)],
        fail(["!", call("inRange", "x", 0, ["-", at("extent", "d"), 1])], line, "update-index", label),
        ["var", "v", call("symbolic", at("updateValue", "u"), "base", 0)],
        fail(["!", call("inRange", "v", at("varLo", "d"), at("varHi", "d"))], line, "update-value", label),
        ["set", "pass", call("stageWrite", "plannedKey", "plannedValue", "k", "total", "base", index, "v")]]
    target = at("target", at("child", call("childEdge", "e", argument)))
    publish = [action("checkStore", at("writeSite", "e"), value, "e", target, key, binding), advance("pass")]
    slot = ["var", "k", ["%", "u", 16]]
    require(bodies["applyUpdate"] == [read_total, ["var", "pass", 0],
        ["while", ["<", "pass", ["*", 2, "total"]], [
            ["var", "u", call("updateSlot", "s", "pass", "total")], slot,
            ["var", "d", parameter_row(at("updateParam", "u"))],
            ["if", ["<", "pass", "total"], stage, publish]]], done],
        "applyUpdate: incorrect stage, forwarded write or phase transition")

    finish = call("finishWrites", ["slice", "lastStore", parameter_row("start"), 8],
                  "updateHead", ["slice", "remainingWrites", 0, 8], ["slice", "updateCount", "start", 8], "start")
    restore = [["var", "start", start], ["var", "missing", finish],
               fail("missing", at("intentLine", "s"), "update-required", at("parameter", "missing"))]
    line = "at"
    other = at("plannedKey", "h")
    shared = ["==", at("updateParam", call("updateRow", "s", "h")), "p"]
    possible = call("matchCell", key, other, line)
    apart = call("compareReads", key, other, ["text", "!="], line, "a", 0)
    distinct = [fail(["&&", ["&&", shared, possible], ["!", apart]], line, "update-overlap", name)]
    head = at("updateHead", ["%", "p", 8])
    entry = at("stores", call("storeIndex", "id"))
    x = call("historyFirst", "entry")
    first = [">", "id", 32768]
    verdict = ["?:", first, call("matchCell", x, key, line),
               call("compareReads", x, key, ["text", "=="], line, "a", 0)]
    step = call("storeStep", ["/", "id", 32768], call("storeIndex", "id"), "entry", verdict)
    found = ["-", "id"]
    match = [["var", "b", at("updateValue", "u")], ["var", "id", head],
             ["while", [">", "id", 0], [["var", "entry", entry], ["set", "id", step]]],
             fail(["!", "id"], line, "update-index", name),
             fail(["!", call("compareReads", found, value, ["text", "=="], at("loc", "b"), "b", 0)],
                  at("loc", "b"), "update-value", name)]
    group = ["/", "pass", 16]
    passes = ["while", ["<=", group, "total"], [
        ["var", "h", ["%", "pass", 16]], ["var", "u", call("updateCheck", "s", group, "h", "total")], slot,
        ["var", "p", at("updateParam", "u")], ["var", "a", at("updateIndex", "u")], ["var", "at", at("loc", "a")],
        ["if", ["<", group, "total"], distinct, match], ["set", "pass", call("nextUpdateCheck", group, "h")]]]
    empty = ["if", ["!", "total"], [done], []]
    require(bodies["proveUpdate"] == [read_total, empty, *restore, action("applyUpdate", 0, "s", 0),
            ["var", "pass", 16], passes, done], "proveUpdate: incomplete write proof")
    check_region_history(bodies)
    check_loop_writes(bodies)


def loop_probe_answer():
    first = call("orderSign", at("lo", "x"), at("hi", "y"))
    last = call("orderSign", at("hi", "x"), at("lo", "y"))
    known = call("orderAnswer", "probe", call("knownOrder", "x", "y", 0))
    return ["if", "probe", [["var", "truth", call("decideRelation", "probe", first, last)],
            ["return", ["==", ["?:", ["==", "truth", 2], known, "truth"], 0]]], []]


def check_loop_writes(bodies):
    """Trace direct and forwarded writes from binding through every loop turn."""
    from prove_runtime import require

    def when(test, *body):
        return ["if", test, list(body), []]

    def leave(condition, value):
        return when(condition, ["return", value])

    bind = flow_body(bodies)
    require(bind[5] == begin_binding() and bind[9:12] == target_binding(),
        "bindFlow: wrong direct write permission")
    # The caller publishes its site after checking all write permissions.
    # Both proof consumers read the same bound argument via child and target.
    checked_call = bodies["bindWriteCall"]
    start, inputs = ["*", "s", 8], at("inputs", "s")
    bad_context = call("issue", at("loc", "e"), ["text", "update-context"], at("val", "e"))
    require(checked_call[:3] == [
        ["var", "i", write_context()], leave(["<=", "i", 0], ["?:", "i", bad_context, 0]),
        ["var", "p", start]] and checked_call[4:] == [["set", at("writeSite", "e"), "i"], ["return", 0]],
        "bindWriteCall: incomplete write binding")
    # One full-array borrow aliases every other view of that storage.
    # Only a pair of slices can defer separation to the caller's proof.
    def child(j):
        return at("child", ["+", ["*", "e", 8], j])

    def param(j):
        return ["+", ["*", "s", 8], j]

    view = at("extent", parameter_row(param("h")))
    arg = ["%", "p", 8]
    conflict = call("wholeConflict", arg, "h", view, "d", at("target", child("h")),
                    at("op", "argNode"), at("op", child("h")))
    reject = ["do", call("issue", at("loc", "e"), ["text", "update-alias"], at("val", "argNode"))]
    peers = ["while", ["<", "h", inputs], [when(conflict, reject), ["set", "h", ["+", "h", 1]]]]
    output = when(at("updateCount", "p"), ["var", "argNode", child(arg)], *write_permission("argNode"),
                  ["var", "h", 0], peers)
    require(checked_call[3] == ["while", ["<", "p", ["+", start, inputs]], [output, ["set", "p", ["+", "p", 1]]]],
            "bindWriteCall: wrong forwarded write permission")
    parent = bodies["bindBranches"]
    body = at("yes", "i")
    require(parent[3:6] == [["var", "prior", at("loanCount")],
            ["var", "left", call("bindFlow", "f", body, "n", ["+", "depth", 1], "used", "resume")],
            ["set", at("loopKind", "i"), call("loopPlan", "prior", at("loanCount"), "left")]],
            "bindBranches: incomplete loop write summary")

    def evaluate(table):
        return call("symbolic", at(table, "i"), 0, 0)

    def fail(test, code, detail):
        return when(test, ["do", call("issue", "at", ["text", code], ["text", detail])])

    # Ordered strings must evaluate the original guard. The positive
    # predicate cases are comparisons, so the leaf, call, conditional,
    # unary and short-circuit branches cannot consume this request.
    ops = bodies["symbolic"]
    base = ["*", "e", 8]
    lhs, rhs = at("child", base), at("child", ["+", base, 1])
    leaves = call("loopOperands", at("op", lhs), at("op", rhs))
    condition = at("lo", call("symbolic", "e", 0, 0))
    probe = [["set", "probe", call("loopPredicate", "k", "ordered")],
             leave(["<=", "probe", 0], ["&&", ["<", "probe", 0], ["!", condition]]),
             leave(["!", leaves], 0)]
    charge = [["var", "charged", call("chargeSteps", "steps", 1)],
              when(["!", "charged"], ["do", call("error", ["text", "proof-budget"])])]
    literal = ["||", ["==", "k", ["text", "num"]], ["==", "k", ["text", "text"]]]
    require(ops[:6] == [["var", "k", at("op", "e")], ["var", "ordered", ["==", at("slot", "e"), 2]],
                        ["var", "probe", 0], ["if", ["==", "demand", 2], probe, charge],
                        ["var", "at", at("loc", "e")], leave(literal, constant_row(symbolic_literal()))] and
            ops[7] == leave(["==", "k", ["text", "call"]], call("symbolicCall", "e", "frame")) and
            ops[10] == ["var", "x", symbolic_left()] and
            ops[16:18] == [["var", "y", call("symbolic", rhs, "frame", 0)], loop_probe_answer()],
            "symbolic: incorrect initial guard comparison")

    invalid = ["!", at("lo", evaluate("invExpr"))]
    budget = call("issue", "at", ["text", "proof-budget"], ["text", "loop"])
    induction = when(["!", "mode"], leave(call("symbolic", at("rhs", "i"), 0, 2), 0),
                     ["var", "stamp", call("beginLoopEpoch", cell("regionCount", 2), "epoch")],
                     ["if", "stamp",
                      [["do", call("havocBlock", body, at("scopeAt", "i"), "stamp")],
                       ["set", at("corner"), 0], leave(invalid, -1)],
                      [["set", "remaining", 0]]])
    step = [["var", "turn", call("loopTurn", "mode", "remaining", at("lo", evaluate("rhs")))],
            leave(["!", "turn"], 0),
            fail(["<", "turn", 0], "update-loop", "more than 16 iterations"),
            ["var", "before", evaluate("rankExpr")],
            fail(["<", at("lo", "before"), 0], "loop-decreases", "negative"),
            ["var", "out", call("proveBlock", body)], leave("out", "out"),
            fail(invalid, "loop-invariant", "step"),
            ["var", "next", evaluate("rankExpr")],
            fail(["!", call("compareValues", "next", "before", 1, "at", 0, 0)], "loop-decreases", "step"),
            leave(["==", "turn", 1], -1), ["set", "remaining", ["-", "remaining", 1]]]
    require(bodies["proveLoop"] == [["var", "at", at("stLine", "i")],
            fail(invalid, "loop-invariant", "entry"), ["var", "mode", at("loopKind", "i")],
            ["var", "remaining", 17], induction, ["while", "remaining", step], ["return", budget]],
            "proveLoop: incorrect loop proof or write budget")


def check_region_history(bodies):
    """Check both ends of the packed history and the source of each bound."""
    from prove_runtime import require

    def when(test, *branch):
        return ["if", test, list(branch), []]

    def bound(local, parameter, declared, side):
        value = ["?:", "src", at(local, "src"), at(parameter, at("slot", "key"))]
        actual = ["?:", ["<", "src", 0], "value", value]
        return call("writeBound", actual, at(declared, "formal"), "known", ["!=", "formal", 0], side)

    def visit(branch):
        child = at(branch, "i")
        return when(child, ["do", call("havocBlock", child, "n", "site")])

    # The first iteration covers the assignment itself. Every subsequent
    # iteration projects a declared callee write onto its caller's view.
    slot = at("varSlot", "d")
    forwarded = trace_operand("e", ["-", "p", ["*", "s", 8]])
    # Only the relative projection uses a callee parameter. The outer
    # projection is always in the caller, even when the two slots match.
    argument = ["?:", ["&&", "offset", ["==", at("op", "idx"), ["text", "id"]]], at("slot", "idx"), -1]
    formal = ["?:", [">=", "argIndex", 0], ["+", ["*", "s", 8], "argIndex"], 0]
    start = ["?:", ["==", at("op", "ref"), ["text", "id"]], 0, at("child", ["*", "ref", 8])]
    key = ["?:", "formal", trace_operand("e", "argIndex"), ["?:", "offset", "idx", start]]
    source = ["?:", ["==", at("op", "key"), ["text", "id"]], at("target", "key"), -1]
    known = ["||", ["||", [">=", "src", 0], ["!", "key"]], ["==", at("op", "key"), ["text", "num"]]]
    value = ["?:", "key", at("val", "key"), 0]
    project = call("projectRegion", bound("varLo", "low", "lower", 0), bound("varHi", "high", "upper", 1),
                   ["?:", "offset", 1, "width"], ["/", "span", 1 << 21], ["%", "span", 1 << 21], 1 << 20)
    array = [
        ["var", "offset", ["!=", "u", 0]], ["var", "span", 0],
        ["while", [">=", "offset", 0], [
            ["var", "argIndex", argument], ["var", "formal", formal],
            ["var", "key", key], ["var", "src", source], ["var", "known", known], ["var", "value", value],
            ["set", "span", project], ["set", "offset", ["-", "offset", 1]]]],
        ["do", call("maskRegion", cell("lastStore", "d"), cell("regionHistory", at("regionCount")),
                    cell("regionCount", 0), "site", "span")]]
    tag = at("havocTag", "d")
    scalar = when(["!=", tag, at("epoch")], ["set", tag, at("epoch")],
                  ["set", at("env", slot), call("interval", at("varLo", "d"), at("varHi", "d"), 1)])
    outer = ["&&", ["&&", "d", ["<", "d", STATEMENT_ROWS]], ["<", slot, "n"]]
    require(bodies["havocBlock"] == [["while", "i", [
        ["var", "e", at("rhs", "i")],
        ["var", "s", ["?:", ["==", at("op", "e"), ["text", "call"]], at("spec", at("target", "e")), 0]],
        ["var", "k", -1], ["while", ["<", "k", at("updateSize", "s")], [
            ["var", "u", ["?:", ["<", "k", 0], 0, ["+", ["*", "s", 16], "k"]]],
            ["var", "p", at("updateParam", "u")],
            ["var", "ref", ["?:", "u", forwarded, at("lhs", "i")]],
            ["var", "width", ["?:", "u", at("extent", parameter_row("p")), 1]],
            ["var", "idx", at("updateIndex", "u")],
            ["var", "d", ["?:", "ref", at("target", "ref"), 0]],
            when(outer, ["if", at("extent", "d"), array, [scalar]]), ["set", "k", ["+", "k", 1]]]],
        visit("yes"), visit("no"), ["set", "i", at("after", "i")]]], ["return", 0]],
        "havocBlock: incorrect loop range")

    def refined(row):
        return call("checked", call("refine", call("copyVal", row, 0), "at"), "at")

    # A negative head is either a region or a complete invalidation.
    # Only a proven disjoint read can pass an intervening region.
    region = ["<", "i", 0]
    snapshot = call("snapshotCell", "d", "x", "i", "at")
    require(bodies["storedCell"] == [
        ["var", "revisit", "fallback"],
        ["while", call("liveHistory", "i"), [
            *history_debit(),
            ["var", "masked", region],
            ["var", "entry", ["?:", "masked", at("regionHistory", ["/", "window", 32768]), at("stores", "i")]],
            when(["&&", "masked", "revisit"], ["set", "x", refined("x")], ["set", "revisit", 0]),
            ["var", "match", ["?:", "masked", call("maskMatch", at("lo", "x"), at("hi", "x"), "entry"),
                             call("matchCell", "x", call("historyFirst", "entry"), "at")]],
            when(["==", "match", 1], ["return", refined(call("historySecond", "entry"))]),
            when(["<", "match", 0], ["return", ["?:", "fallback", "fallback", snapshot]]),
            ["set", "i", call("historyParent", "i", "entry")]]],
        when(["&&", ["!", "i"], ["<", "d", STATEMENT_ROWS]], ["return", constant_row(0)]),
        ["return", snapshot]], "storedCell: incorrect history lookup")

    require(bodies["sameTermOperand"][:1] == [pair_scan()], "incorrect excluded pair lookup")


def pair_scan():
    # Only a successful first probe can reach the second probe of a pair.
    target = call("pairTarget", "disjointLeft", "disjointRight", "remaining")
    source = ["?:", ["%", "remaining", 2], "b", "a"]
    step = call("nextPairProbe", "remaining", call("sameTermOperand", source, target, 0))
    return ["if", ["==", "request", -2], [
        ["var", "remaining", ["*", 4, at("disjointCount")]],
        ["while", [">", "remaining", 0], [["set", "remaining", step]]],
        ["return", ["<", "remaining", 0]]], []]


def operand_choice():
    first = ["&&", "resumeAt", at("evalValue", at("child", ["*", "e", 8]))]
    def kind(token):
        return ["==", "k", ["text", token]]
    return call("nextOperand", at("count", "e"), "resumeAt", kind("?:"), first, kind("&&"), kind("||"))


def check_invocation(body):
    """Only a fresh node spends a step. Calls return to a completed node."""
    from prove_runtime import require
    value, callee = at("evalValue", "e"), at("target", "e")
    passed = at("evalValue", at("child", call("childEdge", at("returnPoint", "f"), "j")))
    dest = cell("env", call("argumentSlot", "frame", "j"))
    arguments = ["if", ["!", "e"], [
        ["var", "j", 0], ["while", ["<", "j", at("arity", "f")], [
            ["var", "p", ["+", ["*", at("spec", "f"), 8], "j"]],
            ["var", "ok", call("frameArgument", dest, "frame", ["?:", "frame", passed, 0],
                               at("extent", call("parameterRow", "p")), at("lower", "p"), at("upper", "p"))],
            ["if", ["!", "ok"], [["do", call("issue", at("fnLine", "f"),
                ["text", "argument-range"], at("parameter", "p"))]], []],
            ["set", "j", ["+", "j", 1]]]]], []]
    enter = [["set", "frame", call("pushFrame", "frame")],
             ["if", ["!", "frame"], [["do", call("error", ["text", "runtime-depth"])]], []],
             ["set", "f", call("enterCall", cell("callParent", callee), cell("returnPoint", callee),
                               "f", callee, "e")], ["set", "e", 0]]
    leave = [["if", ["!", "frame"], [["return", value]], []],
             ["var", "savedNode", at("returnPoint", "f")], ["var", "savedParent", at("callParent", "f")],
             ["set", "frame", call("leaveCall", cell("callParent", "f"), cell("returnPoint", "f"),
                                   cell("evalValue", "savedNode"), value, "frame")],
             ["set", "e", "savedNode"], ["set", "f", "savedParent"]]
    fresh = ["set", "resumeAt", 0]
    descend = [["var", "k", at("op", "e")], ["set", "resumeAt", operand_choice()],
        ["if", [">=", "resumeAt", 0], [
            ["set", "linkIndex", call("childEdge", "e", "resumeAt")],
            ["set", "e", at("child", "linkIndex")], fresh], [
            ["if", ["==", "k", ["text", "call"]], enter,
             [["set", value, call("applyValue", "e", "frame")]]]]]]
    finish = [["var", "back", at("parentEdge", "e")], ["if", "back", [
        ["set", "resumeAt", call("resumePosition", "back")],
        ["set", "e", call("resumeNode", cell("parentEdge", "e"))]], [
        arguments, ["var", "next", call("nextRoot", "f", "frame", "e")],
        ["if", "next", [["set", "e", "next"], fresh], leave]]]]
    charge = ["set", "e", call("enterNode", cell("parentEdge", "e"), "e", "linkIndex", "steps")]
    require(operations(body) == [
        ["var", "frame", 0], ["var", "e", 0], ["var", "resumeAt", -1],
        ["while", ["||", "e", "resumeAt"], [
            ["var", "linkIndex", 0], ["if", [">=", "resumeAt", 0], descend, finish],
            ["if", ["!", "resumeAt"], [charge], []]]],
        ["return", call("error", ["text", "runtime-budget"])]],
        "invoke: wrong operand, frame transition or step charge")


def check_frame_access(procedures):
    """Bind each concrete access to its frame, parameter or local declaration."""
    from prove_runtime import require

    def arg(frame, index):
        return call("argumentSlot", frame, index)

    def scalar(table, index):
        return call("frameSlot", "frame", at(table, index))

    def data(frame):
        return call("dataSlot", frame, at("arity", "f"), "f", "n", at("nodeCount", "f"))

    # Collect all reads and writes including slices. Merely checking that
    # the procedure called frameSlot somewhere would miss a swapped slot.
    def accesses(expr):
        if isinstance(expr, list):
            if expr[0] in ("at", "slice") and expr[1] in ("env", "flowMemory", "entryMemory"):
                yield expr
            for child in expr[1:]:
                yield from accesses(child)

    def blocks(body):
        yield body
        for stmt in body:
            if stmt[1] in ("if", "while"):
                for branch in stmt[3:]:
                    yield from blocks(branch)

    def env(pos):
        return at("env", pos)

    prefix = ["slice", "env", arg("frame", 0), 8]
    positions = {
        "evaluateGuard": [env(arg(64, at("slot", "e")))] * 2,
        "confirmEntry": [env(arg(64, "j")), env(arg(64, "j")), env(arg(64, "param"))],
        "runPure": [env(arg(0, "j"))] * 4,
        "applyValue": [env(scalar("slot", "e"))] * 3 + [prefix, env(arg("frame", at("slot", "e")))],
        "stepFlow": [prefix, env(arg("frame", at("slot", "l"))),
                     env(call("frameSlot", "frame", ["?:", "l", at("slot", "l"), at("varSlot", "i")]))],
        "nextRoot": [cell("env", data("frame"))],
        "invoke": [cell("env", arg("frame", "j"))],
    }
    bodies = {p["proc"]: p["body"] for p in procedures}
    require((positions.keys() | {"checkPath"}) == set(FRAME_PROCEDURES), "incomplete frame audit list")
    require(set(FRAME_PROCEDURES) <= bodies.keys(), "missing frame procedure")
    for name, expected in positions.items():
        actual = [a for stmt in graph_statements(bodies[name])
                  for field in (stmt[2:3] if stmt[1] in ("if", "while") else stmt[2:])
                  for a in accesses(field) if a[1] == "env"]
        require(actual == expected, f"{name}: incorrect frame or slot")
    check_invocation(bodies["invoke"])
    assignment = ["set", env(data(0)), call("symbolic", at("nodeExpr", "n"), 0, 0)]
    require(assignment in [s[1:] for s in graph_statements(bodies["checkPath"])], "wrong proof slot")

    # A valid numeric index can still select the wrong owner. Check both
    # sides of the local/borrowed choice and each change of active frame.
    def values(name, variable):
        return [s[3] for s in graph_statements(bodies[name]) if s[1] in ("var", "set") and s[2] == variable]

    def width(owner):
        return call("logicalWidth", prefix, at("lengthSlot", owner),
                    ["!=", at("lengthName", owner), 0], at("extent", owner))

    require(values("runPure", "base") == [1048576, call("entryEnd", "base", "width"), env(arg(0, "j"))],
            "incorrect entry cursor")
    def base(node):
        return ["?:", ["<", "owner", STATEMENT_ROWS], at("memOffset", "owner"), env(arg("frame", at("slot", node)))]

    require(values("applyValue", "owner") == [at("target", "e")]
            and values("applyValue", "base") == [base("e")]
            and values("applyValue", "available") == [width("owner")], "applyValue: wrong array owner or length")

    # Reject unguarded aliases anywhere in the project, including slices.
    # check_argument_layout separately checks both runPure cursor loops.
    def entry(address):
        return at("entryMemory", call("entrySlot", address))

    local, external = at("flowMemory", "address"), entry("address")
    seen = {}
    for name, body in bodies.items():
        for stmt in graph_statements(body):
            for field in (stmt[2:3] if stmt[1] in ("if", "while") else stmt[2:]):
                for a in accesses(field):
                    if a[1] != "env":
                        seen.setdefault(name, []).append(a)
    require(seen == {"runPure": [external, entry("current")], "applyValue": [local, external],
                     "stepFlow": [local, external]}, "unexpected memory access")

    # The nonnegative test must dominate the split. A borrowed view can
    # point to a caller's local frame, so ownership alone cannot select it.
    def checked(name, address, use):
        expected = [["var", "address", address],
                    ["if", ["<", "address", 0], [["do", call("error", ["text", "index-range"])]], []], use]
        return sum(block[i:i + 3] == expected for block in map(operations, blocks(bodies[name]))
                   for i in range(len(block))) == 1

    element = call("elementAt", "owner", "frame", "base", "available", "idx")
    test = ["<", "address", 1048576]
    read = ["?:", ["==", "k", ["text", "at"]], ["?:", test, local, external], "address"]
    require(checked("applyValue", element, ["return", read]), "unchecked or misdirected array read")
    # A declaration has no lhs. It clears exactly the active prefix, while
    # an assignment writes one evaluated index through the same guard.
    index = ["?:", "l", at("evalValue", at("child", ["*", "l", 8])), "remaining"]
    update = [["var", "width", width("owner")], ["var", "base", base("l")],
              ["var", "remaining", ["?:", "l", 1, "width"]], ["while", "remaining", [
                  ["set", "remaining", ["-", "remaining", 1]],
                  ["var", "address", call("elementAt", "owner", "frame", "base", "width", index)],
                  ["if", ["<", "address", 0], [["do", call("error", ["text", "index-range"])]], []],
                  ["if", test, [["set", local, ["?:", "l", "x", 0]]], [["set", external, "x"]]]]]]
    store = ["||", ["==", "k", ["text", "var"]], ["==", "k", ["text", "set"]]]
    require(operations(bodies["stepFlow"])[5:6] == [["if", store, [
        ["var", "owner", ["?:", "l", at("target", "l"), "i"]],
        ["if", at("extent", "owner"), update, [["set", positions["stepFlow"][-1], "x"]]]], []]],
        "stepFlow: incorrect initialization or assignment")


def choice_record(position, first, last, kind):
    return ["do", call("recordChoice", "facts", ["slice", "choiceInfo", ["*", position, 3], 3],
                       cell("choiceKind", position), cell("direction", position),
                       call("choiceSite", at("activeCall"), "e"), first, last, kind)]


def check_identity(bodies):
    """Only identical ordered trees on the same inputs can discharge a direct postcondition."""
    from prove_runtime import require

    def operand(node, pos=None):
        base = ["*", node, 8]
        return at("child", base if pos is None else ["+", base, pos])

    def leaf(node, kind):
        return ["==", at("op", node), ["text", kind]]

    def mentions(node):
        return call("mentions", at("height", node))

    def stop(test):
        return ["if", test, [["return", 0]], []]

    fields = [at(t, n) for t in ("op", "val", "target") for n in ("a", "b")]
    same = call("sameNode", *fields, ["==", at("val", "a"), ["text", "each"]])
    shape = [at(t, n) for t in ("count", "slot") for n in ("a", "b")]
    span = call("extendMatch", "a", "b", *shape, ["slice", "child", ["*", "a", 8], 3],
                ["slice", "child", ["*", "b", 8], 3])
    match = call("matchOperands", "a", "b", "remaining", same, span)
    # At both roots one row is available. The checked result is strictly
    # smaller than both current row numbers. A positive result therefore
    # keeps both decremented cursors valid. Only zero closes the scan.
    require(operations(bodies["identical"]) == [
        ["var", "remaining", 1], ["while", [">", "remaining", 0], [
            ["set", "remaining", match], ["set", "a", ["-", "a", 1]], ["set", "b", ["-", "b", 1]]]],
        ["return", ["==", "remaining", 0]]], "identical: incorrect structural comparison")
    count = at("nodeCount", "f")
    last = at("nodeExpr", ["-", ["+", ["*", "f", 32], count], 1])
    direct = call("directPost", "a", "b", at("op", "a"), at("op", "b"), at("slot", "a"), at("slot", "b"),
                  call("retSlot", at("arity", "f"), count), "eq")
    action = ["==", at("action", "head"), ["text", "return"]]
    returned = call("returnExpression", "head", action, at("after", "head"), at("rhs", "head"), last,
                    at("writeCount", at("spec", "f")), at("op", "e"), "eq")
    require(operations(bodies["checkBox"])[:6] == [
        ["var", "byDefinition", 0], ["var", "eq", at("solution", "f")],
        ["var", "e", at("post", at("spec", "f"))],
        ["var", "head", at("body", "f")], ["var", "returned", returned],
        ["if", "returned", [
            ["var", "a", operand("e")], ["var", "b", operand("e", 1)],
            ["set", "byDefinition", ["&&", direct, call("identical", "eq", "returned")]]], []]],
        "checkBox: incorrect definition shortcut")
    # A direct result still passes through the original expression,
    # write contract and range checks. Only the repeated proof is omitted.
    check_proof_block(operations(bodies["proveBlock"]))
    path = operations(bodies["checkPath"])
    body, arity = at("body", "f"), at("arity", "f")
    def problem(code):
        return ["do", call("issue", at("fnLine", "f"), ["text", code], at("fnName", "f"))]

    gate = ["&&", ["!", at("exempt", "f")], ["!", "byDefinition"]]
    postcheck = ["!", at("lo", call("symbolic", at("post", "s"), 0, 0))]
    require(path[-10:-4] == [
        ["if", body, [["var", "flowOut", call("proveBlock", body)], stop(["<", "flowOut", 0]),
                      ["if", ["!", "flowOut"], [problem("missing-return")], []],
                      ["set", at("env", arity), "flowOut"]], []],
        ["set", "j", ["?:", body, count, 0]], ["while", ["<", "j", count], [
            ["var", "n", at("order", ["+", ["*", "f", 32], "j"])],
            ["set", at("env", call("dataSlot", 0, arity, "f", "n", count)), call("symbolic", at("nodeExpr", "n"), 0, 0)],
            ["set", "j", ["+", "j", 1]]]],
        ["do", call("proveUpdate", "s")], ["var", "out", at("env", call("retSlot", arity, count))],
        ["if", ["!", call("inRange", "out", at("outLo", "s"), at("outHi", "s"))], [problem("output-range")], []]]
        and path[-4] == ["var", "needsProof", gate] and path[-3][:2] == ["if", ["&&", "needsProof", postcheck]]
        and path[-3][2][-1] == ["do", call("issue", at("loc", at("post", "s")),
                  ["?:", at("corner"), ["text", "postcondition"], ["text", "proof-required"]], at("intentName", "s"))]
        and path[-2:] == [["if", "needsProof", [["do", call("proveUnique", "f", "s", "out")]], []], ["return", 0]]
        and all(s[1] != "set" or s[2] not in ("byDefinition", "needsProof") for s in graph_statements(bodies["checkPath"])),
        "checkPath: missing result safety check")
    require(operations(bodies["reducedFormula"])[3:] == [
        ["var", "l", mentions("a")],
        ["if", mentions("b"), [["return", ["?:", "l", 0, call("isolate", "b", "a", "s", "r")]]], []],
        ["return", ["?:", "l", call("isolate", "a", "b", "s", "r"), 0]]],
        "reducedFormula: wrong result operand")
    isolate = operations(bodies["isolate"])
    require(isolate[3] == stop(["&&", ["==", "k", ["text", "+"]], ["==", at("slot", "a"), 3]]) and
            isolate[5:8] == [["var", "j", ["!", mentions(operand("a"))]],
        ["var", "next", operand("a", "j")],
        ["var", "common", at("child", ["-", ["+", ["*", "a", 8], 1], "j"])]] and
        isolate[10][:2] == ["if", mentions("common")] and
        isolate[10][2][0] == stop(["!", call("identical", "next", "common")]),
        "isolate: wrong result subtree")
    # Only the result itself may borrow the declared result bounds.
    # A nonzero literal on the right is not its own square root.
    plain = ["&&", ["&&", ["==", "k", ["text", "*"]], leaf("next", "id")], ["==", at("slot", "next"), "r"]]
    zero = ["&&", ["&&", "b", leaf("b", "num")], ["!", at("val", "b")]]
    square = ["&&", ["&&", "b", leaf("b", "*")], call("identical", operand("b"), operand("b", 1))]
    side = call("squareSide", at("outLo", "s"), at("outHi", "s"),
                ["?:", "term", at("op", "term"), ["text", ""]], at("val", "term"), at("slot", "term"),
                at("inputs", "s"), ["slice", "lower", ["*", "s", 8], 8], ["slice", "upper", ["*", "s", 8], 8])
    require(isolate[10][2][1] == ["if", plain, [
        ["set", "term", ["?:", zero, "b", ["?:", square, operand("b"), 0]]],
        ["var", "side", side], ["return", ["?:", ["==", "side", 1], "term", "side"]]], []],
        "isolate: incorrect square root evidence")
    post = at("post", "s")
    pre = at("pre", "s")
    require(["if", ["&&", pre, ["!", call("bindName", pre, "f", 0, 0)]],
             [["do", call("issue", at("intentLine", "s"), ["text", "type"], ["text", "requires"])]], []]
            in operations(bodies["resolve"])[4][2], "resolve: incorrect precondition scope")
    require(["if", ["||", ["!", call("bindName", post, "f", -1, 0)], ["!", mentions(post)]],
             [["do", call("issue", at("intentLine", "s"), ["text", "contract"], ["text", "ensures"])]], []]
            in operations(bodies["resolve"])[4][2], "resolve: missing result check")
    index, value = at("updateIndex", "u"), at("updateValue", "u")
    test = ["||", call("bindName", index, "f", -1, 0), call("bindName", value, "f", -1, 0)]
    require(operations(bodies["bindUpdate"])[2][2][3] == [
        "if", ["||", test, call("mentionsResult", at("height", index), at("height", value))],
        [["do", call("issue", "at", ["text", "contract"], ["text", "updates requires input expressions"])]], []],
        "bindUpdate: result-dependent write")


FACTOR_FUNCTIONS = ("demandLeft", "demandEnd", "containsRow", "opposingBound", "commonExtreme",
                    "guardKind", "guardChild", "guardBranch", "guardInput", "traceOperand",
                    "guardTruth", "zeroPredicate", "guardExcludesZero", "excludesZero",
                    "comparisonCode", "relation", "orderSign", "decideRelation", "orderAnswer",
                    "cancellation", "exchangeable", "squareSide")


def check_factor_rules(functions):
    """The three signs denote {false}, {false,true} and {true} at zero."""
    from functools import reduce
    from prove_runtime import MIN, MAX
    rule = contract_rule(functions, FACTOR_FUNCTIONS, "factor")
    truth, bit, full = [-1, 1], [0, 1], [str(MIN), str(MAX)]
    byte, code = [0, 255], [1, 6, "Predicate"]
    pred = ["predicate", code]

    def either(*terms):
        return reduce(lambda a, b: ["||", a, b], terms)

    def choose(condition, yes=1, no=0):
        return ["?:", condition, yes, no]

    def is_code(n):
        return ["==", "predicate", n]

    def head(c):
        return ["==", "head", ord(c)]

    # A guard must be a complete Boolean operator of the expected arity.
    def both(*terms):
        return reduce(lambda a, b: ["&&", a, b], terms)

    def kind(n):
        return ["==", "kind", n]

    bare, suffix = ["==", "tail", 0], ["==", "tail", ord("=")]
    compare = either(both(either(head("<"), head(">")), either(bare, suffix)),
                     both(either(head("!"), head("=")), suffix))

    def pair(symbol):
        return both(head(symbol[0]), ["==", "tail", ord(symbol[1]) if len(symbol) > 1 else 0])

    binary = choose(pair("&&"), 2, choose(pair("||"), 3, choose(compare, 5)))
    dispatch = choose(["==", "width", 1], choose(pair("!"), 1),
                      choose(["==", "width", 3], choose(pair("?:"), 4), choose(["!=", "width", 2], 0, binary)))
    rule("guardKind", [["head", byte], ["tail", byte], ["width", [0, 8]]], [0, 5], dispatch)

    # Four factors fit in signed i64: the magnitude of each is below
    # 2^15. The first two rows are live, and the upper block starts at 5.
    def hits(start):
        def factor(i):
            gap = ["-", at("rows", i), "rowId"]
            return gap if i < 2 or i == start else choose([">=", "amount", i + 1], gap, 1)

        product = reduce(lambda x, y: ["*", x, y], map(factor, range(start, start + 4)))
        hit = ["==", product, 0]
        return both([">=", "amount", 5], hit) if start else hit

    rule("containsRow", [["rows", [0, 32767], [8]], ["amount", [2, 8]], ["rowId", [33, 32767]]],
         bit, choose(either(hits(0), hits(4))), width="i64")
    opposite = both(["!=", "prior", 3], ["!=", "against", 3], ["<", ["*", "prior", "against"], 0])
    rule("opposingBound", [["prior", [-2, 3]], ["against", [-2, 3]]],
         bit, choose(either(["==", "against", 0], opposite)))

    # Seven squares in 0..4 cannot cancel. Zero is not a valid reference side.
    def square(i):
        delta = ["-", at("sides", i), at("sides")]
        return ["*", delta, delta]

    score = square(1)
    for i in range(2, 8):
        score = ["+", score, choose([">=", "amount", i + 1], square(i))]
    rule("commonExtreme", [["sides", [0, 2], [8]], ["amount", [2, 8]]], [-1, 0],
         choose(both(["!=", at("sides"), 0], ["==", score, 0]), -1))

    rule("demandLeft", [["kind", [0, 5]], ["demand", truth]], truth,
         choose(kind(1), ["-", "demand"], choose(both(kind(2), ["==", "demand", 1]), 1,
                choose(both(kind(3), ["==", "demand", -1]), -1))))
    inner = either(*(both(["==", "nearSign", d], ["==", "other", -d]) for d in (-1, 1)))
    rule("demandEnd", [["nearSign", truth], ["other", truth],
                       *[[n, bit] for n in ("truth", "atEdge", "atZero", "atOther")]], truth,
         choose(["==", "atEdge", "truth"], "nearSign", choose(both(["==", "atZero", "truth"], inner), 0,
                choose(["==", "atOther", "truth"], "other", "nearSign"))))
    # The first child is required. Only a decisive truth can drop a live edge.
    pos = [["==", "position", i] for i in range(3)]
    edge = at("operands", "position")
    present = either([">", edge, 0], both(pos[1], kind(1)), both(pos[2], ["!=", "kind", 4]))
    second = either(kind(5), both(either(kind(2), kind(4)), ["!=", "test", -1]),
                    both(kind(3), ["!=", "test", 1]))
    third = both(pos[2], kind(4), ["!=", "test", 1])
    selected = choose(pos[0], at("operands", 0), choose(both(pos[1], second), at("operands", 1),
                                                       choose(third, at("operands", 2))))
    earlier = ["<", "result", "parentId"]
    rule("guardChild", [["operands", [0, 262143], [3]], ["parentId", [1, 262143]],
                        ["kind", [1, 5]], ["position", [0, 2]], ["test", truth]], [0, 262142],
         both(earlier, ["==", "result", selected]), both(["<", edge, "parentId"], present), full_post=True)
    rule("traceOperand", [["operands", [0, 262143], [8]], ["parentId", [1, 262143]],
                          ["position", [0, 7]], ["total", [1, 8]]], [1, 262142],
         both(["==", "result", edge], earlier),
         both(["<", "position", "total"], [">", edge, 0], ["<", edge, "parentId"]), full_post=True)
    conditional = choose(["==", "test", 1], "second", choose(["==", "test", -1], "third",
                         choose(["==", "second", "third"], "second")))
    rule("guardBranch", [["kind", [1, 4]], ["test", truth], ["second", truth], ["third", truth]], truth,
         choose(kind(1), ["-", "test"], choose(kind(2), choose(["<", "test", "second"], "test", "second"),
                choose(kind(3), choose([">", "test", "second"], "test", "second"), conditional))),
         uses=["GuardTruth"])
    rule("guardInput", [["direct", bit], ["position", [0, 63]], ["total", [0, 8]],
                        ["lowInput", full, [8]], ["highInput", full, [8]]], bit,
         choose(both(["==", "direct", 1], ["<", "position", "total"],
                     either([">", at("lowInput", "position"), 0], ["<", at("highInput", "position"), 0]))),
         uses=["ExcludesZero"], width="i64")

    # Same-sign values with equal squares are equal. The two closed
    # half-axes intersect at zero, whose square has no second root.
    def aligned(low, high):
        return either(both([">=", "loR", 0], [">=", low, 0]), both(["<=", "hiR", 0], ["<=", high, 0]))

    literal = ["==", "kind", ["text", "num"]]
    direct = either(["==", "kind", ["text", "id"]], ["==", "kind", ["text", "at"]])
    match = both(direct, ["<", "position", "total"], aligned(at("lowInput", "position"), at("highInput", "position")))
    rule("squareSide", [["loR", full], ["hiR", full], ["kind", ["string"]], ["value", full],
                        ["position", [0, 63]], ["total", [0, 8]], ["lowInput", full, [8]], ["highInput", full, [8]]],
         truth, choose(both(literal, ["==", "value", 0]), 1,
                       choose(both(["<", "loR", 0], [">", "hiR", 0]), 0,
                              choose(literal, choose(aligned("value", "value"), 1, -1), choose(match, 1, -1)))),
         width="i64")

    # Comparison codes are bit masks, in order <, =, >. A zero
    # difference satisfies exactly the predicates with bit 1 set.
    equal = either(*(is_code(n) for n in range(1, 7) if n & 2))
    rule("guardTruth", [[n, truth] for n in ("test", "positive", "negative")], truth,
         choose(["==", "test", 1], "positive", choose(["==", "test", -1], "negative",
                choose(["==", "positive", "negative"], "positive"))))
    rule("zeroPredicate", [pred, ["paired", bit], ["matched", bit], ["rulesOut", bit]], truth,
         choose(["==", "paired", 1], choose(equal, 1, -1),
                choose(["==", "matched", 0], 0, choose(["==", "rulesOut", 1], -1, 1))), uses=["Relation"])
    ops = ("<", "==", "<=", ">", "!=", ">=")

    def relation(side):
        result = choose([ops[-1], side, 0])
        for i in range(5, 0, -1):
            result = choose(is_code(i), choose([ops[i-1], side, 0]), result)
        return result

    rule("relation", [pred, ["cmp", truth]], bit, relation("cmp"))
    # Only <= and > are constant over {-1, 0}, and only >= and <
    # over {0, 1}. Code 2 means that both outcomes remain possible.
    nonpositive = choose(is_code(3), 1, choose(is_code(4), 0, 2))
    nonnegative = choose(is_code(6), 1, choose(is_code(1), 0, 2))
    rule("decideRelation", [pred, ["first", truth], ["last", truth]], [0, 2],
         choose(["==", "first", "last"], relation("first"), choose(["==", "first", 0], nonnegative,
                choose(["==", "last", 0], nonpositive, 2))), ["<=", "first", "last"], uses=["Relation"])
    negative = either(*(is_code(n) for n in range(1, 7) if n & 1))
    strict = choose(["<", "known", 0], choose(negative), choose([">=", "predicate", 4]))
    rule("orderAnswer", [pred, ["known", [-2, 3]]], [0, 2],
         choose(["==", "known", 3], 2, choose(["==", "known", -2], nonpositive,
                choose(["==", "known", 2], nonnegative, choose(["==", "known", 0], choose(equal), strict)))),
         uses=["Relation", "DecideRelation"])
    bare, suffix = ["==", "tail", 0], ["==", "tail", ord("=")]
    rule("comparisonCode", [["head", byte], ["tail", byte]], code,
         choose(head("<"), choose(bare, 1, 3), choose(head(">"), choose(bare, 4, 6), choose(head("="), 2, 5))),
         either(["&&", either(head("<"), head(">")), either(bare, suffix)],
                ["&&", either(head("="), head("!")), suffix]))
    rule("orderSign", [["a", full], ["b", full]], truth,
         choose(["<", "a", "b"], -1, choose(["==", "a", "b"], 0, 1)), width="i64")
    rule("excludesZero", [["left", full], ["right", full]], bit,
         choose(["&&", ["<=", "left", 0], [">=", "right", 0]], 0, 1), width="i64")

    def impossible(tests):
        return choose(either(*(["&&", is_code(n), [op, "threshold", 0]]
                               for n, op in zip((1, 3, 4, 6), tests))))

    rule("guardExcludesZero", [pred, ["literalFirst", bit], ["threshold", full]], bit,
         choose(is_code(2), choose(["!=", "threshold", 0]),
                choose(is_code(5), choose(["==", "threshold", 0]),
                       choose(["==", "literalFirst", 1], impossible((">=", ">", "<=", "<")),
                              impossible(("<=", "<", ">=", ">"))))),
         uses=["CompareEndpoints", "Relation"], width="i64")
    rule("exchangeable", [["head", byte]], bit, choose(either(head("+"), head("*"))))
    rule("cancellation", [["head", byte], ["nonzero", bit]], [0, 2],
         choose(head("-"), 1, choose(either(head("+"), ["&&", head("*"), ["==", "nonzero", 1]]), 2)),
         uses=["Exchangeable"])


def check_exclusion_contracts(functions):
    """Derive the eligible predicates from their three truth bits."""
    check_factor_rules(functions)
    from prove_runtime import MIN, MAX, require
    specs = {f["fn"]: f for f in functions}
    bit, row, full = [0, 1], [33, 32767], [str(MIN), str(MAX)]

    def check(name, inputs, answer, pre=None, updates=None, output=bit):
        f = specs.get(name)
        require(f and f.get("unverified") is False and f["inputs"] == inputs and f["output"] == output
                and f.get("requires") == pre and f.get("updates") == updates
                and f.get("ensures") == ["==", "result", answer], name + ": incorrect exclusion contract")

    # Negative, zero and positive outcomes use bits 0, 1 and 2.
    a, b = [p for p in range(1, 7) if (p & 1) == (p >> 2)]
    tests = [["==", "ordered", 0], ["==", "entry", 0], ["==", "first", -1], ["==", "last", 1],
             ["==", "varying", 1], ["<", "used", 32], ["||", ["==", "predicate", a], ["==", "predicate", b]]]
    rule = tests[0]
    for test in tests[1:]:
        rule = ["&&", rule, test]
    check("mergeSigns", [["predicate", [1, 6, "Predicate"]], ["ordered", bit], ["entry", bit],
                         ["first", [-1, 1]], ["last", [-1, 1]], ["varying", bit], ["used", [0, 32]]],
          ["?:", rule, 1, 0])
    pos = at("used")
    end = ["+", pos, 1]
    check("recordDistinct", [["used", [0, 32], [1]], ["leftRows", [0, 32767], [32]],
                             ["rightRows", [0, 32767], [32]], ["a", row], ["b", row]],
          end, ["<", pos, 32], [["leftRows", pos, "a"], ["rightRows", pos, "b"], ["used", 0, end]], [1, 32])
    direct, reverse = [["&&", ["==", "a", x], ["==", "b", y]] for x, y in ("xy", "yx")]
    check("samePair", [[n, row] for n in "abxy"], ["?:", ["||", direct, reverse], 1, 0])
    probe = contract_rule(functions, ("pairTarget", "nextPairProbe"), "exclusion probe")
    remaining = ["remaining", [1, 128]]
    prior = ["-", "remaining", 1]
    slot = ["/", prior, 4]
    x, y = at("leftRows", slot), at("rightRows", slot)
    live = ["&&", ["&&", ["&&", ["<=", 33, x], ["<=", x, 32767]], ["<=", 33, y]], ["<=", y, 32767]]
    phase = ["%", "remaining", 4]
    probe("pairTarget", [["leftRows", full, [32]], ["rightRows", full, [32]], remaining], row,
          ["?:", ["||", ["==", phase, 0], ["==", phase, 1]], x, y], live, width="i64")
    hit = ["==", "matched", 1]
    step = ["?:", ["==", ["%", "remaining", 2], 0],
            ["?:", hit, prior, ["-", "remaining", 2]], ["?:", hit, -1, prior]]
    probe("nextPairProbe", [remaining, ["matched", bit]], [-1, 127],
          ["&&", ["==", "result", step], ["<", "result", "remaining"]], full_post=True)
    lo, hi = at("bottom"), at("ceiling")
    lower, upper = ["==", "point", lo], ["==", "point", hi]
    check("excludePoint", [["bottom", full, [1]], ["ceiling", full, [1]], ["point", full]],
          ["?:", ["||", lower, upper], 1, 0], ["<", lo, hi],
          [["bottom", 0, ["?:", lower, ["+", lo, 1], lo]], ["ceiling", 0, ["?:", upper, ["-", hi, 1], hi]]])


def begin_expression():
    return ["set", "form", call("beginExpression", "k", "name", at("wide", at("spec", "f")),
                                cell("orderedUse", "f"), cell("strings"), cell("strings", 1))]


def check_refinement(bodies):
    """Verify live order endpoints and the guard for recovering coefficients."""
    from prove_runtime import require

    def conjunction(first, *rest):
        for term in rest:
            first = ["&&", first, term]
        return first

    def guard(test, *items):
        return ["if", test, list(items), []]

    def root(row):
        return at("identity", row)

    count = at("disjointCount")
    # A singleton is usable only on an equality edge. Match the *other*
    # endpoint with the excluded peer, in either orientation, on live rows.
    peer = ["?:", ["==", "fixed", "x"], "y", "x"]
    value = at("lo", "fixed")
    low, high = at("lo", "v"), at("hi", "v")
    match = call("samePair", root("v"), root(peer), root(at("disjointLeft", "pos")),
                 root(at("disjointRight", "pos")))
    narrow = ["do", call("excludePoint", cell("lo", "v"), cell("hi", "v"), value)]
    scan = ["while", "pos", [["set", "pos", ["-", "pos", 1]], guard(match, narrow, ["set", "pos", 0])]]
    fixed = call("fixedEnd", "x", "y", at("lo", "x"), at("hi", "x"), at("lo", "y"), at("hi", "y"), low, high)
    pin = ["var", "fixed", ["?:", conjunction(["!", "side"], count), fixed, 0]]
    route = call("orderRoute", root("v"), root("x"), root("y"))
    other = at("orderRight", "j")
    def position(row):
        return ["==", at("formKind", at("formRow", row)), ["text", "lex"]]

    def subject(row):
        return root(at("formA", at("formRow", row)))

    source = at("formRow", "v")
    from_length = ["?:", ["==", at("formKind", source), ["text", "#"]], at("formA", source), "v"]
    presence = call("applyPresence", cell("lo", "v"), cell("hi", "v"),
                    ["?:", "textRoute", ["*", "textRoute", "side"], 3],
                    at("lo", "opposite"), at("hi", "opposite"))
    project = guard(conjunction(position("x"), position("y")),
        ["var", "subject", root(from_length)],
        ["var", "textRoute", call("orderRoute", "subject", subject("x"), subject("y"))],
        ["var", "opposite", ["?:", ["<", "textRoute", 0], "x", "y"]], ["do", presence])
    correlated = conjunction(["<", "request", 0], at("formKind", at("formRow", "other")),
                             ["!=", at("lo", "other"), at("hi", "other")])
    live = guard("x", ["var", "y", other], ["var", "side", at("orderDir", "j")],
        ["var", "route", route],
        guard("route", ["var", "other", ["?:", ["<", "route", 0], "x", "y"]],
              guard(correlated, ["return", 0]),
              ["do", call("applyOrder", cell("lo", "v"), cell("hi", "v"),
                          at("lo", "other"), at("hi", "other"), ["*", "route", "side"])]),
        project, pin, guard("fixed", ["var", "pos", count], *debit("pos"), scan))
    require(operations(bodies["refineOrder"]) == [
        ["var", "v", call("abs", "request")], ["var", "j", 1],
        ["while", ["<=", "j", at("orderCount")], [
            ["var", "x", at("orderLeft", "j")], live, ["set", "j", ["+", "j", 1]]]], ["return", "v"]],
        "refineOrder: invalid endpoint exclusion")


def check_exclusions(bodies):
    """Check the lifetime and orientation of exclusions used in equality proofs."""
    from prove_runtime import require

    def conjunction(first, *rest):
        for term in rest:
            first = ["&&", first, term]
        return first

    def guard(test, *items):
        return ["if", test, list(items), []]

    def root(row):
        return at("identity", row)

    mark = ["set", at("orderedUse", "f"), 1]
    kind = lambda k: ["==", "k", ["text", k]]
    subscript = at("op", at("child", ["*", "e", 8]))
    binder = operations(bodies["bindName"])
    require(binder[4][3] == [begin_expression()] and binder[9][2][2][3][-1] == guard(
                conjunction(kind("at"), ["||", ["!=", subscript, ["text", "num"]], at("lengthName", "d")]), mark)
            and flow_body({"bindFlow": operations(bodies["bindFlow"])})[5] == begin_binding(),
            "incorrect sign eligibility")

    pairs = ["disjointCount", "disjointLeft", "disjointRight"]
    count = at("disjointCount")
    left, right = at("readIndex", "x"), at("readIndex", "y")
    eq = ["||", kind("=="), kind("!=")]
    pair = call("readPair", at("readCount"), root("a"), root("b"),
                at("formA", root("a")), at("formA", root("b")))
    shared = call("sameSnapshot", at("readOwner", "x"), at("readHead", "x"),
                  at("readOwner", "y"), at("readHead", "y"))
    equal = call("relation", "predicate", 0)
    reads = operations(bodies["compareReads"])
    require(reads[:3] == [
        ["set", "a", call("resolveRead", "a", "at", 0)], ["set", "b", call("resolveRead", "b", "at", 0)],
        guard(conjunction(eq, call("sameTermOperand", "a", "b", -2)), ["return", kind("!=")])]
        and reads[4:9] == [
        ["var", "pair", ["?:", ["<", at("readCount"), 2], -1, pair]],
        ["var", "x", ["/", "pair", 1024]], ["var", "y", ["%", "pair", 1024]],
        ["var", "alignment", ["?:", conjunction([">=", "pair", 0], shared),
                              call("matchCell", left, right, "at"), 0]],
        guard(["==", "alignment", 1], ["return", equal])]
        and reads[11:] == [
        guard(call("readExclusion", "alignment", count, "predicate", "answer"),
              ["do", call("recordDistinct", *pairs, left, right)]),
        ["return", "answer"]], "compareReads: invalid exclusion evidence")

    check_refinement(bodies)
    for name, body in bodies.items():
        writes = [s[2] for s in graph_statements(body) if s[1] == "set" and isinstance(s[2], list)
                  and s[2][1] in (*pairs, "orderedUse")]
        require(writes == ([mark[1]] if name == "bindName" else []) and
                sum("beginExpression" in s[0] for s in graph_statements(body)) == int(name == "bindName"),
                name + ": unexpected exclusion write")
        calls = [s for s in graph_statements(body) if "recordDistinct" in s[0]]
        require(len(calls) == int(name in ("compareValues", "compareReads")),
                name + ": unexpected exclusion registration")


def symbolic_left():
    family = call("guardKind", call("byte", "k", 0), call("byte", "k", 1), at("count", "e"))
    target = ["?:", ["&&", "demand", ["!", "probe"]], call("demandLeft", family, "demand"), 0]
    return call("symbolic", at("child", ["*", "e", 8]), "frame", target)


# Each value is the number of ordinary (unrestricted) evaluations.
# A new caller needs review before it can assume any comparison result.
DEMAND_CALLERS = {"importBounds": 2, "symbolicCall": 3, "symbolic": 3, "proveUnique": 1, "checkPath": 2,
                  "proveLoop": 7, "proveBlock": 1, "proveWindow": 2, "readCell": 3, "compareReads": 0,
                  "proveLoans": 3, "applyUpdate": 2, "proveUpdate": 3}


def check_demands(procedures):
    """Only the entry precondition can discard terminal rejections."""
    from prove_runtime import require
    base = ["*", "e", 8]
    right = call("symbolic", at("child", ["+", base, 1]), "frame", "demand")
    branch = call("symbolic", at("child", ["+", base, ["?:", at("lo", "x"), 1, 2]]), "frame", "demand")
    permitted = {
        "checkPath": [call("symbolic", at("pre", "s"), 0, 1)],
        "proveLoop": [call("symbolic", at("rhs", "i"), 0, 2)],
        "symbolic": [symbolic_left(), branch, right, *([call("compareReads", "x", "y", "k", "at", "e", "demand")] * 2)],
        "compareReads": [call("compareValues", "a", "b", "predicate", "at", "e", "demand")],
    }
    params = {"symbolic": "e frame demand", "compareValues": "a b k at e demand",
              "compareReads": "a b k at e demand"}

    def visits(node):
        if not isinstance(node, list):
            return
        if node[:1] == ["call"] and node[1] in params:
            yield node
        for item in node:
            yield from visits(item)

    pending = set(DEMAND_CALLERS)
    for p in procedures:
        name = p["proc"]
        if name in params:
            require(p["args"] == params[name].split() and
                    all(s[1:3] != ["set", "demand"] for s in graph_statements(p["body"])),
                    name + ": changed guard demand")
        if name in pending or set(p["uses"]).intersection(params):
            actual = list(visits(p["body"]))
            restricted = [v for v in actual if v[-1] != 0]
            require(name in pending and restricted == permitted.get(name, [])
                    and len(actual) - len(restricted) == DEMAND_CALLERS[name],
                    name + ": incorrect guard demand")
            pending.remove(name)
    require(not pending, "missing guard demand caller")
    ops = operations(next(p["body"] for p in procedures if p["proc"] == "symbolic"))
    tag = lambda op: ["==", "k", ["text", op]]
    require(ops[0] == ["var", "k", at("op", "e")] and ops[10:14] == [
        ["var", "x", symbolic_left()],
        ["if", tag("?:"), [["return", branch]], []],
        ["if", ["||", tag("&&"), tag("||")], [
            ["if", ["!=", tag("&&"), at("lo", "x")], [["return", "x"]], []], ["return", right]], []],
        ["if", tag("!"), [["return", constant_row(["!", at("lo", "x")])]], []]],
        "symbolic: incorrect short-circuit demand")


def check_replay(bodies):
    """Only a completed path can select a new prefix, including early returns."""
    from prove_runtime import require
    path = operations(bodies["checkPath"])
    require(path[:5] == [
        ["var", "pathId", call("storeRow", cell("paths", "f"), 1024)],
        ["if", ["!", "pathId"], [["do", call("issue", at("fnLine", "f"),
            ["text", "budget"], ["text", "paths"])]], []],
        ["do", call("resetPath", "top", "termCount", "orderCount", "choiceGroups",
                    "readCount", "regionCount", "disjointCount", "axes")],
        ["set", at("nextFrame"), 64], ["set", at("corner"), 1]], "checkPath: stale proof path state")
    box = operations(bodies["checkBox"])
    require(len(box) == 9 and box[6:] == [
        ["var", "more", 1], ["while", "more", [
            ["do", call("checkPath", "f", at("spec", "f"), "byDefinition")],
            ["var", "pivot", at("facts", 2)],
            ["set", "more", call("advance", "facts", cell("direction", "pivot"),
                                  ["slice", "choiceInfo", ["*", "pivot", 3], 3], at("choiceKind", "pivot"))],
            ["if", ["<", "more", 0], [
                ["do", call("issue", at("fnLine", "f"), ["text", "proof-required"],
                            ["text", "incomplete proof replay"])]], []]]],
        ["return", 0]], "checkBox: incorrect replay prefix")
    signed = operations(bodies["compareValues"])
    reduced = ["||", ["!=", "a", "originalLeft"], ["!=", "b", "originalRight"]]
    equality = ["||", ["==", "k", 2], ["==", "k", 5]]
    def less(a, b):
        both = ["&&", ["!", at("opaque", a)], ["!", at("opaque", b)]]
        difference = at("hi", call("add", a, b, -1, "at"))
        return ["||", ["&&", both, ["<", difference, 0]], ["==", call("knownOrder", a, b, 0), -1]]

    # A zero expression is a strict-order query only. Disequality after
    # cancellation can decide == or !=, but cannot decide an ordering.
    require(signed[:2] == [["var", "originalLeft", "a"], ["var", "originalRight", "b"]]
            and signed[4:6] == [
        ["if", ["!", "e"], [
            ["if", less("a", "b"), [["return", 1]], []],
            ["return", ["&&", reduced, less("originalLeft", "originalRight")]]], []],
        ["if", ["&&", ["&&", equality, reduced], call("sameTermOperand", "a", "b", -2)],
         [["return", ["==", "k", 5]]], []]], "compareValues: wrong reduced comparison")
    def exact(x, y):
        return ["&&", ["!", at("opaque", x)], ["!", at("opaque", y)]]
    def difference(x, y):
        return ["set", "diff", call("add", x, y, -1, "at")]
    require(signed[6:9] == [
        ["var", "diff", 0],
        ["if", exact("originalLeft", "originalRight"), [difference("originalLeft", "originalRight")],
         [["if", exact("a", "b"), [difference("a", "b")], []]]],
        ["if", ["&&", "diff", at("opaque", "diff")], [["set", "diff", 0]], []]],
        "compareValues: wrong affine difference or opaque fallback")
    # The same derivation may answer a comparison directly, but only
    # against the opposite operand. Reverse only the right-hand query.
    unresolved = ["==", call("orderAnswer", "k", "side"), 2]

    def offset_side(root, other, reverse):
        op = at("formKind", root)
        is_sum = ["==", op, ["text", "+"]]
        test = ["||", is_sum, ["==", op, ["text", "-"]]]
        found = call("offsetEvidence", at("formA", root), at("formB", root), ["?:", is_sum, 1, -1], other)
        if reverse:
            test = ["&&", test, unresolved]
        return ["if", test, [["set", "side", call("mergeRange", "side", found, int(reverse))]], []]

    opaque = ["||", at("opaque", "a"), at("opaque", "b")]
    decided = ["if", ["!=", "answer", 2], [["return", "answer"]], []]
    # Only completed additive operands can supply a signed displacement.
    # Preserve a prior weak order if no equality of bases was proved.
    a, b = [at("formKind", at("formRow", row)) for row in ("a", "b")]
    offset = ["||", ["==", a, ["text", "+"]], ["==", a, ["text", "-"]]]
    offset = ["||", ["||", offset, ["==", b, ["text", "+"]]], ["==", b, ["text", "-"]]]
    directed = ["if", ["&&", ["&&", opaque, unresolved], offset], [
        ["var", "shifted", call("sameTermOperand", "a", "b", 2)],
        ["if", "shifted", [["set", "side", ["-", "shifted", 2]]], []]], []]
    require(signed[15:19] == [
        ["var", "side", call("knownOrder", "a", "b", 0)],
        ["if", ["&&", ["&&", at("orderCount"), opaque], unresolved], [
            ["var", "firstRoot", at("formRow", "a")], ["var", "lastRoot", at("formRow", "b")],
            offset_side("firstRoot", "b", False), offset_side("lastRoot", "a", True)], []],
        directed,
        ["if", ["!=", "side", 3], [
            ["set", "answer", call("orderAnswer", "k", "side")], decided,
            ["if", ["==", "side", 2], [["set", "first", 0]], []],
            ["if", ["==", "side", -2], [["set", "last", 0]], []],
            ["set", "answer", call("decideRelation", "k", "first", "last")], decided], []]],
        "compareValues: wrong offset comparison")
    digit = at("direction", "j")
    varying = ["&&", *[["<", at("lo", x), at("hi", x)] for x in ("a", "b")]]
    merged = call("mergeSigns", "k", at("orderedUse", at("currentFn")), at("collecting"),
                  "first", "last", varying, at("disjointCount"))
    require(signed[19:31] == [
        ["var", "inclusive", call("entryOrder", "k", at("collecting"), ["!=", "diff", 0], "first", "last")],
        ["if", ["==", "inclusive", -2], [["set", "first", 0]], []],
        ["if", ["==", "inclusive", 2], [["set", "last", 0]], []],
        ["if", "demand", [
            ["var", "priorFirst", "first"],
            ["var", "leftTruth", call("relation", "k", "first")],
            ["var", "rightTruth", call("relation", "k", "last")],
            ["var", "atZero", call("relation", "k", 0)],
            ["set", "first", call("demandEnd", "first", "last", [">", "demand", 0],
                                  "leftTruth", "atZero", "rightTruth")],
            ["set", "last", call("demandEnd", "last", "priorFirst", [">", "demand", 0],
                                 "rightTruth", "atZero", "leftTruth")]], []],
        ["var", "j", ["+", at("facts"), 1]],
        ["if", [">", "j", 32], [["do", call("issue", "at", ["text", "budget"],
            ["text", "conditions"])]], []],
        ["var", "merged", merged],
        ["if", "merged", [["set", "first", 0], ["set", "diff", 0]], []],
        choice_record("j", "first", "last", ["?:", "merged", 3, ["!", "diff"]]),
        ["if", ["&&", "merged", digit], [
            ["do", call("recordDistinct", "disjointCount", "disjointLeft", "disjointRight",
                        "originalLeft", "originalRight")],
            ["set", at("corner"), 0], ["return", call("relation", "k", 1)]], []],
        ["var", "evidence", ["?:", digit, digit, "inclusive"]], lex_exclusion()], "compareValues: wrong comparison choice")
    # Check every access that can publish another choice or change its identity.
    # A second write inside the same procedure leaves its effect list unchanged.
    writers = {"compareValues", "compareReads", "importBounds"}
    for owner, body in bodies.items():
        calls = [s[2][1] for s in graph_statements(body) if s[1] == "do" and
                 s[2][:2] == ["call", "recordChoice"]]
        require(len(calls) == int(owner in writers), owner + ": unexpected choice registration")
        stores = [s[2][1] for s in graph_statements(body)
                  if s[1] == "set" and isinstance(s[2], list) and
                  s[2][1] in ("facts", "choiceInfo", "choiceKind", "direction", "activeCall")]
        require(stores == (["activeCall", "activeCall"] if owner == "symbolicCall" else []),
                owner + ": unexpected replay state write")


def check_choice_rules(functions):
    """Both the chosen symbolic row and its peer column must survive the same equalities."""
    rule = contract_rule(functions, ("expandChoice", "choiceInput", "choicePeer", "selectPeers",
                                     "resetExtreme", "projectSides"), "choice")
    row = [0, 32767]
    # Every slot starts cleared, even after a proof that stored symbolic
    # row numbers. Project by the original input slot before comparing.
    sides = ["sides", [0, 2], [8]]
    rule("resetExtreme", [sides, ["ids", row, [8]]], [0, 0], 0,
         writes=[[name, i, 0] for name in ("sides", "ids") for i in range(8)])
    rule("projectSides", [sides, ["ids", [0, 7], [8]]], [0, 0], 0,
         writes=[["ids", i, at("sides", at("ids", i))] for i in range(8)])
    expanded = ["&&", ["&&", ["==", "result", ["+", "amount", 1]], ["<", "position", "result"]],
                ["<", "amount", "result"]]
    rule("expandChoice", [["nodes", [0, 262143], [8]], ["position", [0, 6]], ["amount", [1, 7]],
                          ["left", [1, 262143]], ["right", [1, 262143]]], [2, 8], expanded,
         ["<", "position", "amount"], [["nodes", "position", "left"], ["nodes", "amount", "right"]],
         full_post=True)
    def source(side, peer):
        pair = ["&&", ["==", side, "ret"], [">=", peer, 0]]
        return ["&&", ["&&", pair, ["<", peer, "ret"]], ["<", peer, 8]]

    rule("choiceInput", [["left", [-1, 63]], ["right", [-1, 63]], ["ret", [0, 39]]], [-1, 7],
         ["?:", source("left", "right"), "right", ["?:", source("right", "left"), "left", -1]])
    invalid = ["||", ["<", "left", 33], ["<", "right", 33]]
    initial = ["==", "position", 0]
    left, right = ["==", "prior", "left"], ["==", "prior", "right"]
    survivor = ["?:", invalid, 0, ["?:", initial, "left", ["?:", ["||", left, right], "prior", 0]]]
    opposite = ["?:", invalid, 0, ["?:", ["||", initial, left], "right", ["?:", right, "left", 0]]]
    rule("choicePeer", [["left", row], ["right", row], ["prior", row], ["position", [0, 7]],
                        ["peer", [0, 262143], [1]]], row, survivor, writes=["peer", 0, opposite])
    choose = [">", "second", "first"]
    writes = [["winner", 0, ["?:", [">=", "first", "second"], "first", "second"]]]
    for i in range(8):
        take = choose if i < 2 else ["&&", choose, [">", "amount", i]]
        writes.append(["entries", i, ["?:", take, at("peers", i), at("entries", i)]])
    rule("selectPeers", [["first", row], ["second", row], ["winner", row, [1]],
                         ["entries", [0, 262143], [8]], ["peers", [0, 262143], [8]], ["amount", [2, 8]]],
         [2, 8], "amount", writes=writes)


def check_contract_import(procedures):
    """Check the proof source, entry state and operands at the unverified call sites."""
    from prove_runtime import require
    bodies = {p["proc"]: p["body"] for p in procedures}
    require(set(CONTRACT_PROCEDURES) <= bodies.keys(), "missing contract procedure")
    check_identity(bodies)
    check_demands(procedures)
    check_replay(bodies)
    check_exclusions(bodies)

    def strip(body):
        return [s[1:] for s in body]

    def conjunction(stmt, children):
        return (stmt[:2] == ["if", ["==", "k", ["text", "&&"]]] and
                strip(stmt[2]) == children and not stmt[3])

    def skip_if(condition):
        return ["if", condition, [[[], "return", 0]], []]

    def skip_other_operators(first, *rest):
        condition = ["!=", "k", ["text", first]]
        for op in rest:
            condition = ["&&", condition, ["!=", "k", ["text", op]]]
        return skip_if(condition)

    # Resolve the evidence against the callee, never the caller. Import
    # bounds after the precondition and before any visible array writes.
    body = strip(bodies["symbolicCall"])
    # A correct result equation is useless if its input slot was filled
    # from a different argument, or from the fresh frame itself.
    child = at("child", ["+", ["*", "e", 8], "j"])
    dest = ["+", "base", "j"]
    param = ["+", ["*", "s", 8], "j"]
    require(body[2:5] == [["var", "base", at("nextFrame", 0)],
                          ["set", at("nextFrame", 0), ["+", "base", 8]], ["var", "j", 0]]
            and body[5][:2] == ["while", ["<", "j", at("arity", "f")]], "wrong symbolic frame")
    binding, advance = strip(body[5][2])
    require(advance == ["set", "j", ["+", "j", 1]] and
            binding[:2] == ["if", at("extent", parameter_row(["+", ["*", "s", 8], "j"]))] and
            operations(binding[2]) == [
                ["if", "frame", [["do", call("issue", at("loc", "e"), ["text", "contract"], at("fnName", "f"))]], []],
                ["set", at("env", dest), call("symbolicView", at("target", child), call("proveWindow", child, "frame"))]],
            "symbolicCall: incorrect symbolic view argument")
    value, guard, assign = strip(binding[3])
    require(value == ["var", "v", call("symbolic", child, "frame", 0)] and
            guard[:2] == ["if", ["!", call("inRange", "v", at("lower", param), at("upper", param))]]
            and strip(guard[2]) == [["do", call("issue", at("loc", "e"), ["text", "argument-range"],
                                                  at("fnName", "f"))]] and not guard[3] and
            assign == ["set", at("env", dest), "v"], "incorrect symbolic scalar argument")
    trusted = ["var", "eq", call("callEvidence", at("exempt", "f"), at("solution", "f"))]
    pre = at("pre", "s")
    require(len(body) == 20 and body[:2] == [["var", "f", at("target", "e")], ["var", "s", at("spec", "f")]] and
            body[6:11] == [["do", call("proveLoans", "e", "s", "base")],
                          ["var", "priorSite", at("activeCall")], ["set", at("activeCall"), "e"],
                          ["var", "callerWidth", at("activeWidth", 0)],
                          ["set", at("activeWidth", 0), at("wide", "s")]] and
            body[11][:2] == ["if", ["&&", pre, ["!", at("lo", call("symbolic", pre, "base", 0))]]] and
            strip(body[11][2]) == [["do", call("issue", at("loc", "e"), ["text", "precondition"],
                                                at("contract", "f"))]] and not body[11][3] and
            body[12:14] == [["var", "out", 0], trusted] and body[14][:2] == ["if", [">", "eq", 0]] and
            body[15:] == [["do", call("applyUpdate", "e", "s", "base")],
                          ["set", at("activeCall"), "priorSite"],
                          ["set", at("activeWidth", 0), "callerWidth"],
                          ["set", at("nextFrame", 0), "base"],
                          ["return", call("checked", "out", at("loc", "e"))]], "invalid evidence source")
    direct, fallback = map(strip, body[14][2:])
    require(direct == [["set", "out", call("symbolic", "eq", "base", 0)],
                       ["do", call("narrow", ["slice", "lo", "out", 1], ["slice", "hi", "out", 1],
                                   at("outLo", "s"), at("outHi", "s"))]] and
            fallback[0] == ["set", at("corner", 0), 0] and
            len(fallback) == 3 and fallback[1] == ["set", "out", call("interval", at("outLo", "s"),
                                                                      at("outHi", "s"), 1)] and
            fallback[2][:2] == ["if", ["==", "eq", 0]] and not fallback[2][3] and
            strip(fallback[2][2]) == [
                ["var", "resultSlot", call("retSlot", at("arity", "f"), at("nodeCount", "f"))],
                ["set", at("env", ["+", "base", "resultSlot"]), "out"],
                ["do", call("importBounds", at("post", "s"), "base", "resultSlot")],
                ["do", call("refine", "out", at("loc", "e"))]], "unproved callee postcondition")

    def operands(first, second):
        offset = ["*", "e", 8]
        return [["var", "k", at("op", "e")], ["var", first, at("child", offset)],
                ["var", second, at("child", ["+", offset, 1])]]

    predicate = call("comparisonCode", call("byte", "k", 0), call("byte", "k", 1))
    bounds = strip(bodies["importBounds"])
    require(len(bounds) == 25 and bounds[:3] == operands("x", "y") and conjunction(bounds[3], [
        ["do", call("importBounds", "x", "frame", "resultSlot")],
        ["return", call("importBounds", "y", "frame", "resultSlot")]]),
        "conditional result imported as unconditional")
    rows = ["orderCount", "orderLeft", "orderRight", "orderDir"]
    def result_operand(node, other):
        return ["&&", ["&&", ["==", at("op", node), ["text", "id"]],
                        ["==", at("slot", node), "resultSlot"]],
                ["!", call("mentions", at("height", other))]]

    full = [">=", at("facts", 0), 32]
    require(bounds[5:14] == [
                skip_other_operators("<", "<=", ">", ">=", "=="),
                ["var", "left", result_operand("x", "y")],
                ["var", "right", result_operand("y", "x")],
                skip_if(["||", ["&&", ["!", "left"], ["!", "right"]],
                         ["&&", full, [">=", at("orderCount", 1), 32]]]),
                ["var", "bound", call("contractOrder", predicate)], skip_if(["==", "bound", 3]),
                ["var", "a", call("symbolic", "x", "frame", 0)],
                ["var", "b", call("symbolic", "y", "frame", 0)], ["var", "at", at("loc", "e")]] and
            bounds[14][:2] == ["if", ["<", at("orderCount", 1), 32]] and
            operations(bounds[14][2]) == [
                ["if", ["==", at("slot", "e"), 2], [["set", row, lex_position(row)] for row in ("a", "b")], []],
                ["do", call("addOrder", *rows, "a", "b", "bound", 1)]]
            and not bounds[14][3], "incorrect contract order or operands")
    # For integers a <= b is equivalent to a-b-1 < 0. Only the affine
    # difference is shifted, never the endpoints of the original edge.
    shift = bounds[19]
    require(bounds[15:19] == [
                skip_if(["||", ["||", ["||", ["==", at("slot", "e"), 2], at("opaque", "a")], at("opaque", "b")], full]),
                ["var", "v", call("add", "a", "b", -1, "at")],
                skip_if(["||", at("opaque", "v"), full]),
                ["var", "side", call("sign", "bound")]] and
            shift[:2] == ["if", ["||", ["==", "bound", -2], ["==", "bound", 2]]] and
            strip(shift[2]) == [["set", "v", call("add", "v", constant_row("side"), 1, "at")]]
            and not shift[3] and bounds[20:] == [
                skip_if(at("opaque", "v")), ["var", "j", ["+", at("facts", 0), 1]],
                choice_record("j", "side", "side", 2),
                ["do", call("copyVal", "v", "j")], ["return", 0]],
            "incorrect affine contract difference or inclusive shift")

    def stop(condition, result=0):
        return ["if", condition, [["return", result]], []]

    def advance(name):
        return ["set", name, ["+", name, 1]]

    # All leaves must be checked before the result can be published.
    # Reject an overlong list in its entirety, including its prefix.
    def row(slot):
        return at("identity", at("env", ["+", "frame", slot]))

    def wrong_op(arm, op):
        return ["!=", at("op", arm), ["text", op]]

    left, right = at("slot", "l"), at("slot", "r")
    nodes, scratch = "pendingNodes", "pendingArms"
    expand = [stop([">=", "amount", 8]),
              ["set", "amount", call("expandChoice", nodes, "pos", "amount", "l", "r")]]
    # In query mode [0,pos) is already consumed, so its node slots can
    # hold the second column. Both columns refer to the same equalities.
    # A rejected anchor (zero) can never re-enter the intersection.
    col_a = at(scratch, "pos")
    querying = ["<", "resultSlot", 0]
    peers = [stop(["||", ["||", ["<", "frame", 0], [">", left, 63]], [">", right, 63]]),
             ["var", "a", row(left)], ["var", "b", row(right)],
             ["set", "first", call("choicePeer", "a", "b", "first", "pos", ["slice", scratch, "pos", 1])],
             ["set", "second", call("choicePeer", "b", "a", "second", "pos", ["slice", nodes, "pos", 1])],
             stop(["&&", ["!", "first"], ["!", "second"]])]
    inputs = [["var", "parameterId", call("choiceInput", left, right, "resultSlot")],
              stop(["<", "parameterId", 0]), ["var", "inputId", "parameterId"],
              ["if", [">=", "frame", 0], [["set", "inputId", row("parameterId")], stop(["<", "inputId", 33])], []],
              ["set", col_a, "inputId"]]
    leaf = [stop(["||", ["||", wrong_op("arm", "=="), wrong_op("l", "id")], wrong_op("r", "id")]),
            ["if", querying, peers, inputs], advance("pos")]
    arm = ["*", "arm", 8]
    scan = [["var", "arm", at(nodes, "pos")], ["var", "l", at("child", arm)],
            ["var", "r", at("child", ["+", arm, 1])],
            ["if", ["==", at("op", "arm"), ["text", "||"]], expand, leaf]]
    target = at("choiceTarget", 0)
    publish = [["return", call("selectPeers", "first", "second", "choiceTarget", scratch, nodes, "amount")]]
    require(operations(bodies["collectChoices"]) == [
        ["var", "amount", call("expandChoice", nodes, 0, 1, "x", "y")], ["var", "pos", 0],
        ["var", "first", 0], ["var", "second", 0],
        ["while", ["<", "pos", "amount"], scan],
        ["if", querying, publish, []], ["return", "amount"]],
        "misbound contract alternatives")

    # A structural extremum proof may use only unconditional comparisons
    # from this specification. Track one complete list, including the last
    # candidate, and clear all earlier bounds before reading a new contract.
    def opcode(node, value):
        return ["==", at("op", node), ["text", value]]

    total = at("extremeCount", 0)
    sides = "resultSides"
    slot_a, slot_b = at("slot", "a"), at("slot", "b")
    direct_bound = ["&&", ["&&", ["||", opcode("e", "<="), opcode("e", ">=")],
                            opcode("a", "id")], opcode("b", "id")]
    terminal = [
        ["if", ["&&", opcode("e", "||"), ["!", total]],
         [["set", total, call("collectChoices", "a", "b", -1, "r")]], []],
        ["if", direct_bound, [
            ["var", "position", call("choiceInput", slot_a, slot_b, "r")],
            ["if", [">=", "position", 0],
             [["do", call("resultBound", slot_a, slot_b, "r", opcode("e", ">="), sides, "position")]], []]], []],
        stop(wrong_op("e", "=="))]
    reduction = operations(bodies["reducedFormula"])
    require(reduction[:2] == operands("a", "b")[1:] and reduction[2][:2] == ["if", opcode("e", "&&")]
            and reduction[2][3] == terminal and reduction[2][2][3][3] == [
                ["var", "left", call("reducedFormula", "a", "s", "r")],
                stop([">", "left", 0], "left"),
                ["return", call("conjoined", "left", call("reducedFormula", "b", "s", "r"))]],
            "conditional or incomplete extremum premise")
    check = operations(bodies["verify"])[1][2]
    solution = at("solution", "f")
    result = call("retSlot", at("arity", "f"), at("nodeCount", "f"))
    require(check[2] == ["var", "s", at("spec", "f")] and check[3][:2] == ["if", at("exempt", "f")]
            and check[3][3] == [
                ["set", total, 0], ["do", call("resetExtreme", sides, scratch)],
                ["set", solution, call("reducedFormula", at("post", "s"), "s", result)],
                ["if", ["&&", ["!", solution], total], [
                    ["do", call("projectSides", sides, scratch)],
                    ["set", solution, call("commonExtreme", scratch, total)]], []]]
            and check[4] == ["if", at("incremental", 0), [["do", call("reuseProof", "f", "s")]],
                             [["do", call("verifyOne", "f", "s")]]], "stale or incomplete extremum evidence")

    def group(tag):
        return ["slice", "choiceRows", call("groupOffset", tag), 8]

    groups = at("choiceGroups", 0)
    tags = [["slice", field, "output", 1] for field in ("formA", "formB")]
    label = ["text", "choice"]
    kind = cell("formKind", "output")
    pair = [["do", call("recordOperands", *tags, "output", at(scratch, 0), at(scratch, 1),
                        cell("formRow", "output"), kind, label)]]
    many = [stop([">=", groups, 32]), ["var", "groupId", ["+", groups, 1]],
            ["var", "published", call("storeChoices", scratch, group("groupId"), *tags, "groupId", "amount", kind, label)],
            ["set", groups, "published"]]
    disjunction = ["==", "k", ["text", "||"]]
    require(operations(bodies["importBounds"])[4] == ["if", disjunction, [
        ["var", "output", at("env", ["+", "frame", "resultSlot"])], stop(at("formKind", "output")),
        ["var", "amount", call("collectChoices", "x", "y", "frame", "resultSlot")], stop(["!", "amount"]),
        ["if", ["==", "amount", 2], pair, many], ["return", 0]], []],
        "wrong result slot or incomplete choice")

    def header(current, count):
        return [["var", "tag", at("formA", current)], ["var", "payload", at("formB", current)],
                ["var", count, call("choiceCount", "tag", "payload")]]

    def select(current, count, index):
        return ["?:", ["==", count, 2], call("choiceRow", current, "tag", "payload", index),
                call("groupRow", group("tag"), current, count, index)]

    def contains(candidate):
        return call("containsRow", scratch, "amount", candidate)

    # The shortcut and uniqueness proof each need ALL candidates.
    def covers(test, result):
        check = [["var", "candidate", select("targetRow", "options", "covered")],
                 ["set", "matched", test], advance("covered")]
        return ["if", ["==", at("formKind", "targetRow"), label], [
            *header("targetRow", "options"), ["var", "covered", 0], ["var", "matched", 1],
            ["while", ["&&", ["<", "covered", "options"], "matched"], check], stop("matched", result)], []]

    one = constant_row(1)
    check = [["var", "targetRow", target], stop(contains("targetRow"), one), covers(contains("candidate"), one)]
    offset = ["*", "e", 8]
    query = call("collectChoices", at("child", offset), at("child", ["+", offset, 1]), "frame", -1)
    require(operations(bodies["symbolic"])[8] == ["if", disjunction, [["var", "amount", query],
            ["if", ["&&", "amount", [">=", target, 33]], check, []]], []], "incomplete membership proof")
    unique = operations(bodies["proveUnique"])
    opposed = call("opposingBound", "prior", call("knownOrder", "other", "candidate", 0))
    require(unique[6][:2] == ["if", "accepts"] and unique[6][2][4:8] == [
        ["var", "prior", call("knownOrder", "other", "actual", 0)],
        stop(["||", ["==", "prior", 0], ["==", call("knownOrder", "other", "actual", 1), 0]]),
        ["var", "targetRow", at("identity", "actual")], covers(opposed, 0)], "incomplete uniqueness proof")

    failure = call("issue", "at", ["text", "intent-uniqueness-unproved"], at("intentName", "s"))
    require(unique[6][2][8:] == [
        stop(["||", at("opaque", "other"), at("opaque", "actual")], failure),
        ["var", "diff", call("add", "other", "actual", -1, "at")],
        stop(["||", call("inRange", "diff", 0, 0), [">", at("lo", "diff"), at("hi", "diff")]]),
        ["do", failure]], "proveUnique: incorrect range evidence")

    def either(name):
        return ["==", at("formKind", at("identity", name)), label]

    reads = strip(bodies["compareReads"])
    eq = ["||", ["==", "k", ["text", "=="]], ["==", "k", ["text", "!="]]]
    undecided = ["==", call("orderAnswer", "predicate", call("knownOrder", "a", "b", 0)), 2]
    require(len(reads) == 13 and reads[3] == ["var", "predicate", predicate] and
            reads[9][:2] == ["if", ["&&", ["&&", eq, ["||", either("a"), either("b")]], undecided]]
            and not reads[9][3] and reads[10] == ["var", "answer", call("compareValues", "a", "b",
                                                                        "predicate", "at", "e", "demand")],
            "incorrect choice trigger")
    start, visit = strip(reads[9][2])
    require(start == ["var", "pos", 0] and visit[:2] == ["while", ["<", "pos", 2]],
            "incomplete choice traversal")
    current, split, advance = strip(visit[2])
    require(current == ["var", "current", at("identity", ["?:", "pos", "b", "a"])]
            and advance == ["set", "pos", ["+", "pos", 1]]
            and split[:2] == ["while", ["&&", ["==", at("formKind", "current"), label],
                                        ["<", at("facts", 0), 32]]], "incorrect choice operand")
    require(strip(split[2]) == [
        ["var", "next", ["+", at("facts", 0), 1]], *header("current", "amount"),
        choice_record("next", 0, ["-", "amount", 1], 3),
        ["var", "picked", select("current", "amount", at("direction", "next"))],
        ["do", call("addOrder", *rows, "current", "picked", 0, 0)],
        reset_form("current", "current"),
        ["set", "current", at("identity", "picked")]], "unproved choice or missing replay arm")

    # The proof key encodes the caller's body. Independently verify
    # every direct imported interface before restoring any counters.
    reuse = operations(bodies["reuseProof"])
    require(len(reuse) == 15 and reuse[:13] == [
        ["var", "name", at("fnName", "f")], ["do", call("capture")], ["do", call("showSource", "f", 3)],
        ["var", "own", ["!=", call("cacheGet", 1, "name", 0), 0]],
        ["do", call("cachePut", 1, "name", 0, ["text", "1"])], ["do", call("capture")],
        ["do", call("showSource", "f", 4)], ["var", "proof", call("cacheGet", 2, "name", 0)],
        ["var", "d", ["?:", ["&&", "proof", "own"], at("uses", "s"), -1]],
        ["while", [">", "d", 0], [["var", "binding", at("seen", "d")],
            ["set", "d", call("nextImport", "d", at("edge", "d"), "binding", at("intentName", "binding"),
                              at("interfaceMatch", "binding"))]]],
        ["var", "packed", ["?:", "proof", call("number", "proof"), 0]],
        ["var", "decision", call("restoreProof", ["slice", "paths", "f", 1], "steps", "proofHits",
                                ["slice", "interfaceMatch", "s", 1], "own", "d", "packed")],
        ["if", ["<", "decision", 0], [["do", call("error", ["text", "proof-budget"])]], []]]
        and reuse[13][:2] == ["if", ["!", "decision"]] and not reuse[13][3]
        and reuse[13][2][3:] == [
            ["do", call("verifyOne", "f", "s")], ["do", call("capture")],
            ["do", call("num", call("packProof", at("paths", "f"), at("proofStart"), at("steps")))],
            ["set", "proof", call("finish")]]
        and reuse[14] == ["return", call("cachePut", 2, "name", 0, "proof")], "unchecked proof reuse")

    # Keep the same zero hypothesis for each selected child.
    def rec(node):
        return call("guardedFactor", node, "multiplier")

    def tag_at(name, kind):
        return ["==", at("op", name), ["text", kind]]

    def unsigned(name):
        return ["while", tag_at(name, "neg"), [["set", name, trace_operand(name, 0)]]]

    def same_pair(x, y):
        return ["&&", call("identical", "a", x), call("identical", "b", y)]

    excluded = call("guardExcludesZero", "predicate", "literalFirst", at("val", "literal"))
    second = ["?:", "b", rec("b"), 0]
    third = ["?:", ["==", "kind", 4], rec(guard_child(2)), 0]
    logical = ["<", "kind", 5]
    require(operations(bodies["guardedFactor"]) == [
        ["if", ["!", "e"], [["return", 0]], []], ["var", "k", at("op", "e")],
        ["var", "kind", call("guardKind", call("byte", "k", 0), call("byte", "k", 1), at("count", "e"))],
        ["if", ["!", "kind"], [["return", 0]], []],
        ["var", "a", guard_child(0)], ["var", "test", ["?:", logical, rec("a"), 0]],
        ["var", "b", guard_child(1)],
        ["if", logical, [["return", call("guardBranch", "kind", "test", second, third)]], []],
        ["var", "predicate", predicate], ["var", "literalFirst", tag_at("a", "num")],
        ["var", "literal", ["?:", "literalFirst", "a", "b"]],
        ["var", "subject", ["?:", "literalFirst", "b", "a"]], unsigned("subject"),
        ["var", "matched", ["&&", tag_at("literal", "num"), call("identical", "subject", "multiplier")]],
        ["var", "left", ["?:", tag_at("multiplier", "-"), trace_operand("multiplier", 0), 0]],
        ["var", "right", ["?:", "left", trace_operand("multiplier", 1), 0]],
        ["var", "paired", ["&&", "left",
                           ["||", same_pair("left", "right"), same_pair("right", "left")]]],
        ["return", call("zeroPredicate", "predicate", "paired", "matched", excluded)]],
        "guardedFactor: incorrect zero hypothesis")

    # Use the original operand for cancellation. Stripping negations is
    # valid only while checking for zero, never for matching both sides.
    direct = ["||", tag_at("basis", "id"), tag_at("basis", "at")]
    bounded = call("guardInput", direct, at("slot", "basis"), at("inputs", "s"),
                   ["slice", "lower", ["*", "s", 8], 8], ["slice", "upper", ["*", "s", 8], 8])
    key = ["+", ["*", "b", 8], "j"]
    opposite = ["-", ["+", ["*", "b", 8], 1], "j"]
    sub = lambda pos: at("child", pos)
    common = lambda pos: call("identical", "common", sub(pos))
    isolate = operations(bodies["isolate"])
    require(isolate[12:17] == [
        ["var", "nz", ["!=", "coefficient", 0]],
        ["if", ["&&", ["==", "k", ["text", "*"]], ["!", "coefficient"]], [
            ["var", "basis", "common"], unsigned("basis"),
            ["set", "nz", ["||", bounded, ["<", call("guardedFactor", at("pre", "s"), "basis"), 0]]]], []],
        ["var", "how", call("cancellation", call("byte", "k", 0), "nz")],
        ["if", ["!", "how"], [["return", 0]], []],
        ["if", ["&&", ["&&", ["!", "coefficient"], "b"], ["==", at("op", "b"), "k"]], [
            ["if", common(opposite), [["set", "term", sub(key)]], [
                ["if", ["&&", ["==", "how", 2], common(key)], [["set", "term", sub(opposite)]], []]]]], []]]
        and isolate[18:] == [["return", call("isolate", "next", "term", "s", "r")]],
        "isolate: incorrect guarded cancellation")


RANGE_PROCEDURES = ("refine", "inRange")


def check_range_flow(procedures):
    """Only project affine rows, with the source, orientation and budget of each projection fixed."""
    from prove_runtime import require
    projection = {"projectFact", "lowerEnvelope", "premiseSign", "residualRow", "residualTerms", "rowExcess", "pivotScale", "projectionPair"}
    # Equation scans borrow scratch only, between complete range scans.
    clients = {p["proc"] for p in procedures if projection.intersection(p["uses"])}
    require(all(projection.intersection(p["uses"]) == {"residualRow"} for p in procedures
                if p["proc"] == "projectEquations"), "unexpected nested range projection")
    raw = {p["proc"]: p for p in procedures if p["proc"] in RANGE_PROCEDURES}
    # Addition uses only the row primitives, with no projection scratch.
    require(all(projection.intersection(p["uses"]) == {"residualTerms", "rowExcess"}
                for p in procedures if p["proc"] == "add"), "unexpected addition projection")
    require(clients == {"inRange", "refine", "projectEquations", "add"} and raw.keys() == set(RANGE_PROCEDURES),
            "unexpected range projection clients")

    def body(name, args, code):
        require(raw[name]["args"] == args.split() and operations(raw[name]["body"]) == code,
                name + ": incorrect range projection")

    def terms(row):
        return ["slice", "delta", ["*", row, 16], 16]

    def slope(row):
        return at("delta", ["+", ["*", row, 16], "j"])

    def advance(index):
        return ["set", index, ["+", index, 1]]

    def affine(row, block):
        return ["if", call("affineFact", at("choiceKind", row)), block, []]

    endpoints = [cell(t, "v") for t in ("lo", "hi")]

    def project(ka, kb):
        # The same rows and multipliers must supply the whole residual
        # vector, the origin and both signed premises. No intervening use.
        a = "a" if kb else "j"
        peer = terms("b") if kb else ["slice", "delta", 0, 16]
        base = call("residualTerm", at("origin", "v"), at("origin", a), at("origin", "b") if kb else 0, ka, kb)
        # A single affine premise uses the same signed product as
        # PremiseSign. The unused second row and coefficient are zero.
        da = call("premiseSign", ka, at("direction", a)) if kb else ["*", ka, at("direction", a)]
        db = call("premiseSign", kb, at("direction", "b")) if kb else 0
        return [
            ["do", call("residualTerms", "residualRow", terms("v"), terms(a), peer, ka, kb)],
            ["do", call("projectFact", *endpoints, "residualRow", base,
                        call("lowerEnvelope", "residualRow"), da, db)]]

    message = call("issue", "at", ["text", "proof-required"], ["text", "coefficient limit"])
    finish = ["return", call("refineOrder", "v")]
    # The affine indicator is 0 or 1. In the loop weight is exactly
    # 1 or -1, so both possible divisions below have zero remainder.
    projection_body = [
        ["if", call("rowExcess", at("origin", "v"), terms("v")), [["do", message]], []],
        ["do", call("projectFact", *endpoints, terms("v"), at("origin", "v"),
                    call("lowerEnvelope", terms("v")), 0, 0)],
        ["var", "j", 1],
        ["while", ["<=", "j", at("facts")], [
            ["var", "weight", call("affineFact", at("choiceKind", "j"))],
            ["while", "weight", [*project("weight", 0),
                ["set", "weight", ["/", ["+", "weight", 1], -2]]]], advance("j")]]]
    body("refine", "v at", [["if", ["!", at("opaque", "v")], projection_body, []], finish])

    state = call("rangeState", at("lo", "v"), at("hi", "v"), "left", "right")
    refresh = ["set", "verdict", state]
    args = [at("origin", "v"), at("origin", "a"), "scale", at("direction", "a")]
    # The pivot only proposes a ratio. Its orientation must also be used for
    # the two full vectors and for the subsequent translation of constants.
    inverse, large, small = (at("residualRow", i) for i in range(3))
    multiple = call("zeroMultiple", "scale", ["slice", "delta", large, 16], ["slice", "delta", small, 16])
    endpoint = call("scaledBound", *args, inverse)
    single = [
        ["var", "scale", call("pivotScale", "residualRow", "a", "v", slope("a"), slope("v"))],
        ["if", ["&&", "scale", multiple], [
            ["do", call("applyBound", *endpoints, endpoint, "scale", at("direction", "a"))]], []]]

    def pair(prior):
        return call("projectionPair", "residualRow", prior, at("direction", "a"), at("direction", "b"))

    # The old plan is dead before the first pair. Save both weights
    # before residualTerms writes all sixteen cells, then advance once.
    pairs = [
        ["while", "remaining", [
            ["var", "ka", at("residualRow", 1)], ["var", "kb", at("residualRow", 2)],
            *project("ka", "kb"), ["set", "remaining", pair("remaining")]]]]
    more = ["!", "verdict"]
    pivot = [["var", "j", call("firstAxis", terms("a"))], ["if", ["<", "j", 16], single, []]]
    plan = call("beginProjection", "residualRow", ["==", "b", "a"], at("direction", "a"), at("direction", "b"))
    attempt = [["var", "remaining", plan], *debit("remaining", "paid"),
               ["if", ["==", "remaining", 17], pivot, pairs], refresh]
    probe = [["var", "b", "a"],
             ["while", ["&&", more, ["<=", "b", at("facts")]], [affine("b", attempt), advance("b")]]]
    body("inRange", "v left right", [
        ["var", "verdict", state], ["var", "a", 1],
        ["while", ["&&", ["&&", more, ["!", at("opaque", "v")]], ["<=", "a", at("facts")]],
         [affine("a", probe), advance("a")]],
        ["if", ["&&", more, [">", at("orderCount"), 1]], [["do", call("knownOrder", "v", 0, 0)]], []],
        ["return", ["==", state, 1]]])


RANGE_FUNCTIONS = ("basisWidth", "equationColumn", "rangeState", "firstAxis", "scaledBound", "beginProjection", "applyBound",
                   "abs", "fitsCoefficient", "pivotScale", "zeroMultiple", "affineFact", "equationFact", "premiseSign",
                   "residualTerm", "residualTerms", "negativePart", "lowerEnvelope",
                   "projectionPair", "projectFact", "coefficientExcess", "rowExcess")


def check_range_rules(functions):
    """Check the independently specified integer bounds, marker and sign rules."""
    from functools import reduce
    rule = contract_rule(functions, RANGE_FUNCTIONS, "range", "i64")

    def choose(test, yes=1, no=0):
        return ["?:", test, yes, no]

    m = 1 << 54
    full = [str(-(1 << 63)), str((1 << 63) - 1)]
    coef = [str(-m), str(m)]
    sign, bit = [-1, 1], [0, 1]
    contained = ["&&", [">=", "minimum", "floor"], ["<=", "maximum", "ceiling"]]
    rule("rangeState", [[n, full] for n in ("minimum", "maximum", "floor", "ceiling")], sign,
         choose([">", "minimum", "maximum"], -1, choose(contained)))
    first = 16
    for j in reversed(range(16)):
        first = choose(["!=", at("terms", j), 0], j, first)
    rule("firstAxis", [["terms", coef, [16]]], [0, 16], first)
    rule("abs", [["x", [str(1 - (1 << 63)), full[1]]]], [0, full[1]], choose(["<", "x", 0], ["-", "x"], "x"))
    fits = choose(["&&", [">=", "x", coef[0]], ["<=", "x", coef[1]]])
    rule("fitsCoefficient", [["x", full]], bit, fits)

    def square(x):
        q = ["/", x, str(m + 1)]
        return ["*", q, q]

    def score(row):
        return reduce(lambda a, b: ["+", a, b], map(square, row))

    peak = ((1 << 63) // (m + 1)) ** 2
    rule("coefficientExcess", [["x", full]], [0, peak],
         ["&&", ["==", "result", square("x")], ["==", choose(["==", "result", 0]), fits]],
         uses=["FitsCoefficient"], full_post=True)
    rule("rowExcess", [["base", full], ["terms", full, [16]]], [0, 17 * peak],
         score(["base"] + [at("terms", j) for j in range(16)]), uses=["CoefficientExcess"])

    # A quotient truncated toward zero is nonzero exactly when the
    # dividend has at least the magnitude of the nonzero divisor.
    q = ["/", "wanted", "fact"]
    forward = ["!=", q, 0]
    value_start, premise_start = ["*", "value", 16], ["*", "premise", 16]
    plan = [choose(forward, 0, 1), choose(forward, value_start, premise_start), choose(forward, premise_start, value_start)]
    exact = choose(["==", ["%", "wanted", "fact"], 0], q, 0)
    inverse = ["&&", ["!=", "wanted", 0], ["==", ["%", "fact", "wanted"], 0]]
    rule("pivotScale", [["plan", full, [16]], ["premise", [1, 32]], ["value", [1, 32767]],
                        ["fact", coef], ["wanted", coef]], coef,
         choose(forward, exact, choose(inverse, ["/", "fact", "wanted"], 0)),
         ["!=", "fact", 0], [["plan", j, value] for j, value in enumerate(plan)])

    # Remainders have magnitude < m and quotient differences <= 2*m.
    # Shifting by B=4*m and taking the truncating remainder forces
    # opposite signs on the two sides. Equality requires every zero.
    modulus = str(4 * m)

    def all_zero(start, end, expression):
        def residue(j, op):
            return ["%", [op, expression(j), modulus], modulus]

        lhs = reduce(lambda a, b: ["+", a, b], (residue(j, "-") for j in range(start, end - 1)))
        return ["==", lhs, residue(end - 1, "+")]

    checks = [["==", ["/", at("fact", j), "scale"], at("wanted", j)] for j in range(4)]
    checks.append(all_zero(0, 4, lambda j: ["%", at("fact", j), "scale"]))
    checks.append(all_zero(4, 16, lambda j: ["-", ["/", at("fact", j), "scale"], at("wanted", j)]))
    checks.append(all_zero(4, 16, lambda j: ["%", at("fact", j), "scale"]))
    rule("zeroMultiple", [["scale", coef], ["fact", coef, [16]], ["wanted", coef, [16]]], bit,
         choose(reduce(lambda a, b: ["&&", a, b], checks)), ["!=", "scale", 0])

    marker, k = str(3*m + 1), "multiplier"
    domain = [str(-3*m), marker]
    params = [[n, coef] for n in ("v", "base", k)] + [["side", sign]]
    product = ["*", k, "side"]

    def scaled(low, high):
        outside = ["||", ["<", "base", ["/", low, k]], [">", "base", ["/", high, k]]]
        return choose(outside, marker, ["+", ["-", "v", ["*", k, "base"]], product])

    numerator = ["-", "side", "base"]
    trunc = ["+", "v", ["/", numerator, k]]
    correction = choose([">", ["*", "side", numerator], 0], choose([">", k, 0], "side", ["-", "side"]), 0)
    inverse = choose(["==", ["%", numerator, k], 0], trunc,
                     choose(["==", "side", 0], marker, ["+", trunc, correction]))
    rule("scaledBound", params + [["inverse", bit]], domain,
         choose(["==", k, 0], marker, choose(["==", "inverse", 1], inverse,
                choose([">", k, 0], scaled(*coef), scaled(*reversed(coef))))))

    def update(cell_name, op, valid, limit):
        prior = at(cell_name)
        return [cell_name, 0, choose(["&&", valid, [op, limit, prior]], limit, prior)]

    cells = [[name, full, [1]] for name in ("left", "right")]
    sides = [("left", ">"), ("right", "<")]
    writes = [update(name, op, ["&&", ["!=", "limit", marker], [op+"=", product, 0]], "limit")
              for name, op in sides]
    rule("applyBound", cells + [["limit", domain]] + params[2:], [0, 0], 0, ["!=", k, 0], writes)
    rule("affineFact", [["factKind", [0, 3]]], bit,
         choose(["||", ["==", "factKind", 0], ["==", "factKind", 2]]), width="i32")
    affine = ["||", ["==", "factType", 0], ["==", "factType", 2]]
    rule("equationFact", [["factType", [0, 3]], ["side", [-1, 7]]], bit,
         choose(["&&", affine, ["==", "side", 0]]), uses=["AffineFact"], width="i32")
    # The selected coefficient is also passed as the pivot. Each residue
    # lies in [0,2M), so equality rules out a nonzero off-axis term.
    modulus = str(2*m)
    norm = reduce(lambda x, y: ["+", x, y],
                  (["%", ["+", at("c", i), modulus], modulus] for i in range(16)))
    invalid_basis = reduce(lambda x, y: ["||", x, y], [
        ["!=", "owner", "rowId"], ["!=", "ambiguous", 0], ["<", "rowId", 33], [">", "rowId", "last"],
        ["!=", ["/", "base", str(m+1)], 0], ["<=", "pivot", 0]])
    rule("basisWidth", [["rowId", [0, 32767]], ["last", [0, 32767]], ["ambiguous", bit],
                        ["owner", [0, 32767]], ["base", full], ["c", coef, [16]], ["pivot", coef]], [0, str(m)],
         choose(invalid_basis, 0, choose(["==", norm, "pivot"], "pivot", 0)))
    rule("equationColumn", [["cells", full, [3]], ["prior", [0, 2]], ["axis", [0, 15]], ["active", [0, 16]],
                            ["left", [str(-2*m), modulus]], ["right", coef]], [0, 3],
         choose(["&&", ["==", "left", 0], ["==", "right", 0]], "prior",
                choose(["||", [">=", "axis", "active"], ["==", "prior", 2]], 3, ["+", "prior", 1])),
         writes=[["cells", i, value] for i, value in enumerate(("axis", "left", "right"))])
    rule("premiseSign", [["coefficient", sign], ["originalSign", sign]], sign,
         ["*", "coefficient", "originalSign"], width="i32")
    r = 3*m

    def subtract(v, a, b):
        return ["-", ["-", v, ["*", "ka", a]], ["*", "kb", b]]

    factors = [["ka", sign], ["kb", sign]]
    component = [str(-r), str(r)]
    rule("residualTerm", [[n, coef] for n in ("value", "a", "b")] + factors, component,
         subtract("value", "a", "b"))
    vectors = [[n, coef, [16]] for n in ("v", "a", "b")]
    rule("residualTerms", [["dst", full, [16]], *vectors, *factors], [0, 0], 0,
         writes=[["dst", j, subtract(at("v", j), at("a", j), at("b", j))] for j in range(16)],
         uses=["ResidualTerm"])
    product = ["*", "sideA", "sideB"]
    start, stop = ["==", "prior", 0], ["==", "prior", 1]
    two, four = ["==", "prior", 2], ["==", "prior", 4]
    equality = ["==", product, 0]
    size = choose(equality, 4, 2)
    single = ["==", "single", 1]
    rule("beginProjection", [["weights", full, [16]], ["single", bit], ["sideA", sign], ["sideB", sign]],
         [2, 17], choose(single, 17, size),
         writes=[["weights", 1, choose(single, at("weights", 1), 1)],
                 ["weights", 2, choose(single, at("weights", 2), choose(["<", product, 0], -1, 1))]],
         uses=["ProjectionPair"])
    first = choose(stop, 0, choose(["||", two, four], -1, 1))
    second = choose(stop, 0, choose(start, choose(["<", product, 0], -1, 1),
                                   choose(["&&", two, ["<=", product, 0]], 1, -1)))
    rule("projectionPair", [["weights", full, [16]], ["prior", [0, 4]], ["sideA", sign], ["sideB", sign]],
         [0, 4], choose(start, size, ["-", "prior", 1]), ["||", equality, ["<=", "prior", 2]],
         [["weights", 1, first], ["weights", 2, second]], uses=["PremiseSign"])

    def negative(x):
        return ["*", x, ["/", ["-", str(r), x], str(r+1)]]

    rule("negativePart", [["x", component]], [str(-r), 0], negative("x"))
    terms = ["terms", component, [16]]
    low = reduce(lambda a, b: ["+", a, b], (negative(at("terms", i)) for i in range(16)))
    total = reduce(lambda a, b: ["+", a, b], (at("terms", i) for i in range(16)), "base")
    subtotal = [str(-16*r), 0]
    rule("lowerEnvelope", [terms], subtotal, low, uses=["NegativePart"])
    # The postcondition of LowerEnvelope must establish the exact
    # precondition used to derive both endpoints of this same row.
    limits = {"left": ["+", "base", "negative"], "right": ["-", total, "negative"]}
    da, db = "da", "db"
    # A signed premise in {-1,0,1} excludes a direction exactly when
    # the corresponding factor is zero. For equality both factors are 1.
    writes = []
    for name, op in sides:
        offset = "+" if op == ">" else "-"
        enabled = [">", ["*", [offset, 1, da], [offset, 1, db]], 0]
        writes.append(update(name, op, enabled, ["+", ["+", limits[name], da], db]))
    rule("projectFact", cells + [terms, ["base", component], ["negative", subtotal], [da, sign], [db, sign]],
         [0, 0], 0, pre=["==", "negative", low], writes=writes)


def check_trace_membership(functions):
    """The five low bits of the zero-based name index select one bit in a row."""
    from prove_runtime import require

    def mask(index):
        result = ["+", 1, ["%", index, 2]]
        for weight in (2, 4, 8, 16):
            digit = ["%", ["/", index, weight], 2]
            result = ["*", result, ["+", 1, ["*", (1 << weight) - 1, digit]]]
        return result

    # Adding a multiple of 32 to the index changes each quotient by
    # an even number. Compare the product on every residue with 1 << bit.
    limit = 1 << 32
    for bit in range(32):
        product = 1
        for weight in (1, 2, 4, 8, 16):
            require(32 % (2 * weight) == 0, "non-periodic trace bit selector")
            product *= 1 + ((1 << weight) - 1) * (bit // weight % 2)
        m = 1 << bit
        require(product == m, "incorrect trace bit selector")
        # Given row = 2*m*q + m*b + r, 0 <= r < m, setting b to
        # one preserves q and r, even in the highest possible block.
        blocks, rem = divmod(limit, 2*m)
        require(rem == 0 and 2*m*(blocks-1) + m + (m-1) == limit-1, "incorrect trace bit partition")

    def checked(name, args, result, value, pre=None, writes=None):
        spec = next((f for f in functions if f["fn"] == name), None)
        require(spec and spec.get("unverified") is False and spec["uses"] == [] and
                spec.get("arithmetic") == "i64" and spec["inputs"] == args and spec["output"] == result
                and spec.get("requires") == pre
                and spec.get("updates") == writes and spec.get("ensures") == ["==", "result", value],
                name + ": incorrect membership contract")

    checked("callMask", [["bit", [0, 31]]], [1, 1 << 31], mask("bit"))
    flags, total = at("flags"), at("total")
    present = ["%", ["/", flags, "mask"], 2]
    valid = ["&&", ["&&", ["==", "rowId", ["+", total, 1]], ["==", "mask", mask(["-", "key", 1])]],
             ["||", ["==", present, 1], ["<=", flags, ["-", limit-1, "mask"]]]]
    writes = [[name, 0, ["?:", ["==", present, 0], value, at(name)]]
              for name, value in (("flags", ["+", flags, "mask"]), ("entry", "key"), ("total", "rowId"))]
    checked("traceCall", [["flags", [0, limit-1], [1]], ["mask", [1, 1 << 31]], ["total", [0, 1056], [1]],
                          ["entry", [0, 65535], [1]], ["key", [1, 65535]], ["rowId", [1, 1056]]],
            [0, 1], present, valid, writes)


def check_policy(procedures, functions, block):
    """Check the policy decisions and the order in which the CLI applies them."""
    from prove_runtime import require
    rule = contract_rule(functions, POLICY_RULES, "project policy")
    bit, path = [0, 1], [0, 65535]
    exempt = ["||", [">", "definition", "contractsEnd"], ["==", "optedOut", 1]]
    rule("strictViolation", [["definition", [1, 1408]], ["contractsEnd", [0, 1408]],
                             ["optedOut", bit], ["multiple", bit]], [0, 2],
         ["?:", exempt, 1, ["?:", ["==", "multiple", 1], 2, 0]], uses=["IsExempt"])

    strict = ["||", ["==", "locked", 1], ["==", "mode", 1]]
    opted_out = ["==", "optedOut", 1]
    violation = ["||", [">", "definition", "endId"], opted_out]
    contracted = ["&&", ["==", "mode", 2], ["<=", "definition", "endId"]]
    rule("admission", [["mode", [0, 2]], ["locked", bit], ["definition", [1, 1408]], ["endId", [0, 1408]],
                       ["optedOut", bit], ["multiple", bit]], [-1, 1],
         ["?:", strict, ["?:", violation, 0, ["?:", ["==", "multiple", 1], 1, -1]],
          ["?:", ["&&", contracted, opted_out], 0, -1]], uses=["StrictViolation"])

    def project(index, explicit):
        declared = at("declared", index)
        return ["?:", ["==", declared, explicit], 0, declared]

    policy = ["?:", ["==", "position", 0], project(0, "requested"), project(1, "requestedEffects")]
    rule("baselinePath", [["position", [0, 3]], ["previewing", bit], ["declared", path, [2]],
                          ["requested", path], ["requestedEffects", path]], path,
         ["?:", ["==", "position", 2], "requested", ["?:", ["==", "position", 3], "requestedEffects",
          ["?:", ["==", "previewing", 1], 0, policy]]])

    def do(name, *args):
        return ["do", call(name, *args)]

    def by_fault(body, intent):
        return ["?:", "fault", intent, body]

    failure = do("issue", by_fault(at("fnLine", "f"), at("intentLine", "s")),
                 by_fault(["text", "unverified-forbidden"], ["text", "unique-intent-required"]),
                 by_fault(at("fnName", "f"), at("intentName", "s")))
    fault = call("admission", "strict", at("projectPolicy"), "f", at("pureCount"), at("exempt", "f"), at("multiResult", "s"))
    require(block("enforce")[:2] == [["var", "f", 1], ["while", ["<=", "f", at("nf")], [
        ["var", "s", at("spec", "f")], ["var", "fault", fault], ["if", [">=", "fault", 0], [failure], []],
        ["set", "f", ["+", "f", 1]]]]], "enforce: wrong strict exemption gate")
    effects = ["%", "pos", 2]
    selection = call("baselinePath", "pos", "preview", ["slice", "projectPolicy", 1, 2], "lock", "accessLock")
    mismatch = ["?:", effects, ["text", "effect-mismatch"], ["text", "contract-mismatch"]]
    compare = [do("capture"), ["if", effects, [do("reportProcs", 3)], [do("contracts")]],
               ["if", ["!", call("matchFile", "path")], [do("issue", 1, mismatch, "path")], []]]
    require(block("enforce")[2:] == [
        ["var", "pos", 0], ["while", ["<", "pos", 4], [
            ["var", "path", selection], ["if", "path", compare, []], ["set", "pos", ["+", "pos", 1]]]],
        ["return", 0]], "enforce: wrong baseline comparison")

    args = ["strict", "lock", "accessLock", "preview"]
    main = block("main")
    preview = ["||", ["==", "command", ["text", "preview-contracts"]], ["==", "command", ["text", "preview-effects"]]]
    require([p["args"] for p in procedures if p["proc"] == "enforce"] == [args] and
            main[5:7] == [["var", "command", call("arg", 1)], ["var", "preview", preview]] and
            main[15:17] == [["var", "seq", call("loadProgram", call("arg", 2))],
                            do("enforce", ["!=", at("cliFlags"), 0], at("cliFlags", 2), at("cliFlags", 3), "preview")],
            "main: wrong policy arguments or order")
    entry = next(p["body"] for p in procedures if p["proc"] == "main")
    require(not any({"cacheCommit", "enforce", "loadProgram"} & set(s[0])
                    for s in graph_statements(entry[:15])), "main: premature policy or cache commit")


def check_reachability(procedures, functions, block, record):
    """Bind first-visit, first-use and exemption rules to the same traversal."""
    from prove_runtime import require
    specs = {f["fn"]: f for f in functions}
    bit, count = [0, 1], [0, 1408]
    first = ["==", at("seenCell"), 0]
    selected = ["&&", ["==", "selected", 1],
                ["||", [">", "definition", "contractsEnd"], ["==", "optedOut", 1]]]
    for name, args, out, pre, updates, result in (
        ("calledFunction", [["ownerSpec", count], ["bound", count], ["named", count]], count,
         ["||", ["==", "ownerSpec", 0], [">", "bound", 0]], None,
         ["?:", ["==", "ownerSpec", 0], "named", "bound"]),
        ("pushEffect", [["seenCell", bit, [1]], ["queueSlot", count, [1]],
                        ["tail", count], ["callee", [1, 1408]]], [1, 1408],
         ["&&", ["==", at("queueSlot"), 0], ["?:", first, ["<", "tail", 1408], [">", "tail", 0]]],
         [["seenCell", 0, 1], ["queueSlot", 0, ["?:", first, "callee", 0]]],
         ["?:", first, ["+", "tail", 1], "tail"]),
        ("isExempt", [["selected", bit], ["definition", [1, 1408]], ["contractsEnd", count],
                      ["optedOut", bit]], bit, None, None, ["?:", selected, 1, 0])):
        f = specs.get(name)
        require(f and f.get("unverified") is False and f.get("uses") == [] and
                f.get("arithmetic", "i32") == "i32" and f.get("inputs") == args and f.get("output") == out and
                f.get("requires") == pre and f.get("updates") == updates and
                f.get("ensures") == ["==", "result", result], name + ": incorrect reachability contract")

    def advance(v):
        return ["set", v, ["+", v, 1]]

    def enqueue(key, pos):
        return call("pushEffect", cell("reached", key), cell("pending", pos), pos, key)

    # The initial entry consumes one slot. Each subsequent push consumes
    # a slot iff previously unseen. The spare slot is valid at tail 1024.
    edge = at("edge", "d")
    mode = cell("listedMode", "b")
    builtin = [["var", "key", edge], ["var", "rowId", ["+", at("traceCalls"), 1]], record]
    other = [["var", "b", at("bufIndex", edge)],
             ["if", "b", [["do", call("mergeUse", mode, at("edgeMode", "d"))]], builtin]]
    callee = ["var", "g", call("calledFunction", "ruleId", at("impl", at("seen", "d")), at("fnIndex", edge))]
    scan = [callee,
            ["if", "g", [["set", "tail", enqueue("g", "tail")]], other], advance("d")]
    require(block("summarize") == [
        ["var", "head", 0], ["var", "tail", enqueue("entry", 0)],
        ["while", ["<", "head", "tail"], [
            ["var", "f", at("pending", "head")], advance("head"),
            ["var", "ruleId", at("spec", "f")],
            ["var", "d", at("uses", ["?:", "ruleId", "ruleId", "f"])],
            ["while", edge, scan]]], ["return", 0]], "summarize: wrong reachable dependency traversal")

    # A direct query and the reachability walk must resolve the same edge.
    describe = call("describe", ["?:", "g", at("fnName", "g"), edge], "g", ["?:", "g", 0, at("bufIndex", edge)])
    require(block("context")[12:14] == [
        ["var", "d", "list"], ["while", edge, [
            ["if", ["!=", "d", "list"], [["do", call("put", ["text", ","])]], []],
            callee, ["do", describe], advance("d")]]], "context: wrong dependency target")

    def exempt(i, active=1):
        return call("isExempt", active, i, at("pureCount"), at("exempt", i))

    def reject(test, i):
        return ["if", test, [["do", call("issue", at("fnLine", i), ["text", "unverified-forbidden"],
                                         at("fnName", i))]], []]

    start = ["do", call("summarize", "f")]
    buffers, builtins = ["<", "section", 2], ["==", "section", 2]
    count = call("reportSize", "section", at("nb"), at("traceCalls"), at("nf"))
    name = ["?:", buffers, at("bufName", "j"), ["?:", builtins, at("traceCalls", "j"), at("fnName", "j")]]
    selected = call("reportMember", "section", cell("listedMode", ["?:", buffers, "j", 0]),
                    at("reached", "j"), "j", at("pureCount"), at("exempt", "j"), at("multiResult", at("spec", "j")))
    prefix = call("accessPrefix", DECIMAL_DIGITS, "f", "section", at("pureCount"))
    label = call("reportLabel", name, "found", "section")
    rows = [["var", "selected", selected],
            ["if", "selected", [["stream", call("put", label)], ["set", "found", 1]], []], advance("j")]
    diagnostic = ["<", "f", 0]
    end = ["?:", diagnostic, ["text", "]}\n"], ["?:", "f", ["text", "]}"], ["text", "]"]]]
    require(block("showEffects") == [
        ["if", [">", "f", 0], [start], []], ["var", "section", ["?:", diagnostic, 4, 0]],
        ["while", ["<", "section", call("reportLimit", "f")], [
            ["stream", call("put", prefix)], ["var", "sizeOfList", count], ["var", "j", 1], ["var", "found", 0],
            ["while", ["<=", "j", "sizeOfList"], rows], advance("section")]],
        ["return", call("put", end)]], "showEffects: wrong reachable builtin or exemption list")
    check_policy(procedures, functions, block)
    outer = entry_preamble(block("emitModule"))
    require(outer[0][3][:4] == [
        reject([">", "f", at("pureCount")], "f"), start,
        ["while", ["<=", "i", at("pureCount")], [reject(exempt("i", at("reached", "i")), "i"), advance("i")]],
        ["do", call("moduleHeader", "f")]], "emitModule: wrong module exemption gate")

    # A single command owns the initially empty name set. The route check
    # requires disjoint branches with no additional traversal before commit.
    routes = {"context", "emitModule"}
    owners = {"main": set(), "context": {"main"}, "emitModule": {"main", "emitProcs"},
              "summarize": {"showEffects", "emitModule"}, "showEffects": {"effectRecord", "main"},
              "listedMode": {"effectRecord", "showEffects", "summarize"},
              "edgeMode": {"checkProcExpr", "bindBuffers", "effectRecord", "summarize"},
              "effectRecord": {"context", "reportProcs", "showSource", "showContract", "showBlock", "traceEmit"}, "reportProcs": {"main", "enforce"},
              "calledFunction": {"context", "summarize"},
              "pending": {"summarize"}, "reached": {"summarize", "showEffects", "emitModule"},
              "traceBits": {"summarize", "traceExpr", "traceEmit"},
              "traceDeclare": {"traceBindings"},
              "bodyStop": {"checkProcs", "traceBindings"},
              "strictViolation": set(), "admission": {"enforce"}, "baselinePath": {"enforce"},
              "enforce": {"main"}, "matchFile": {"enforce"}, "cliFlags": {"main"},
              "cacheCommit": {"main"}, "cacheOpen": {"main"},
              "traceRows": {"traceBindings", "traceDictionary", "localGraph", "traceExpr", "traceEmit", "traceBlock"},
              "traceFilter": {"traceDictionary", "localGraph", "traceEmit"},
              "traceRef": {"traceExpr"}, "traceMode": {"traceExpr", "traceDictionary"},
              "traceRefs": {"traceExpr", "traceDictionary", "traceEmit", "localGraph"},
              "traceDictionary": {"localGraph", "traceEmit"}, "takeAccess": {"traceDictionary"},
              "reportMember": {"showEffects"},
              "traceCalls": {"summarize", "showEffects", "traceExpr", "traceEmit", "localGraph"},
              "localGraph": {"main"}, "traceBlock": {"localGraph", "traceBlock"},
              "traceNodes": {"localGraph"},
              "traceEmit": {"traceBlock", "traceNodes"},
              "traceRoot": {"traceEmit"}, "traceExpr": {"traceEmit", "traceExpr", "traceBlock"}}
    for symbol, users in owners.items():
        require({p["proc"] for p in procedures if symbol in p["uses"]} == users,
                symbol + ": incompatible graph traversal")
    main = next(p for p in procedures if p["proc"] == "main")
    wrappers = next(p for p in procedures if p["proc"] == "emitProcs")
    require([stmt[1:] for stmt in graph_statements(wrappers["body"]) if "emitModule" in stmt[0]] ==
            [["do", call("emitModule", "g", mode)] for mode in (3, 4)], "emitProcs: incorrect wrapper modes")
    for stmt in graph_statements(main["body"]):
        for name in routes.intersection(stmt[0]):
            route = entry_route() if name == "emitModule" else call("context", "ownerId")
            require(stmt[1:] == ["set", "status", route], name + ": graph traversal may fall through")


def trace_reference(binding, mode):
    return ["do", call("traceRef", cell("traceRefs"), cell("traceRefs", ["+", at("traceRefs"), 1]),
                       cell("traceMode", binding), binding, mode, at("traceRows"))]


def check_trace_references(functions):
    # The largest raw site can reference every slot and every buffer.
    # Contracted code has no global buffers, even when writing a result.
    rule = contract_rule(functions, TRACE_REFERENCES, "reference")
    limit = max(64 + 512, 64 + 1, 8 + 32)
    count, mode, access = [0, limit], [1, 3], at("access")
    identifier, value = [1, LAST_BINDING], [0, LAST_BINDING]
    writable = ["&&", ["!=", "contractId", 0], ["!=", at("writes", "position"), 0]]
    rule("traceInputMode", [["contractId", [0, 1408]], ["writes", [0, 16], [8]],
                            ["position", [0, 7]], ["total", [1, 8]]],
         mode, ["?:", writable, 3, 1], ["<", "position", "total"])
    first = ["==", access, 0]
    merged = ["?:", ["||", first, ["==", access, "mode"]], "mode", 3]
    rule("traceRef", [["total", count, [1]], ["entry", value, [1]], ["access", [0, 3], [1]],
                      ["id", identifier], ["mode", mode], ["registered", identifier]], mode, merged,
         ["&&", ["<=", "id", "registered"], ["||", ["!=", access, 0], ["<", at("total"), limit]]],
         [["entry", 0, ["?:", first, "id", at("entry")]],
          ["total", 0, ["?:", first, ["+", at("total"), 1], at("total")]],
          ["access", 0, merged]], uses=["MergeUse"])
    state = ["?:", ["==", "accessMode", 0], access,
             ["?:", ["||", first, ["==", access, "accessMode"]], "accessMode", 3]]
    post = ["==", "result", state]
    for op in ("%", "/"):
        present = ["||", ["!=", [op, access, 2], 0], ["!=", [op, "accessMode", 2], 0]]
        post = ["&&", post, ["==", [op, "result", 2], ["?:", present, 1, 0]]]
    rule("mergeUse", [["access", [0, 3], [1]], ["accessMode", [0, 3]]], [0, 3],
         post, writes=["access", 0, state], full_post=True)

    reading, writing = (["==", "writing", n] for n in (0, 1))
    mode_cell = at("modeCell")
    bit = [0, 1]
    rule("takeAccess", [["modeCell", [0, 3], [1]], ["writing", [0, 2]]], bit,
         ["?:", reading, ["%", mode_cell, 2], ["?:", writing, ["/", mode_cell, 2], 0]],
         writes=["modeCell", 0, ["?:", reading, mode_cell, 0]])
    def section(i):
        return ["==", "section", i]

    direct, diagnostic = ["==", "entry", 0], ["==", "entry", -1]
    entry, part = ["entry", [-1, 1408]], ["section", [0, 5]]
    rule("reportLimit", [entry], [2, 6], ["?:", diagnostic, 6, ["?:", direct, 2, 4]])
    rule("reportSize", [part, ["buffers", [0, 512]], ["builtins", [0, 21]], ["definitions", [0, 1408]]],
         [0, 1408], ["?:", ["<", "section", 2], "buffers", ["?:", section(2), "builtins", "definitions"]])
    exempt = ["||", [">", "definition", "contractsEnd"], ["==", "optedOut", 1]]
    chosen = ["?:", exempt, ["?:", section(4), 1, ["?:", section(3), "active", 0]], ["?:", section(5), "multiple", 0]]
    rule("reportMember", [part, ["modeCell", [0, 3], [1]], ["active", bit], ["definition", [1, 1408]],
                          ["contractsEnd", [0, 1408]], ["optedOut", bit], ["multiple", bit]], bit,
         ["?:", section(0), ["%", mode_cell, 2], ["?:", section(1), ["/", mode_cell, 2], ["?:", section(2), 1, chosen]]],
         ["||", ["<", "section", 2], ["==", mode_cell, 0]],
         ["modeCell", 0, ["?:", section(1), 0, mode_cell]], uses=["TakeAccess", "StrictViolation"])
    label = ["?:", [">", "entry", 0], ["text", ',"reachableEffects":{"reads":['], ["text", '],"reads":[']]
    for i, name in enumerate(("writes", "builtins", "exemptions"), 1):
        label = ["?:", section(i), ["text", '],"' + name + '":['], label]
    header = ["+", ["+", ["text", '{"ok":true,"contracted":'], count_text("total")], ["text", ',"exemptions":[']]
    valid = ["?:", diagnostic, [">=", "section", 4], ["?:", direct, ["<", "section", 2], ["<", "section", 4]]]
    rule("accessPrefix", [["digits", ["string"]], entry, part, ["total", [0, 1408]]], ["string"],
         ["?:", section(5), ["text", ""], ["?:", section(4), header, label]],
         ["&&", ["==", "digits", DECIMAL_DIGITS], valid], width="i64")
    first = ["?:", section(5), ["text", '],"relations":["'], ["text", '"']]
    lead = ["?:", ["==", "found", 1], ["text", ',"'], first]
    rule("reportLabel", [["name", ["string"]], ["found", bit], part], ["string"],
         ["+", ["+", lead, "name"], ["text", '"']],
         ["&&", [">", ["#", "name"], 0], ["<=", ["#", "name"], 63]], uses=["ArgumentLabel"])
    rule("startTrace", [["bindingCount", value, [1]], ["siteCount", [0, LAST_SITE], [1]], ["printed", [0, 1], [1]],
                        ["references", count], ["callees", [0, 1056]]], [0, 0], 0,
         ["&&", ["==", "references", 0], ["==", "callees", 0]],
         [[key, 0, 0] for key in ("bindingCount", "siteCount", "printed")])


def check_binding_records(functions):
    """Check the field conventions independently of the generated project lock."""
    rule = contract_rule(functions, TRACE_RECORDS, "binding record", "i64")
    key, position = [1, 65535], [1, 129048577]
    category = ["category", [0, 4]]
    record = ["record", [524288, 67658620665855]]

    def fields(word):
        head = ["/", word, 65536]
        return ["/", head, 8], ["%", head, 8], ["%", word, 65536]

    location, tag, spelling = fields("word")
    for name, bounds, expr in (("tokenPosition", position, location), ("tokenText", [0, 65535], spelling),
                               ("tokenKind", [0, 7], tag)):
        rule(name, [["word", record[1]]], bounds, expr)

    def packed(line, kind, name):
        return ["+", ["*", ["+", ["*", line, 8], kind], 65536], name]

    answer = ["==", "result", packed("position", "category", "spelling")]
    for expr, expected in zip(fields("result"), ("position", "category", "spelling")):
        answer = ["&&", answer, ["==", expr, expected]]
    rule("encodeToken", [["position", position], category, ["spelling", [0, 65535]]], record[1], answer,
         uses=["TokenHeader", "PackToken", "TokenPosition", "TokenKind", "TokenText"], full_post=True)
    total, binding = [0, LAST_BINDING], [1, LAST_BINDING]
    new = ["+", at("total"), 1]
    any_id = ["==", "expected", 0]
    rule("traceDeclare", [["total", total, [1]], ["record", [0, record[1][1]], [1]], ["linkCell", total, [1]],
                          ["key", key], category, ["position", position], ["expected", total]], binding,
         ["&&", ["==", "result", new], ["||", any_id, ["==", "result", "expected"]]],
         ["&&", ["<", at("total"), LAST_BINDING], ["||", any_id, ["==", "expected", new]]],
         [["record", 0, packed("position", "category", "key")], ["linkCell", 0, new], ["total", 0, new]],
         uses=["EncodeToken"], full_post=True)
    label = ["text", "local"]
    for i, name in reversed(list(enumerate(("parameter", "result", "let", "buffer")))):
        label = ["?:", ["==", "category", i], ["text", name], label]
    rule("traceKind", [category], ["string"], label, width="i32")

    def kind(name):
        return ["==", "kind", ["text", name]]

    positive = [">", "operand", 0]
    node_id = ["<=", "operand", 8 + 32]
    root = ["?:", kind("set"), 2, ["?:", kind("updates"), 1, ["?:", kind("var"), -1,
            ["?:", ["||", kind("return"), kind("let")], -2, 0]]]]
    domain = ["?:", ["||", kind("set"), kind("updates")], positive,
              ["?:", kind("var"), ["&&", positive, ["<=", "operand", LAST_STATEMENT]],
               ["?:", kind("let"), ["&&", positive, node_id], ["?:", kind("return"), node_id, ["==", "operand", 0]]]]]
    rule("traceRoot", [["kind", ["string"]], ["operand", [0, 262143]]], [-2, 2], root, domain, width="i32")
    rule("traceMatch", [["selector", [0, 65535]], ["wildcard", key], record], [0, 1],
         ["?:", ["||", ["==", "selector", "wildcard"], ["==", "selector", ["%", "record", 65536]]], 1, 0], uses=["TokenText"])
    rule("traceSlot", [["slots", total, [64]], ["position", [0, 63]], ["binding", binding],
                       ["registered", binding], record, ["key", key], ["source", position]], binding, "binding",
         ["&&", ["<=", "binding", "registered"], ["==", "record", packed("source", 4, "key")]],
         ["slots", "position", "binding"])

    before = ["<", "cursorId", "total"]
    end = ["+", "rowTotal", 1]
    empty = ["==", "following", 0]
    boundary = ["?:", ["==", "cursorId", "total"], end, ["?:", empty, ["-", ["-", "cursorId"], 1], "following"]]
    progress = ["?:", [">", "result", 0], ["<=", "result", end],
                ["&&", [">", ["-", "result"], "cursorId"], ["<=", ["-", "result"], "total"]]]
    rule("bodyStop", [["cursorId", [1, 1408]], ["total", [1, 1408]], ["following", [0, 16383]],
                      ["rowTotal", [0, 16383]]], [-1408, 16384],
         ["&&", ["==", "result", boundary], progress],
         ["&&", ["&&", ["<=", "cursorId", "total"], ["<=", "following", "rowTotal"]], ["||", before, empty]],
         width="i32", full_post=True)


def declaration_scan(action, *, optional):
    """Each consumer must stop before the next nonempty body and skip empty definitions."""
    def test(condition):
        return ["&&", "i", condition] if optional else condition

    following = ["?:", ["<", ["-", "stop"], at("nf")], at("body", ["-", 1, "stop"]), 0]
    step = call("bodyStop", ["-", "stop"], at("nf"), following, at("stTop"))
    return [["var", "stop", ["-", "f"]],
            ["while", test(["<", "stop", 0]), [["set", "stop", step]]],
            ["while", test(["<", "i", "stop"]), [action, ["set", "i", ["+", "i", 1]]]]]


def check_trace_declarations(block):
    """Match source keys, locations and link destinations for all five categories."""
    from prove_runtime import require
    total = at("traceRows")
    arity = at("arity", "f")
    result = ["text", "result"]

    def declare(destination, key, category, line, expected=0):
        entry = call("traceDeclare", cell("traceRows"), cell("traceRows", ["+", total, 1]),
                     destination, key, category, line, expected)
        return ["set", "j", entry] if expected else ["do", entry]

    def advance(v):
        return ["set", v, ["+", v, 1]]

    slot = cell("traceSlots", "j")
    param = declare(slot, at("local", call("traceParameterCell", "f", "j", arity)), 0,
                    at("argLine", ["+", ["*", ["?:", "s", "s", "f"], 8], "j"]),
                    call("traceParameter", "j", arity))
    key = at("nodeName", "d")
    node = declare(slot, ["?:", "i", result, key], ["?:", ["||", "i", ["==", key, result]], 1, 2],
                   ["?:", "i", at("intentLine", "s"), at("nodeIdLine", "d")], ["+", "j", 1])
    row = ["var", "d", ["-", ["+", ["*", "f", 32], "j"], arity]]
    edge = at("edge", "list")
    shared = declare(cell("traceGlobal", "b"), edge, 3, at("bufLine", "b"))
    local = declare(cell("traceVar", "i"), at("variable", "i"), 4, at("varLine", "i"))
    reserve = ["if", ["==", at("action", "i"), ["text", "var"]], [local], []]
    require(block("traceBindings") == [
        ["var", "j", 0], ["while", ["<", "j", ["+", arity, ["?:", "s", at("nodeCount", "f"), 0]]], [
            ["if", ["<", "j", arity], [param], [row, node]]]],
        ["var", "list", ["?:", "s", 0, at("uses", "f")]], ["while", ["&&", "list", edge], [
            ["var", "b", at("bufIndex", edge)], ["if", "b", [shared], []], advance("list")]],
        *declaration_scan(reserve, optional=True), ["return", 0]], "traceBindings: incorrect declaration or slot")

    def match(idx):
        return call("traceMatch", "selector", ["text", "--locals"], at("traceRows", idx))

    def put(value):
        return ["do", call("put", ["text", value])]

    item = at("traceRows", "j")
    exempt = call("isExempt", 1, "f", at("pureCount"), at("exempt", "f"))
    header = call("traceHeader", at("fnName", "f"), "selector", exempt)
    fields = call("traceFields", call("tokenText", item), call("traceKind", call("tokenKind", item)))
    binding = [["if", [">", "j", 1], [put(",")], []], put('{"id":'), ["do", call("num", "j")],
               ["stream", call("put", fields)], ["do", call("showLocation", call("tokenPosition", item))],
               put("}"), advance("j")]
    missing = ["&&", ["!=", "selector", ["text", "--locals"]], [">", "pos", total]]
    dictionary = [["set", at("traceFilter"), "selector"],
                  ["while", ["&&", ["<=", "pos", total], ["!", match("pos")]], [advance("pos")]],
                  ["if", missing, [["do", call("issue", at("fnLine", "f"),
                     ["text", "unknown-variable"], "selector")]], []],
                  ["stream", call("put", header)], ["var", "j", 1],
                  ["while", ["<=", "j", total], binding], put('],"matches":[')]
    access = call("takeAccess", cell("traceMode", "id"), "selector")
    rows = [["var", "id", ["?:", "f", "pos", at("traceRefs", "pos")]], ["var", "selected", 0],
            ["if", "f", [["set", "selected", match("id")]], [["set", "selected", access]]],
            ["if", "selected", [["if", "printed", [put(",")], []],
             ["do", call("num", "id")], ["set", "printed", 1]], []], advance("pos")]
    require(block("traceDictionary") == [
        ["var", "pos", 1], ["if", "f", dictionary, []], ["var", "printed", 0],
        ["while", ["<=", "pos", ["?:", "f", total, at("traceRefs")]], rows],
        ["return", ["?:", "f", call("put", ["text", '],"sites":[']), 0]]],
        "traceDictionary: incorrect binding field or selection")


def check_trace_storage(procedures, functions):
    """Bind the checked one-cell operations to the correct tables and rows."""
    from prove_runtime import require
    bodies = {p["proc"]: p["body"] for p in procedures}
    check_trace_membership(functions)
    check_trace_references(functions)
    require(set(TRACE_PROCEDURES) <= bodies.keys(), "missing local graph procedure")
    readers = [f for f in functions if f["fn"] == "traceOperand"]
    require(len(readers) == 1 and not readers[0].get("updates") and not readers[0].get("unverified")
            and readers[0]["inputs"][0] == ["operands", [0, 262143], [8]], "traceOperand: expected read-only view")

    def block(name):
        return operations(bodies[name])

    require(block("localGraph")[5:] == [
        ["if", "s", [["do", call("traceNodes", "f", "s")]], []],
        ["do", call("traceBlock", "f", at("body", "f"), at("arity", "f"), ["!", "s"], 0, ["text", "body"])],
        ["return", call("put", ["text", "]}"])]], "localGraph: incorrect split or body order")
    require(block("localGraph")[:5] == [
        ["do", ["call", "startTrace", cell("traceRows"), "traceSite", "tracePrinted",
                at("traceRefs"), at("traceCalls")]],
        ["var", "s", ["?:", ["<=", "f", at("pureCount")], at("spec", "f"), 0]],
        ["do", ["call", "traceBindings", "f", "s", at("body", "f")]],
        ["do", ["call", "traceDictionary", "f", "name"]],
        ["set", at("traceFilter", 1), ["+", ["*", 2, ["!", "s"]], "links"]]],
        "localGraph: missing reset or wrong definition")

    def reserve(table, row, capacity, detail):
        return [["var", row, ["call", "nextIndex", at(table), capacity + 1]],
                ["if", ["!", row], [["do", ["call", "issue", *detail]]], []]]

    check_binding_records(functions)
    check_trace_declarations(block)
    decrement = ["set", "j", ["-", "j", 1]]
    # The next free row is always available, even for a duplicate at
    # the last possible site. Each distinct name is a function or builtin.
    require(1024 + len(BUILTINS) < 1056, "trace call list needs another candidate row")
    index = ["-", "key", 1]
    record = [["var", "key", at("val", "e")],
              *reserve("traceCalls", "rowId", 1056, [1, ["text", "limit"], ["text", "callees"]]),
              ["do", call("traceCall", cell("traceBits", ["/", index, 32]), call("callMask", ["%", index, 32]),
                          cell("traceCalls"), cell("traceCalls", "rowId"), "key", "rowId")]]
    check_reachability(procedures, functions, block, record[-1])

    # Visible sites clear their modes on the write pass. A filtered site must
    # clear the same binding IDs even though neither access list is printed.
    emit = block("traceEmit")
    wildcard = ["text", "--locals"]
    def matches(key):
        return call("traceMatch", "selector", wildcard, at("traceRows", key))
    advance = ["set", "j", ["+", "j", 1]]
    tag = lambda k: ["==", "k", ["text", k]]
    def when(test, *ops):
        return ["if", test, list(ops), []]

    def do(name, *args):
        return ["do", call(name, *args)]

    has_root = [">", "mode", 0]
    local = ["==", "mode", -1]

    def visit_root(pass_id):
        return when(has_root, do("traceExpr", "extra", "raw", "mode", pass_id))

    require(len(emit) == 18 and emit[:6] == [
        ["var", "raw", ["/", at("traceFilter", 1), 2]],
        ["var", "mode", call("traceRoot", "k", "extra")],
        ["var", "defines", ["?:", local, at("traceVar", "extra"), ["?:", ["==", "mode", -2], "extra", 0]]],
        visit_root(0),
        when("value", do("traceExpr", "value", "raw", 1, 0)),
        when("defines", do("traceExpr", 0, "defines", 2, 0))],
        "traceEmit: incorrect value or definition order")
    require(emit[6:11] == [
                ["var", "current", call("traceSiteId", "traceSite", "parent")],
                ["var", "selector", at("traceFilter")],
                ["var", "hit", ["?:", "subject", matches("subject"), ["==", "selector", wildcard]]],
                ["var", "j", at("traceRefs")], ["while", ["&&", "j", ["!", "hit"]],
                    [["set", "hit", matches(at("traceRefs", "j"))], decrement]]]
            and emit[11][:2] == ["if", "hit"] and emit[11][3] == [do("traceDictionary", 0, 2)]
            and emit[12:14] == [["set", "j", 1], ["while", ["<=", "j", at("traceCalls")], [
                when("hit", when([">", "j", 1], do("put", ["text", ","])), do("quote", at("traceCalls", "j"))),
                ["set", at("traceBits", ["/", ["-", at("traceCalls", "j"), 1], 32]), 0], advance]]]
            and emit[14][:2] == ["if", "hit"] and emit[14][3] == []
            and emit[15:] == [["set", at("traceRefs"), 0], ["set", at("traceCalls"), 0], ["return", "current"]]
            and sum(s[1] == "return" for s in graph_statements(bodies["traceEmit"])) == 1,
            "traceEmit: stale site state or invalid parent")

    # Check the wiring between the verified slot helpers and the raw
    # traversals. A set of dependency names cannot detect permuted arguments.
    def calls(owner, callee):
        def walk(node):
            if not isinstance(node, list):
                return
            if node[:2] == ["call", callee]:
                yield node[2:]
            for part in node:
                yield from walk(part)
        return list(walk(block(owner)))

    require(calls("reportProcs", "reportIndex") == [["i", "n", at("schedule", "i")]]
            and calls("reportProcs", "effectRecord") == [["f", 2]]
            and calls("context", "effectRecord") == [["f", 3]]
            and calls("traceEmit", "effectRecord") == [["list", 1]]
            and calls("effectRecord", "showEffects") == [[0], ["f"]],
            "incorrect direct or reachable effect request")
    visible = emit[11][2]
    require(visible[:3] == [
                ["do", call("put", ["?:", at("tracePrinted"), ["text", ',{"id":'], ["text", '{"id":']])],
                ["set", at("tracePrinted"), 1], ["do", call("num", "current")]]
            and visible[13:18] == [
                ["do", call("put", ["text", ',"reads":['])], ["do", call("traceDictionary", 0, 0)],
                ["do", call("put", ["text", '],"writes":['])], ["do", call("traceDictionary", 0, 1)],
                ["do", call("put", ["text", '],"targets":['])]]
            and visible[18] == ["if", "subject", [["do", call("num", "subject")]], []]
            and calls("traceEmit", "traceDictionary") == [[0, 0], [0, 1], [0, 2]],
            "traceEmit: wrong access projection or order")
    check_command_routes(block("main"))
    expr = block("traceExpr")
    limit = ["<", "j", "operands"]
    access = call("traceInputMode", "calleeSpec", ["slice", "updateCount", ["*", "calleeSpec", 8], 8], "j", "operands")
    reference = ["!", "e"]
    for form in ("id", "at", "slice", "span"):
        reference = ["||", reference, tag(form)]
    resolved = ["?:", ["&&", "raw", "g"], at("traceGlobal", "g"), at("traceSlots", at("slot", "e"))]
    require(expr[:6] == [["var", "k", at("op", "e")], ["var", "g", at("target", "e")], ["var", "binding", 0],
                when(reference, ["set", "binding", ["?:", "e", resolved, "raw"]],
                     when(["!", "pass"], trace_reference("binding", "mode"))),
                ["var", "calleeSpec", 0], when(tag("call"), ["set", "calleeSpec", at("spec", "g")],
                                              when(["!", "pass"], *record))],
            "traceExpr: wrong binding or callee")
    require(expr[6:10] == [["var", "operands", at("count", "e")], ["var", "j", 0], ["while", limit, [
                do("traceExpr", trace_operand(total="operands"), "raw", ["?:", "calleeSpec", access, 1], "pass"),
                ["if", "pass", [["set", "pass", 2]], []], advance]],
                ["if", ["!", "pass"], [["return", 0]], []]]
            and expr[18:20] == [["set", "j", 0], ["while", limit, [
                ["if", "j", [["do", call("put", ["text", ","])]], []],
                ["do", call("num", trace_operand(total="operands"))], advance]]],
            "traceExpr: wrong operand order or mode")
    require(expr[22] == when(tag("num"), do("put", ["text", ',"value":']), do("showExpr", "e", 1))
            and calls("traceExpr", "showExpr") == [["e", 1]], "traceExpr: incorrect numeric graph value")
    params = expr[24][2]
    read, write, both = (["text", mode] for mode in ("read", "write", "readwrite"))
    require(expr[21][1] == "binding" and expr[21][2][1] == ["do", call("num", "binding")]
            and expr[21][2][3] == ["do", call("quote", ["?:", ["==", "mode", 1], read,
                                                       ["?:", ["==", "mode", 2], write, both]])]
            and expr[24][1] == tag("call") and params[1] == ["do", call("quote", at("val", "e"))]
            and params[2] == do("put", ["?:", "g", ["text", ',"builtin":false,"parameters":['],
                                                 ["text", ',"builtin":true,"parameters":[']])
            and params[3] == ["set", "j", 0] and params[4][:2] == ["while", ["&&", "g", limit]]
            and params[4][2][2] == ["do", call("num", call("traceParameter", "j", at("arity", "g")))]
            and params[4][2][4:6] == [
                ["do", call("quote", at("local", call("traceParameterCell", "g", "j", at("arity", "g"))))],
                ["var", "inputMode", access]]
            and params[4][2][7] == ["do", call("quote", ["?:", ["==", "inputMode", 3], both, read])]
            and params[4][2][-1] == advance,
            "traceExpr: incorrect argument mapping")

    links = emit[14][2][1]
    # A dynamic length precedes every other access on a declaration;
    # traceBlock supplies it, the first traceRef writes row 1, and neither
    # takeAccess nor filtering may clear that row before this projection.
    length = ["?:", ["&&", local, at("lengthName", "extra")], at("traceRefs", 1), 0]
    destination = ["?:", ["==", "mode", 2], "extra", 0]
    index = ["?:", ["==", "mode", 1], "extra", 0]
    fields = [do("put", ["text", ',"links":{"value":']), do("num", "value")]
    for name, item in (("destination", destination), ("index", index), ("length", "length"), ("defines", "defines")):
        fields.extend([do("put", ["text", ',"' + name + '":']), do("num", item)])
    require(links == when(["%", at("traceFilter", 1), 2], ["var", "length", length],
                          *fields, do("put", ["text", ',"nodes":[']), visit_root(1),
                          when("value", do("traceExpr", "value", "raw", 1, ["?:", has_root, 2, 1])),
                          do("put", ["text", "]}"]))
            and len(calls("traceEmit", "traceExpr")) == 5, "traceEmit: incorrect expression roots")

    # A declaration becomes visible only after its initializer. An operand
    # with no expression node uses its binding ID on pass zero.
    declaration = at("traceVar", "i")
    lhs, rhs = at("lhs", "i"), at("rhs", "i")
    proof = ["text", "proof"]
    scoped = ["?:", ["||", tag("seal"), tag("release")], at("traceSlots", at("slot", rhs)), 0]
    extra = ["?:", tag("var"), "i", ["?:", ["&&", tag("return"), ["!", "raw"]], ["+", at("arity", "f"), 1], lhs]]
    def annotation(name, prefix):
        return do("traceEmit", ["text", name], at(prefix + "Line", "i"), at(prefix + "Deps", "i"),
                  "site", proof, 0, at(prefix + "Expr", "i"), 0)

    def branch(row, arm):
        child = at(row, "i")
        return when(child, do("traceBlock", "f", child, "n", "raw", "site", arm))

    split = at("split", "f")
    require(block("traceBlock") == [
        ["while", "i", [
            ["var", "k", at("action", "i")],
            when(at("lengthName", "i"), do("traceExpr", 0, at("traceSlots", at("lengthSlot", "i")), 1, 0)),
            ["var", "subject", scoped], ["var", "extra", extra],
            ["var", "site", call("traceEmit", "k", at("stLine", "i"), at("deps", "i"), "parent", "arm",
                                 "subject", ["?:", "subject", 0, rhs], "extra")],
            when(tag("var"), do("traceSlot", "traceSlots", "n", declaration, at("traceRows"),
                                at("traceRows", declaration), at("variable", "i"), at("varLine", "i")),
                 ["set", "n", ["+", "n", 1]]),
            when(at("invExpr", "i"), annotation("invariant", "inv"), annotation("decreases", "rank")),
            branch("yes", ["?:", tag("while"), ["text", "body"], ["text", "then"]]), branch("no", ["text", "else"]),
            ["set", "i", at("after", "i")]]],
        when(["&&", ["!", "parent"], split], ["var", "idx", at("splitSlot", "f")],
             when(["<", "idx", 0], do("issue", at("splitLine", "f"), ["text", "unknown-value"], split)),
             do("traceExpr", 0, at("traceSlots", "idx"), 1, 0),
             do("traceEmit", ["text", "split"], at("splitLine", "f"), 0, 0, proof, 0, 0, 0)),
        ["return", 0]], "traceBlock: incorrect reference, scope or split order")

    # Only procedures may update arrays, so k is still zero at the first
    # dataflow node. Check both the prerequisite and the ordered site walk.
    # traceDeclare installs parameters followed by nodes, even when the
    # scheduled order differs. Their IDs are positions plus one.
    target = call("traceParameter", ["-", at("updateParam", "u"), ["*", "s", 8]], at("arity", "f"))
    dest = ["+", call("dataSlot", 0, at("arity", "f"), "f", "d", at("nodeCount", "f")), 1]
    contract = ["text", "contract"]
    step = ["set", "k", ["+", "k", 1]]
    result = ["?:", at("multiResult", "s"), ["text", "allows"], ["text", "ensures"]]
    kind = ["?:", ["==", at("nodeName", "d"), ["text", "result"]], ["text", "return"], ["text", "let"]]
    require(block("bindUpdate")[0] == when(["&&", at("updateSize", "s"), ["!", at("body", "f")]],
            do("issue", at("intentLine", "s"), ["text", "update-context"], at("intentName", "s")))
            and block("traceNodes") == [
        when(at("pre", "s"), do("traceEmit", ["text", "requires"], at("preLine", "s"), 0, 0, contract, 0, at("pre", "s"), 0)),
        ["var", "k", 0], ["while", ["<", "k", at("updateSize", "s")], [
            ["var", "u", ["+", ["*", "s", 16], "k"]],
            do("traceEmit", ["text", "updates"], at("updateLine", "u"), 0, 0, contract, target,
               at("updateValue", "u"), at("updateIndex", "u")), step]],
        do("traceEmit", result, at("postLine", "s"), 0, 0, contract, 0, at("post", "s"), 0),
        ["while", ["&&", ["!", at("body", "f")], ["<", "k", at("nodeCount", "f")]], [
            ["var", "d", at("order", ["+", ["*", "f", 32], "k"])],
            do("traceEmit", kind, at("nodeLine", "d"), at("nodeDeps", "d"), 0, ["text", "body"], 0, at("nodeExpr", "d"), dest), step]],
        ["return", 0]], "traceNodes: incorrect update or node order")


def check_product_evidence(procedures, functions):
    """Bind the integer certificate to checked contracts and their concrete operands."""
    from prove_runtime import MIN, MAX, require
    from prove_products import LIMIT, PEAK, prove_products
    prove_products()
    specs = {f["fn"]: f for f in functions}
    bodies = {p["proc"]: operations(p["body"]) for p in procedures if p["proc"] in PRODUCT_PROCEDURES}
    require(bodies.keys() == set(PRODUCT_PROCEDURES), "missing product procedure")

    def contract(name, inputs, output, answer, pre=None, updates=None, extra=None):
        f = specs.get(name)
        condition = ["==", "result", answer]
        if extra is not None:
            condition = ["&&", condition, extra]
        require(f and f.get("unverified") is False and f["inputs"] == inputs and f["output"] == output
                and f.get("requires") == pre and f.get("updates") == updates and f.get("ensures") == condition,
                name + ": incorrect product contract")

    def magnitude(op):
        x = [op, "first", "second"]
        return ["?:", ["<", x, 0], ["-", x], x]

    axis = [str(-(1 << 54)), str(1 << 54)]
    span = [0, str(1 << 55)]
    direction, peak = ["side", [-1, 1]], [-1, str(PEAK)]
    full = [str(MIN), str(MAX)]
    contract("productSpan", [["first", axis], ["second", axis], direction], span,
             ["?:", ["<", "side", 0], magnitude("-"), magnitude("+")], ["!=", "side", 0])
    contract("productPeak", [["m", span]], peak,
             ["?:", [">", "m", LIMIT], -1, ["*", ["/", "m", 2], ["/", ["+", "m", 1], 2]]])
    def hull_end(i, op):
        def pick(a, b):
            return ["?:", [op, a, b], a, b]
        return ["ends", i, pick(pick("a", "b"), pick("c", "d"))]

    contract("hull", [["ends", full, [2]], *[[k, full] for k in "abcd"]], [0, 0], 0,
             updates=[hull_end(0, "<="), hull_end(1, ">=")])
    contract("narrow", [["left", full, [1]], ["right", full, [1]], ["minimum", full], ["maximum", full]],
             [0, 0], 0, updates=[
                 ["left", 0, ["?:", ["<", at("left"), "minimum"], "minimum", at("left")]],
                 ["right", 0, ["?:", [">", at("right"), "maximum"], "maximum", at("right")]]])

    positive = ["&&", ["&&", [">", "dLo", 0], [">=", "mLo", 0]],
                ["||", ["<=", "mHi", "dLo"], ["<=", "side", 0]]]
    negative = ["&&", ["&&", ["<", "dHi", 0], ["<=", "mHi", 0]],
                ["||", [">=", "mLo", "dHi"], ["&&", [">=", "side", 0], ["<=", "side", 2]]]]
    contract("partialProduct", [["source", [33, 32767]], ["dLo", full], ["dHi", full],
                                ["mLo", full], ["mHi", full], ["side", [-2, 3]]],
             [0, 32767], ["?:", ["||", positive, negative], "source", 0])

    limits = ["limits", full, [5]]
    def sum_outcome(k, status, x="x", y="y"):
        # x + k*y is representable unless it crosses the appropriate
        # extreme. Check the two directions without evaluating -MIN.
        result = at("safe") if status else ["+" if k == 1 else "-", x, y]
        for sign in (-1, 1):
            side = k*sign
            limit = str(MAX if side > 0 else MIN)
            overflow = ["&&", [">" if sign > 0 else "<", y, 0],
                        [">" if side > 0 else "<", x, ["-" if k == 1 else "+", limit, y]]]
            ok = ["==", ["*", "side", "certified"], side]
            result = ["?:", overflow, ["?:", ok, at("safe"), 0] if status else limit, result]
        return result

    def by_sign(status):
        return ["?:", [">", "k", 0], sum_outcome(1, status), sum_outcome(-1, status)]

    bit = [0, 1]
    # A sum of nonnegative integers is zero only when both terms vanish.
    absent = ["==", ["+", "first", ["*", "mode", "mode"]], 0]
    left = ["&&", ["&&", ["==", "leftOpaque", 1], ["==", "bl", 0]], ["==", "bh", 0]]
    can_reuse = [">", ["*", ["+", "mode", 1], "rightOpaque"], 0]
    right = ["&&", ["&&", can_reuse, ["==", "al", 0]], ["==", "ah", 0]]
    affine = ["*", ["-", 1, "leftOpaque"], ["-", 1, "rightOpaque"]]
    contract("sumShape", [["mode", [-1, 1]], ["first", [0, 32767]], ["leftOpaque", bit], ["rightOpaque", bit],
                          ["al", full], ["ah", full], ["bl", full], ["bh", full]], [0, 3],
             ["?:", absent, 3, ["?:", left, 2, ["?:", right, 3, affine]]])
    contract("sumEnd", [["safe", bit, [1]], ["x", full], ["y", full], ["k", [-1, 1]], direction,
                        ["certified", bit]], full, by_sign(False),
             ["==", ["+", ["*", "k", "k"], ["*", "side", "side"]], 2], updates=["safe", 0, by_sign(True)])

    def inverse_pair(k, lo, hi):
        return ["?:", ["==", "highEnd", 0], sum_outcome(k, False, *lo), sum_outcome(k, False, *hi)]

    modes = 4
    for value, op in reversed(list(enumerate("+-*#"))):
        modes = ["?:", ["==", "kind", ["text", op]], value, modes]
    contract("inverseMode", [["kind", ["string"]]], [0, 4], modes)
    # For a fixed nonzero factor p, truncating division by p is monotone
    # and exact at every reachable product. Reverse the endpoints for p < 0.
    low = ["==", "highEnd", 0]
    negative = ["?:", low, "totalHi", "totalLo"]
    endpoint = ["?:", [">", "peerLo", 0], ["?:", low, "totalLo", "totalHi"], negative]
    unknown = ["||", ["!=", "peerLo", "peerHi"], ["==", "peerLo", 0]]
    overflow = ["&&", ["==", "peerLo", -1], ["==", negative, str(MIN)]]
    quotient = ["?:", unknown, ["?:", low, str(MIN), str(MAX)],
                ["?:", overflow, str(MAX), ["/", endpoint, "peerLo"]]]
    product = ["||", ["==", "mode", 2], ["==", "mode", -2]]
    contract("inverseEnd", [[key, full] for key in ("totalLo", "totalHi", "peerLo", "peerHi")] +
             [["mode", [-2, 2]], ["highEnd", bit]], full,
             ["?:", product, quotient,
              ["?:", ["==", "mode", 1], inverse_pair(1, ("totalLo", "peerLo"), ("totalHi", "peerHi")),
               ["?:", ["==", "mode", -1], inverse_pair(-1, ("peerLo", "totalHi"), ("peerHi", "totalLo")),
                inverse_pair(-1, ("totalLo", "peerHi"), ("totalHi", "peerLo"))]]])
    require(specs["inverseEnd"].get("uses") == ["SumEnd", "TrialPart"] and
            specs["inverseEnd"].get("arithmetic") == "i64", "inverseEnd: wrong arithmetic or dependencies")

    # Side zero is also the exact interval intersection used for the
    # two inverse updates. Tie all five directions to ApplyOrder.
    def order_update(which, peer, sign, limit):
        prior = at(which)
        stronger, ignored = (">", "<") if sign > 0 else ("<", ">")
        moved = ["+", peer, "side"]
        matches = ["==", "side", sign]
        def pick(v):
            return ["?:", [stronger, v, prior], v, prior]
        skip = ["||", [ignored, "side", 0], ["&&", matches, ["==", peer, limit]]]
        valid = ["&&", ["!=", "side", -sign], ["||", ["!=", "side", sign], ["!=", peer, limit]]]
        inclusive = ["==", "side", sign * 2]
        update = [which, 0, ["?:", inclusive, pick(peer), ["?:", skip, prior, pick(moved)]]]
        return update, inclusive, ["?:", [stronger, peer, prior], 1, 0], ["&&", valid, [stronger, moved, prior]]

    low_update, ge, raise_low, moved_low = order_update("bottom", "lowPeer", 1, str(MAX))
    high_update, le, lower_high, moved_high = order_update("ceiling", "highPeer", -1, str(MIN))
    contract("applyOrder", [["bottom", full, [1]], ["ceiling", full, [1]], ["lowPeer", full],
                            ["highPeer", full], ["side", [-2, 2]]], bit,
             ["?:", ge, raise_low, ["?:", le, lower_high, ["?:", ["||", moved_low, moved_high], 1, 0]]],
             updates=[low_update, high_update])

    ranges = ("total", "left", "right")
    empty = [[">", v+"Lo", v+"Hi"] for v in ranges]
    conflict = ["||", ["||", empty[0], empty[1]], empty[2]]
    moving = ["||", ["==", "firstMove", 1], ["==", "secondMove", 1]]
    contract("projectionState", [[v+suffix, full] for v in ranges for suffix in ("Lo", "Hi")] +
             [["firstMove", bit], ["secondMove", bit]], [-1, 1],
             ["?:", conflict, -1, ["?:", moving, 1, 0]])
    base = at("baseCell")
    radius = [0, str(MAX)]
    contract("quotientStart", [["whole", full], ["limit", radius]], full,
             ["?:", [">", "whole", 0], "whole",
              ["?:", ["<", "whole", ["+", str(MIN), "limit"]], str(MIN), ["-", "whole", "limit"]]])
    contract("residueDistance", [["gap", full], ["limit", radius]], [str(-MAX), str(MAX)],
             ["?:", [">=", "gap", 0], "gap", ["+", ["+", "limit", "gap"], 1]])
    invalid = ["||", ["<", "point", "lowerEnd"], [">", "point", "upperEnd"]]
    contract("setTrial", [["baseCell", full, [1]], ["shiftCell", [0, str(1 << 54)], [1]],
                          ["lowerEnd", full], ["upperEnd", full], ["point", full], ["prior", bit]], bit,
             ["?:", ["&&", [">=", "point", "lowerEnd"], ["<=", "point", "upperEnd"]], 1, "prior"],
             updates=[["baseCell", 0, ["?:", invalid, base, "point"]],
                      ["shiftCell", 0, ["?:", invalid, at("shiftCell"), 0]]])
    contract("alignTrial", [["baseCell", full, [1]], ["ceiling", full], ["candidate", full], ["prior", bit]],
             bit, ["?:", [">", "candidate", base], 1, "prior"], ["<", base, "ceiling"],
             updates=["baseCell", 0, ["?:", ["<", "candidate", base], base,
                                      ["?:", [">", "candidate", "ceiling"], "ceiling", "candidate"]]])

    diff = ["-", "pos", "terms"]
    index = ["+", 1, ["/", diff, 2]]
    first = at("firstRows", index)
    even = ["==", ["%", diff, 2], 0]
    def live_row(value):
        return ["&&", [">=", value, 0], ["<=", value, 32767]]

    first_only = ["||", ["==", first, 0], even]
    second = at("secondRows", index)
    value = at("values", "pos")
    active = ["<", "pos", ["+", "terms", ["*", 2, "orders"]]]
    in_terms = ["<", "pos", "terms"]
    checked = ["?:", in_terms, live_row(value), ["&&", live_row(first), ["||", first_only, live_row(second)]]]
    contract("boundRow", [["values", full, [96]], ["firstRows", full, [97]], ["secondRows", full, [97]],
                          ["terms", [0, 96]], ["orders", [0, 96]], ["pos", [0, 287]]], [0, 32767],
             ["?:", in_terms, value, ["?:", first_only, first, second]], ["&&", active, checked])

    aligned = ["==", "rightB", 1]
    flags = [[key, bit] for key in ("rightB", "rightA", "leftB", "leftA")]
    contract("hasBound", [["k", [-1, 1]], ["head", [0, 255]], *flags], [-1, 3],
             ["?:", ["==", "k", 1],
              ["?:", ["!=", "head", 45], 0, ["?:", aligned, 2, ["?:", ["==", "rightA", 1], 3, 0]]],
              ["?:", ["==", "head", 43], ["?:", aligned, 2, ["?:", ["==", "leftB", 1], 1, 0]],
               ["?:", ["&&", ["==", "head", 45], ["==", "leftA", 1]], -1, 0]]],
             ["!=", "k", 0])

    def pick(limit, operand):
        return ["?:", ["==", "selectBound", 1], limit, operand]

    live = [33, 32767]
    contract("offsetRow", [["rule", [-1, 3]], ["selectBound", bit], *[[name, live] for name in "abuv"]], live,
             ["?:", ["==", "rule", -1], pick("v", "b"), ["?:", ["==", "rule", 1], pick("v", "a"),
              ["?:", ["==", "rule", 2], pick("u", "a"), pick("u", "b")]]], ["!=", "rule", 0])

    def order_is(value):
        return ["==", "cmp", value]

    def initial_bound(sign, limit):
        return ["?:", order_is(sign), sign, ["?:", ["||", order_is(2*sign), order_is(0)], 0, str(limit)]]

    contract("beginSum", [limits, ["cmp", [-2, 3]]], [0, 0], 0, updates=[
        ["limits", 0, initial_bound(1, MIN)], ["limits", 1, initial_bound(-1, MAX)], ["limits", 2, 1],
        ["limits", 3, ["?:", ["||", ["||", order_is(0), order_is(1)], order_is(2)], 1, 0]],
        ["limits", 4, ["?:", ["<=", "cmp", 0], 1, 0]]])

    partial = ["==", "covered", 2]
    below = ["&&", ["==", "covered", -1], [">=", "bound", 0]]
    above = ["&&", ["==", "covered", 1], [">=", "bound", 0]]
    contract("beginProduct", [limits, ["covered", [-1, 2]], ["bound", peak], ["lowX", full], ["highX", full]],
             [0, 0], 0, updates=[
                 ["limits", 0, ["?:", partial, ["?:", ["<", "lowX", 0], "lowX", 0],
                                ["?:", below, ["-", "bound"], str(MIN)]]],
                 ["limits", 1, ["?:", partial, ["?:", [">", "highX", 0], "highX", 0],
                                ["?:", above, "bound", str(MAX)]]],
                 ["limits", 2, 1], ["limits", 3, ["?:", ["||", partial, below], 1, 0]],
                 ["limits", 4, ["?:", ["||", partial, above], 1, 0]]])
    contract("productSense", [["left", full], ["right", full], direction], [-1, 1],
             ["?:", [">", "left", 0], "side", ["?:", ["<", "right", 0], ["-", "side"], 0]])
    contract("guardDirection", [["sense", [-1, 1]], ["cmp", [-2, 3]]], [-2, 3],
             ["?:", ["||", ["==", "sense", 0], ["==", "cmp", 3]], 3,
              ["?:", ["<", "sense", 0], ["-", "cmp"], "cmp"]])

    pos = ["&&", [">", "dLo", 0], [">", "dHi", 0]]
    neg = ["&&", ["<", "dHi", 0], ["<", "dLo", 0]]
    contract("productRadius", [["dLo", full], ["dHi", full]], [0, str(MAX)],
             ["?:", pos, ["-", "dHi", 1], ["?:", neg, ["-", ["+", "dLo", 1]], 0]])

    def fence(upper):
        i, better, toward = (1, "<", ">=") if upper else (0, ">", "<=")
        old = at("limits", i)
        strict, limit, move = (-1, str(MIN), "-") if upper else (1, str(MAX), "+")
        skip = [">", "way", 0] if upper else ["||", ["<", "way", 0], ["==", "way", 3]]
        use = ["<=", "way", 0] if upper else ["&&", [">=", "way", 0], ["<=", "way", 2]]
        radius = ["-", "radius"] if upper else "radius"
        rounded = ["?:", [toward, "n", 0], "n", ["?:", [toward, "n", radius], 0,
                    ["+" if upper else "-", "n", "radius"]]]
        adjusted = ["?:", ["==", "way", strict],
                    ["?:", ["==", "n", limit], "n", [move, "n", 1]], rounded]
        return [["limits", i, ["?:", skip, old, ["?:", [better, adjusted, old], adjusted, old]]],
                ["limits", i+3, ["?:", use, 1, at("limits", i+3)]]]

    params = [limits, ["n", full], ["radius", [0, str(MAX)]], ["way", [-2, 3]]]
    contract("mergeLower", params, [0, 0], 0, updates=fence(False))
    contract("mergeUpper", params, [0, 0], 0, updates=fence(True))

    def corner(status):
        # For positive x select MAX/y or MIN/x. A negative x reverses
        # the comparison at the negative/negative corner.
        def branch(name, divisor, positive, comparison):
            end = str(MAX if positive else MIN)
            fits = [comparison, name, ["/", end, divisor]]
            if not status:
                return ["?:", fits, ["*", "x", "y"], end]
            valid = ["==", at("safe", 2 if positive else 1), 1]
            return ["?:", ["||", fits, valid], at("safe"), 0]
        return ["?:", ["==", "x", 0], at("safe") if status else 0, ["?:", [">", "x", 0],
                ["?:", [">", "y", 0], branch("x", "y", True, "<="), branch("y", "x", False, ">=")],
                ["?:", [">", "y", 0], branch("x", "y", False, ">="), branch("y", "x", True, ">=")]]]

    contract("productEnd", [["safe", [0, 1], [3]], ["x", full], ["y", full]], full,
             corner(False), updates=["safe", 0, corner(True)])

    def absolute(value):
        return ["?:", ["<", value, 0], ["-", value], value]

    cap = ["/", axis[1], absolute("scale")]
    contract("scaleLimit", [["scale", full], ["base", axis]], [-1, axis[1]],
             ["?:", ["||", ["==", "scale", 0], ["==", "scale", str(MIN)]], -1,
              ["?:", [">", absolute("base"), cap], -1, cap]])

    def interval_for(condition, lo, hi):
        return ["&&", ["&&", [condition, "scale", 0], [">=", "lowLimit", ["/", lo, "scale"]]],
                ["<=", "highLimit", ["/", hi, "scale"]]]

    scaled = ["*", "value", "scale"]
    valid = ["&&", [">=", "value", "lowLimit"], ["<=", "value", "highLimit"]]
    outside = ["||", ["<", "value", "lowLimit"], [">", "value", "highLimit"]]
    fit = ["&&", [">=", scaled, axis[0]], ["<=", scaled, axis[1]]]
    contract("scaleCoordinate", [["dest", full, [1]], ["value", full], ["scale", full],
                                 ["lowLimit", [axis[0], 0]], ["highLimit", [0, axis[1]]]], [0, 1],
             ["?:", valid, 1, 0], pre=["||", ["||", ["==", "scale", 0], interval_for(">", *axis)],
                                      interval_for("<", *axis[::-1])],
             updates=["dest", 0, ["?:", outside, at("dest"), scaled]],
             extra=["||", ["==", "result", 0], fit])

    contract("productMode", [["partial", [0, 32767]], *[[n, full] for n in ("lowA", "highA", "lowB", "highB")],
                             ["unknownA", [0, 1]], ["unknownB", [0, 1]]], [-1, 1],
             ["?:", ["||", ["!=", "unknownA", 0], ["!=", "unknownB", 0]], 0,
              ["?:", ["==", "lowB", "highB"], 1,
               ["?:", ["&&", ["==", "partial", 0], ["!=", "lowA", "highA"]], -1, 0]]])

    # The two distances x-cap and -x-cap are in [-2M,M]. Each positive
    # distance contributes one, so even opposite overflow signs cannot cancel.
    def excess(x):
        return ["/", ["+", str(1 << 55), x], str((1 << 55) + 1)]

    contract("positiveExcess", [["x", [str(-(1 << 55)), axis[1]]]], [0, 1], excess("x"))
    total = None
    for i in range(8):
        term = at("terms", i)
        pair = ["+", excess(["-", term, "cap"]), excess(["-", ["-", term], "cap"])]
        total = pair if total is None else ["+", total, pair]
    contract("scaleExcess", [["terms", axis, [8]], ["cap", [0, axis[1]]]], [0, 16], total)

    within = ["||", interval_for(">", *axis), interval_for("<", *axis[::-1])]
    for i in range(4):
        within = ["&&", ["&&", within, [">=", at("src", i), "lowLimit"]], ["<=", at("src", i), "highLimit"]]
    contract("scaleTerms", [["dest", full, [4]], ["src", axis, [4]], ["scale", full],
                            ["lowLimit", [axis[0], 0]], ["highLimit", [0, axis[1]]]], [0, 0], 0,
             pre=within, updates=[["dest", i, ["*", at("src", i), "scale"]] for i in range(4)])

    def stop(condition, value):
        return ["if", condition, [["return", value]], []]

    require({p["proc"] for p in procedures if "sumLimits" in p["uses"]} == {"add", "offsetEvidence"},
            "unexpected sum scratch access")
    add = [">", "k", 0]
    sub = ["<", "k", 0]
    terms, orders = at("termCount"), at("orderCount")
    active = ["||", ["||", "wanted", at("opaque", "a")], at("opaque", "b")]
    size = ["?:", ["&&", active, orders], ["+", terms, ["*", 2, orders]], 0]

    def sum_corner(name, side, left, right):
        y = ["?:", add, at(left, "b"), at(right, "b")]
        end = call("sumEnd", cell("sumLimits", 2), at(left, "a"), y, "k", side, at("sumLimits", 3 if side < 0 else 4))
        return ["var", name, end]

    def vector(row):
        return ["slice", "delta", ["*", row, 16], 16]

    head = at("formKind", "root")
    key = call("hasBound", "k", call("byte", head, 0),
               *(value_comparison(x, y) for x in ("w", "u") for y in ("b", "a")))
    rows = ["a", "b", "u", "w"]
    combine = [
        ["do", call("mergeLower", "sumLimits", at("lo", "n"), 0, "way")],
        ["do", call("mergeUpper", "sumLimits", at("hi", "n"), 0, "way")]]
    query = [
        ["var", "way", call("guardDirection", call("sign", "rule"),
                            call("knownOrder", call("offsetRow", "rule", 0, *rows), "term", 0))],
        ["if", "wanted", [["set", "best", call("mergeRange", "best", "way", 0)],
                          stop(["<=", call("abs", "best"), 1], "best")], combine]]
    pairs = [
        ["var", "n", call("offsetRow", "rule", 1, *rows)],
        ["if", ["||", ["!", "wanted"], value_comparison("n", "wanted")], query, []]]
    scan = [["set", "i", ["-", "i", 1]],
            ["var", "term", call("boundRow", "termValue", "orderLeft", "orderRight", terms, orders, "i")],
            ["var", "root", at("formRow", "term")],
            ["if", ["||", ["==", head, ["text", "+"]], ["==", head, ["text", "-"]]], [
                ["var", "u", at("formA", "root")], ["var", "w", at("formB", "root")],
                ["var", "rule", key], ["if", "rule", pairs, []]], []]]
    initial = ["?:", ["&&", sub, ["||", "i", at("orderCount", 3)]], call("knownOrder", "a", "b", 0), 3]
    unit = lambda key: call("unitStep", at("lo", key), at("hi", key))
    other = call("knownOrder", call("abs", "shifted"), "wanted", 0)
    adjacent = [["var", "shifted", call("adjacentRow", "k", "a", "b", unit("a"), unit("b"))],
                ["if", "shifted", [["set", "best", call("adjacentOrder", call("sign", "shifted"), other)]], []]]
    require(bodies["offsetEvidence"] == [
        ["var", "i", size], ["var", "best", 3],
        ["if", ["!", "wanted"], [["do", call("beginSum", "sumLimits", initial)]], adjacent],
        ["while", "i", scan], ["return", "best"]], "offsetEvidence: incorrect offset evidence")
    shape = call("sumShape", "mode", "a", at("opaque", "a"), at("opaque", "b"),
                 at("lo", "a"), at("hi", "a"), at("lo", "b"), at("hi", "b"))
    linear = [
        ["set", at("origin", "v"), call("residualTerm", at("origin", "a"), at("origin", "b"), 0, ["-", "k"], 0)],
        ["do", call("residualTerms", vector("v"), vector("a"), vector("b"), vector("b"), ["-", "k"], 0)],
        ["if", call("rowExcess", at("origin", "v"), vector("v")), [["set", at("opaque", "v"), 1]],
         [["set", at("opaque", "v"), 0], ["set", "v", call("refine", "v", "at")]]]]
    require(bodies["add"] == [
        ["var", "k", ["?:", "mode", "mode", 1]],
        stop(["&&", sub, call("sameTermOperand", "a", "b", -1)], constant_row(0)),
        ["var", "shape", shape], stop([">", "shape", 1], ["?:", ["==", "shape", 2], "a", "b"]),
        ["do", call("offsetEvidence", "a", "b", "k", 0)], sum_corner("left", -1, "lo", "hi"), sum_corner("right", 1, "hi", "lo"),
        ["if", ["!", at("sumLimits", 2)], [
            ["do", call("issue", "at", ["text", "overflow"], ["text", "i64 addition or subtraction"])]], []],
        ["var", "v", call("interval", "left", "right", 0)],
        ["do", call("narrow", cell("lo", "v"), cell("hi", "v"), at("sumLimits"), at("sumLimits", 1))],
        ["if", "shape", linear, []],
        ["return", ["?:", "mode", "v", call("arithmeticTerm", "v", ["text", "+"], "a", "b")]]],
        "add: incorrect sum evidence")

    require({p["proc"] for p in procedures if "productLimits" in p["uses"]} == {"multiply"},
            "unexpected product scratch access")
    require({p["proc"] for p in procedures if "cornerRange" in p["uses"]} == {"multiply", "rejoinParts"},
            "unexpected corner range access")
    match = ["?:", value_comparison("d", "b"), "a", ["?:", value_comparison("d", "a"), "b", 0]]
    sign = call("productSense", at("lo", "d"), at("hi", "d"), 1)
    cmp = call("knownOrder", "x", at("termValue", "i"), 0)
    apply = [["var", "n", at("termA", "i")], ["var", "way", call("guardDirection", sign, cmp)],
             ["var", "radius", call("productRadius", at("lo", "d"), at("hi", "d"))],
             ["do", call("mergeLower", "productLimits", at("lo", "n"), "radius", "way")],
             ["do", call("mergeUpper", "productLimits", at("hi", "n"), "radius", "way")]]
    scan = [["set", "i", ["-", "i", 1]],
            ["if", ["==", at("termOp", "i"), ["text", "/"]], [
                ["var", "d", at("termB", "i")], ["var", "x", match], ["if", "x", apply, []]], []]]
    corners = [["var", name, call("productEnd", ["slice", "productLimits", 2, 3], at(x, "a"), at(y, "b"))]
               for name, x, y in (("ll", "lo", "lo"), ("lh", "lo", "hi"), ("hl", "hi", "lo"), ("hh", "hi", "hi"))]
    terms = [["slice", "delta", ["*", row, 16], 16] for row in ("a", "b")]
    left, right = at("opaque", "a"), at("opaque", "b")
    mode = call("productMode", "partial", at("lo", "a"), at("hi", "a"), "k", at("hi", "b"), left, right)
    def block(row, offset, width):
        start = ["*", row, 16]
        return ["slice", "delta", ["+", start, offset] if offset else start, width]
    first = call("scaleExcess", block("a", 0, 8), "cap")
    second = call("scaleExcess", block("a", 8, 8), "cap")
    scale_block = call("scaleTerms", block("v", "j", 4), block("a", "j", 4), "k", ["-", "cap"], "cap")
    require(bodies["multiply"] == [
        ["if", ["&&", ["==", at("lo", "a"), at("hi", "a")],
                ["||", ["!=", at("lo", "b"), at("hi", "b")], ["!", at("formKind", at("formRow", "a"))]]],
         [["var", "swap", "a"], ["set", "a", "b"], ["set", "b", "swap"]], []],
        ["var", "k", at("lo", "b")], stop(["&&", ["==", "k", 1], ["==", at("hi", "b"), 1]], "a"),
        ["var", "covered", ["?:", "partial", 2, 0]], ["var", "bound", -1],
        ["var", "mode", mode], ["if", ["<", "mode", 0], [
            ["set", "covered", ["?:", call("sameTerms", *terms), -1, call("zeroMultiple", -1, *terms)]],
            ["if", "covered", [
                ["set", "bound", call("productPeak", call("productSpan", at("origin", "a"), at("origin", "b"), "covered"))]],
             []]], []],
        ["var", "source", ["?:", "partial", "partial", "a"]],
        ["do", call("beginProduct", "productLimits", "covered", "bound", at("lo", "source"), at("hi", "source"))],
        ["var", "i", at("termCount")],
        ["while", "i", scan], *corners,
        ["if", ["!", at("productLimits", 2)], [
            ["do", call("issue", "at", ["text", "overflow"], ["text", "i64 multiplication"])]], []],
        ["do", call("hull", "cornerRange", "ll", "lh", "hl", "hh")],
        ["var", "v", call("interval", at("cornerRange"), at("cornerRange", 1), 0)],
        ["do", call("narrow", cell("lo", "v"), cell("hi", "v"), at("productLimits"), at("productLimits", 1))],
        ["set", at("lo", "v"), call("productFloor", at("lo", "v"), value_comparison("a", "b"))],
        stop(["!=", "mode", 1], "v"),
        ["var", "cap", call("scaleLimit", "k", at("origin", "a"))],
        stop(["||", ["||", ["<", "cap", 0], first], second], "v"),
        ["var", "scaled", call("scaleCoordinate", cell("origin", "v"), at("origin", "a"), "k", ["-", "cap"], "cap")],
        stop(["!", "scaled"], "v"), ["var", "j", 0],
        ["while", ["<", "j", 16], [["do", scale_block], ["set", "j", ["+", "j", 4]]]],
        ["set", at("opaque", "v"), 0],
        ["return", call("refine", "v", "at")]],
        "multiply: incorrect product evidence")


# The two fact snapshots write the newly recorded fact. Every other
# call must reserve a new destination, including after a scratch rewind.
COPY_SOURCES = {
    "arithmeticTerm": [(at("joinSize", "ownerId"), 0)],
    "compareValues": [("diff", "j")], "importBounds": [("v", "j")],
    "unpackDigit": [("partId", 0), (["?:", "modulo", "digitRow", "otherFactor"], 0),
                    (call("add", "r", call("interval", "shift", 0, 2), 0, "at"), 0)],
    "rejoinParts": [("recovered", 0), (at("formA", "whole"), 0), ("v", 0)],
    "symbolic": [("sourceRow", 0), (at("formB", "inner"), 0)],
    "readCell": [("owner", 0), ("partRow", 0), ("piece", 0)],
    "entryWitness": [("original", 0)], "storedCell": [("x", 0), (call("historySecond", "entry"), 0)],
    "resolveRead": [("source", 0)], "proveWindow": [(at("env", ["+", "frame", at("lengthSlot", "d")]), 0)],
    "matchCell": [("a", 0), ("b", 0)], "snapshotCell": [(at("readValue", "j"), 0)],
}


def check_copy_sources(procedures):
    from prove_runtime import require

    def copies(node):
        if isinstance(node, list):
            if node[:2] == ["call", "copyVal"]:
                yield node
            for child in node:
                yield from copies(child)

    callers = {p["proc"]: p["body"] for p in procedures if "copyVal" in p["uses"]}
    require(callers.keys() == COPY_SOURCES.keys(), "incorrect symbolic copy callers")
    for owner, sites in COPY_SOURCES.items():
        require(list(copies(callers[owner])) == [call("copyVal", *args) for args in sites],
                owner + ": incorrect copy source or destination")


INTERVAL_FUNCTIONS = ("storeRow", "startForm", "resetForm", "clearTerms", "initInterval", "smallBox", "arbitrary",
                      "scalarAxis", "guardBasis", "applyPresence")


def check_interval_rules(functions):
    """Verify the row allocator, identity, bounds, and coordinate contracts together."""
    from prove_runtime import MIN, MAX
    rule = contract_rule(functions, INTERVAL_FUNCTIONS, "interval")
    zero, bit, full = [0, 0], [0, 1], [str(MIN), str(MAX)]
    row, live = [0, 32767], [33, 32767]
    limit = 1 << 53

    def inside(condition, left, right):
        return ["&&", ["&&", condition, [">=", left, str(-limit)]], ["<=", right, str(limit)]]

    local = ["&&", ["==", "frameId", 0], ["==", "entry", 0]]
    allowed = ["&&", ["&&", local, ["<", "position", "parameters"]], ["<=", "rowId", ["+", 33, "position"]]]
    rule("scalarAxis", [["rowId", live], ["position", [0, 63]], ["parameters", [0, 8]],
                        ["frameId", [-32767, 65535]], ["entry", bit]], [-1, 7], ["?:", allowed, ["-", "rowId", 33], -1])
    valid = ["&&", ["&&", ["<=", "left", "right"], [">=", "left", -(1 << 31)]], ["<=", "right", (1 << 31)-1]]
    rule("guardBasis", [["base", full, [1]], ["spanCell", [0, str(2*limit)], [1]], ["flags", bit, [1]],
                        ["recovered", bit, [1]], ["left", full], ["right", full]], zero, 0, width="i64",
         pre=["&&", ["==", at("flags"), 1], ["==", at("spanCell"), 0]],
         writes=[["base", 0, ["?:", valid, "left", at("base")]],
                 ["spanCell", 0, ["?:", valid, ["-", "right", "left"], 0]], ["flags", 0, ["?:", valid, 0, 1]],
                 ["recovered", 0, ["?:", valid, 1, at("recovered")]]])

    positive = ["||", ["==", "side", 1], ["&&", [">=", "side", 0], [">", "rankLo", 0]]]
    nonpositive = ["||", ["<", "side", 0], ["&&", ["==", "side", 0], ["==", "rankLo", 0]]]
    lower = ["&&", ["&&", ["!=", "side", 3], positive], ["<", at("lowerCell"), 1]]
    upper = ["&&", ["&&", nonpositive, ["==", "rankHi", 0]], [">", at("upperCell"), 0]]
    rule("applyPresence", [["lowerCell", full, [1]], ["upperCell", full, [1]], ["side", [-2, 3]],
                           ["rankLo", [0, 2147483647]], ["rankHi", [0, 2147483647]]], zero, 0,
         writes=[["lowerCell", 0, ["?:", lower, 1, at("lowerCell")]],
                 ["upperCell", 0, ["?:", upper, 0, at("upperCell")]]], uses=["TextPresence"], width="i64")

    cursor = at("cursorCell")
    successor = ["+", cursor, 1]
    rule("storeRow", [["cursorCell", row, [1]], ["rowLimit", [1, 32767]]], row,
         ["?:", [">=", cursor, "rowLimit"], 0, successor],
         writes=["cursorCell", 0, ["?:", ["<", cursor, "rowLimit"], successor, cursor]])
    form = [["rootCell", row, [1]], ["opCell", [0, 65535], [1]],
            ["leftCell", [-1024, 32767], [1]], ["rightCell", row, [1]]]
    clear = [[name, 0, 0] for name, *_ in form[1:]]
    rule("resetForm", [*form, ["expressionId", live]], zero, 0,
         writes=[["rootCell", 0, "expressionId"], *clear])
    rule("startForm", [*form, ["ids", row, [1]], ["rowId", live]], zero, 0,
         writes=[["rootCell", 0, "rowId"], *clear, ["ids", 0, "rowId"]], uses=["ResetForm"])
    rule("clearTerms", [["terms", full, [16]]], zero, 0, writes=[["terms", i, 0] for i in range(16)], width="i64")

    ends = [["a", full], ["b", full]]
    rule("smallBox", ends, bit, ["?:", ["&&", [">=", "a", str(-limit)], ["<=", "b", str(limit)]], 1, 0],
         width="i64")
    constant = ["==", "mode", 2]
    exact = inside(["||", constant, ["==", "a", "b"]], "a", "a")
    rule("initInterval", [["lowerCell", full, [1]], ["upperCell", full, [1]], ["originCell", full, [1]],
                          ["flags", bit, [1]], *ends, ["mode", [0, 2]]], [0, str(2 * limit)],
         ["?:", inside(["==", "mode", 1], "a", "b"), ["-", "b", "a"], 0],
         ["&&", ["||", ["!=", "mode", 2], ["==", "b", 0]], ["||", ["!=", "mode", 1], ["<=", "a", "b"]]],
         [["lowerCell", 0, "a"], ["upperCell", 0, ["?:", constant, "a", "b"]],
          ["originCell", 0, "a"], ["flags", 0, ["?:", exact, 0, 1]]], uses=["AffineBox"], width="i64")

    count = at("countCell")
    space = ["<", count, 16]
    allocate = ["&&", [">", "width", 0], space]
    rule("arbitrary", [["countCell", [0, 16], [1]], ["flags", bit, [1]], ["coefficient", full, [1]],
                       ["width", [0, str(2 * limit)]]], zero, 0, width="i64",
         writes=[["countCell", 0, ["?:", allocate, ["+", count, 1], count]],
                 ["coefficient", 0, ["?:", allocate, "width", 0]],
                 ["flags", 0, ["?:", ["==", "width", 0], at("flags"), ["?:", space, 0, 1]]]])


def constant_row(value):
    return call("interval", value, 0, 2)


def literal_id(row):
    return call("literalId", at("lo", row), at("hi", row), at("strings", 1))


def literal_length(name, row):
    return ["==", call("len", name), call("textBytes", at("lo", row))]


def literal_pair(left, right):
    return ["&&", ["&&", right, literal_length(left, "x")], literal_length(right, "y")]


def length_term(row, token=None):
    return call("checked", call("arithmeticTerm", 0, token or ["text", "#"], row, row), "at")


def length_row(row):
    return call("interval", call("textBytes", at("lo", row)), call("textBytes", at("hi", row)), 0)


def join_expression():
    """Width evidence and ordered contents must originate in the same operand rows."""
    def guard(test, *body):
        return ["if", test, list(body), []]

    def do(name, *args):
        return ["do", call(name, *args)]

    def term(v, op, a, b):
        return call("checked", call("arithmeticTerm", v, ["text", op], a, b), "at")

    spans = ["&&", *[["==", at("formKind", row), ["text", "span"]] for row in ("a", "b")]]
    common = call("sameTermOperand", at("formA", "a"), at("formA", "b"), 0)
    meeting = call("sameTermOperand", at("formB", "endsA"), at("formA", "endsB"), 0)
    lengths = ("leftWidth", "rightWidth")
    rank = at("strings", 1)
    known = literal_pair("firstId", "lastId")
    fits = call("compareValues", "total", constant_row(4096), 3, "at", "e", 0)
    limits = [call("textEndpoint", at(t, "total"), i) for i, t in enumerate(("lo", "hi"))]

    def checked_sum(a, b):
        return call("checked", call("add", a, b, 0, "at"), "at")

    def kind(row, tag):
        return ["==", at("formKind", row), ["text", tag]]

    def shifted(x, y):
        return ["&&", kind(x, "+"), kind(y, "#")]

    def variable(row):
        return ["!=", at("hi", row), at("lo", row)]

    plus = ["==", "k", ["text", "+"]]
    use_first = ["==", "keep", 1]
    combine = guard("keep",
        ["var", "priorSum", checked_sum(*lengths)],
        ["var", "lengths", checked_sum(["?:", use_first, "p", "q"],
            ["?:", ["==", "group", "front"], "rightWidth", "leftWidth"])],
        ["set", "grouped", checked_sum("lengths", ["?:", use_first, "q", "p"])],
        do("narrow", cell("lo", "grouped"), cell("hi", "grouped"), at("lo", "priorSum"), at("hi", "priorSum")),
        do("checked", "grouped", "at"))
    keep = call("widthBase", *(kind(at("formRow", t), "#") for t in ("p", "q")),
                *(at(table, t) for t in ("p", "q") for table in ("lo", "hi")))
    regroup = guard(["&&", ["&&", plus, variable("leftWidth")], variable("rightWidth")],
        ["var", "front", at("formRow", "leftWidth")], ["var", "back", at("formRow", "rightWidth")],
        ["var", "group", ["?:", shifted("front", "back"), "front", ["?:", shifted("back", "front"), "back", 0]]],
        guard("group", ["var", "p", at("formA", "group")], ["var", "q", at("formB", "group")],
              ["var", "keep", keep], combine))
    return [
        ["var", "leftWidth", "x"], ["var", "rightWidth", "y"],
        ["var", "concat", ["&&", plus, ["==", at("slot", "e"), 3]]],
        ["var", "a", at("formRow", "x")], ["var", "b", at("formRow", "y")],
        ["var", "endsA", at("formB", "a")], ["var", "endsB", at("formB", "b")],
        guard("concat",
            guard(["!", at("hi", "x")], ["return", "y"]), guard(["!", at("hi", "y")], ["return", "x"]),
            guard(["&&", ["&&", spans, common], meeting], ["return", call("readCell", "e", "frame", "a", "b")]),
            *(["set", n, length_term(v)] for n, v in zip(lengths, ("x", "y")))),
        ["var", "grouped", 0], regroup,
        ["var", "firstId", ["?:", ["||", "concat", "ordered"], literal_id("x"), 0]],
        ["var", "lastId", ["?:", "firstId", literal_id("y"), 0]],
        ["var", "literals", known],
        guard("concat",
            ["var", "total", ["?:", "grouped", "grouped", checked_sum(*lengths)]],
            guard(["&&", [">", at("hi", "total"), 4096], ["!", fits]],
                  do("issue", "at", ["text", "string-length"], ["text", "cannot prove concatenation fits"])),
            do("narrow", cell("lo", "total"), cell("hi", "total"), 0, 4096), do("checked", "total", "at"),
            guard("literals", ["var", "literal", call("joinText", "firstId", "lastId")],
                  ["set", rank, call("max", rank, "literal")],
                  ["return", constant_row(call("textRank", call("len", "literal"), "literal"))]),
            ["var", "resultRow", call("interval", *limits, 0)],
            ["set", at("joinSize", "resultRow"), "total"], ["return", term("resultRow", "join", "x", "y")])]


def lex_interval(row):
    # A path can only name 32767 rows. Positive positions leave room
    # for all distinct nonempty values, with position zero reserved for "".
    return call("interval", [">", at("lo", row), 0],
                ["?:", [">", at("hi", row), 0], 2147483647, 0], 0)


def text_comparison():
    """Share one operator and two operands across prefix, slice and byte ordering."""
    def guard(test, *body):
        return ["if", test, list(body), []]

    def match(row, peer):
        joined = ["==", at("formKind", row), ["text", "join"]]
        return ["&&", joined, call("sameTermOperand", at("formA", row), peer, -1)]

    text = ["||", ["==", at("slot", "e"), 1], "ordered"]
    order = call("prefixOrder", ["<", "extension", 0], at("lo", "suffixSize"), at("hi", "suffixSize"))
    predicate = call("comparisonCode", call("byte", "k", 0), call("byte", "k", 1))
    return guard(text,
        ["var", "predicate", predicate],
        ["var", "extension", ["?:", match("a", "y"), "endsA", ["?:", match("b", "x"), ["-", "endsB"], 0]]],
        guard("extension", ["var", "suffix", call("abs", "extension")],
            ["var", "suffixSize", length_term("suffix")], ["var", "prefixSide", order],
            ["var", "verdict", call("orderAnswer", "predicate", "prefixSide")],
            guard(["!=", "verdict", 2], ["return", constant_row("verdict")])),
        *span_comparison(),
        ["var", "prior", ["?:", ["&&", ["!", "ordered"], at("orderCount")], at("termCount"), 0]],
        ["while", ["&&", "prior", ["!=", at("termOp", ["-", "prior", 1]), ["text", "lex"]]],
         [["set", "prior", ["-", "prior", 1]]]],
        lex_comparison())


def span_comparison():
    """Compare endpoints only after proving one common byte prefix."""
    def span(form):
        return ["==", at("formKind", form), ["text", "span"]]

    def equal_source(a, b):
        return call("sameTermOperand", at("formA", a), at("formA", b), 0)

    def prefix(which, peer):
        start = at("formA", "ends" + which)
        return ["&&", ["&&", "slice" + which, ["!", at("hi", start)]],
                call("sameTermOperand", at("formA", which.lower()), peer, 0)]

    same = ["&&", ["&&", ["&&", "sliceA", "sliceB"], equal_source("a", "b")], equal_source("endsA", "endsB")]
    left, right = at("formB", "endsA"), at("formB", "endsB")
    relation = call("mergeRange", ["?:", "leftPrefix", -2, 2], call("knownOrder", "stop", "limit", 0), ["!", "leftPrefix"])
    return [
        ["var", "sliceA", span("a")], ["var", "sliceB", span("b")], ["var", "sliceSide", 3],
        ["if", same, [["set", "sliceSide", call("knownOrder", left, right, 0)]], [
            ["var", "leftPrefix", prefix("A", "y")],
            ["if", ["||", "leftPrefix", prefix("B", "x")], [
                ["var", "whole", ["?:", "leftPrefix", "y", "x"]],
                ["var", "stop", ["?:", "leftPrefix", left, right]],
                ["var", "limit", length_term("whole")], ["set", "sliceSide", relation]], []]]],
        ["var", "sliceAnswer", call("orderAnswer", "predicate", "sliceSide")],
        ["if", ["!=", "sliceAnswer", 2], [["return", constant_row("sliceAnswer")]], []]]


def lex_position(row):
    return call("checked", call("arithmeticTerm", lex_interval(row), ["text", "lex"], row, row), "at")


def lex_sign(a, b):
    return ["?:", call("precedes", a, b), -1, 1]


def lex_comparison():
    def condition(test, *body):
        return ["if", test, list(body), []]

    def answer(side):
        return ["return", constant_row(call("relation", "predicate", side))]

    ordered = "ordered"
    return condition(["||", ordered, "prior"],
        condition(ordered, condition(["==", call("knownOrder", "x", "y", 1), 0], answer(0)),
                  condition("literals", answer(lex_sign("firstId", "lastId")))),
        ["var", "lx", lex_position("x")], ["var", "ly", lex_position("y")],
        ["if", ordered, [["set", "x", "lx"], ["set", "y", "ly"]], [
            ["var", "side", call("knownOrder", "lx", "ly", 0)],
            condition(["&&", [">=", "side", -1], ["<=", "side", 1]], answer("side")),
            ["var", "answer", call("compareReads", "x", "y", "k", "at", "e", "demand")],
            ["var", "derived", call("textConsequence", "side", ["==", "answer", ["==", "k", ["text", "=="]]])],
            condition(["&&", ["!=", "derived", 3], ["<", at("orderCount", 1), 32]],
                      ["do", call("addOrder", "orderCount", "orderLeft", "orderRight", "orderDir", "lx", "ly", "derived", 1)]),
            ["return", constant_row("answer")]]])


def lex_exclusion():
    left, right = at("formRow", "a"), at("formRow", "b")
    zero = ["&&", ["&&", ["!", at("direction", "j")], ["!=", "k", 2]], ["!=", "k", 5]]
    pair = ["&&", ["&&", zero, ["==", at("formKind", left), ["text", "lex"]]],
            ["==", at("formKind", right), ["text", "lex"]]]
    distinct = ["||", ["||", ["==", "ranks", -1], ["==", "ranks", 1]],
                call("sameTermOperand", "leftText", "rightText", -2)]
    return ["if", pair, [
        ["var", "leftText", at("formA", left)], ["var", "rightText", at("formA", right)],
        ["var", "ranks", call("knownOrder", "leftText", "rightText", 0)],
        ["if", distinct, [["set", "evidence", call("strictSide", "k")]], []]], []]


def symbolic_literal():
    value = at("val", "e")
    return ["?:", ["==", "k", ["text", "text"]], call("textRank", call("len", value), value), value]


def division_end(mode):
    return call("divisionEnd", "xl", "xh", "yl", "yh", mode)


def interval_sources():
    point = constant_row
    zero = point(0)
    corners = call("interval", at("cornerRange"), at("cornerRange", 1), 0)
    computed = call("interval", "left", "right", 0)
    output = call("interval", at("outLo", "s"), at("outHi", "s"), 1)
    var = at("varLo", "d"), at("varHi", "d")
    x = at("lo", "x")
    rem = [call("remainderRange", t, "yl", "yh", i) for i, t in enumerate(("xl", "xh"))]
    return {
        "interval": ("a b mode", []),
        "compareValues": ("a b k at e demand", [zero]),
        "add": ("a b mode at", [zero, computed]),
        "multiply": ("a b at partial", [corners]),
        "importBounds": ("e frame resultSlot", [lex_interval("a"), lex_interval("b"), point("side")]),
        "symbolicCall": ("e frame", [output]),
        "unpackDigit": ("x y modulo at", [zero, zero, point("shift"), zero]),
        "rejoinParts": ("k a b at pair", [corners]),
        "divide": ("e x y", [point(["?:", ["==", "safety", 1], ["!", "modulo"], division_end("modulo")]),
                             zero, call("interval", *rem, 0), call("interval", division_end(0), division_end(2), 0)]),
        "arithmeticTerm": ("v k a b", [length_row("a")]),
        "readCell": ("e frame first last", [zero,
                                 zero, point(call("textRank", call("len", "literal"), "literal")),
                                 call("interval", 0, 16785408, 0),
                                 call("interval", call("textEndpoint", at("lo", "sizeInBytes"), 0),
                                      call("textEndpoint", at("hi", "sizeInBytes"), 1), 0),
                                 call("interval", 0, 16785408, 0), call("interval", 1, 255, 0),
                                 point("octet"),
                                 call("interval", 1, 255, 0)]),
        "symbolic": ("e frame demand", [point(symbolic_literal()), point(1), point(1), point(["!", x]), zero, point(4096),
                                 point(call("textRank", call("len", "literal"), "literal")),
                                 call("interval", call("textEndpoint", at("lo", "total"), 0),
                                      call("textEndpoint", at("hi", "total"), 1), 0), zero,
                                 point("verdict"), point("sliceAnswer"),
                                 point(call("relation", "predicate", 0)),
                                 point(call("relation", "predicate", lex_sign("firstId", "lastId"))),
                                 lex_interval("x"), lex_interval("y"), point(call("relation", "predicate", "side")), point("answer"),
                                 point(call("compareReads", "x", "y", "k", "at", "e", "demand"))]),
        "proveUnique": ("f s actual", [output]),
        "checkPath": ("f s byDefinition", [call("interval", at("low", "j"), at("high", "j"), 1)]),
        "storedCell": ("d x i at fallback window", [zero]),
        "havocBlock": ("i n site", [call("interval", *var, 1)]),
        "proveWindow": ("e frame", [point(["-", "width", 1])]),
        "snapshotCell": ("d x head at", [call("interval", *var, 0), call("interval", *var, ["<=", "head", 0])]),
        "proveLoans": ("e s base", [point("n"), point("w")]),
    }


def check_interval_calls(procedures):
    """Every row constructor must receive the correct kind and endpoints, including nested uses."""
    from prove_runtime import require

    def rows(value):
        if not isinstance(value, list):
            return
        if value[:2] == ["call", "interval"]:
            yield value
        for part in value:
            yield from rows(part)

    expected = interval_sources()
    for proc in procedures:
        name = proc["proc"]
        if name in expected or "interval" in proc["uses"]:
            require(name in expected, name + ": unexpected interval caller")
            args, calls = expected.pop(name)
            require(proc["args"] == args.split() and list(rows(proc["body"])) == calls,
                    name + ": incorrect interval source")
    require(not expected, "missing interval source")


def reset_form(row, root):
    return ["do", call("resetForm", *(cell(name, row) for name in ("formRow", "formKind", "formA", "formB")), root)]


SHIFT_FUNCTIONS = ("shiftPair", "shiftBase", "differentShifts", "shiftRow", "subtractShift", "shiftTotal", "advanceShift")


def check_shift_contract(functions):
    """Modes 0/1 preserve the earlier answer. Mode 2 records the sign plus two."""
    from prove_products import _mul
    from prove_runtime import ID, LAST, ONE, entails, require
    rules = [f for f in functions if f["fn"] == "shiftPair"]
    require(len(rules) == 1, "missing shift pair")
    spec = rules[0]
    minimum = str(-(1 << 63))
    inputs = [["leftRow", [33, 32767]], ["rightRow", [33, 32767]],
              ["first", [-32767, 32767]], ["second", [-32767, 32767]],
              ["request", [0, 2]], ["total", [minimum, str((1 << 63) - 1)]], ["prior", [1, 3]]]
    negative = ["<", "total", 0]
    zero = ["==", "total", 0]
    valid = ["||", ["||", ["==", "request", 2], ["&&", ["==", "request", 1], negative]],
             ["&&", ["==", "request", 0], zero]]
    # For a positive row r and child magnitude u, r+u is positive. Thus
    # r^2-u^2 has the sign of r-u, including equality at the parent row.
    r, u = ID, LAST
    entails((ONE.times(33)-r, u.times(-1)), (ONE-r-u,), "positive row plus magnitude")
    require(_mul(r-u, r+u) == _mul(r, r)-_mul(u, u) and 32767**2 < 1 << 63,
            "shiftPair: bounded square difference")
    opposite = ["<", ["*", "first", "second"], 0]
    valid = ["&&", ["&&", valid, ["!=", "total", minimum]], opposite]
    decreases = []
    for row, child in (("leftRow", "first"), ("rightRow", "second")):
        x, limit = ["*", child, child], ["*", row, row]
        valid = ["&&", valid, ["<=", x, limit]]
        decreases.append(["<", x, limit])
    valid = ["&&", valid, ["||", *decreases]]
    code = ["?:", ["!=", "request", 2], "prior", ["?:", negative, 1, ["?:", zero, 2, 3]]]
    require(spec.get("unverified") is False and spec.get("arithmetic") == "i64" and spec["uses"] == []
            and spec["inputs"] == inputs and spec["output"] == [0, 3] and spec.get("requires") is None
            and not spec.get("updates") and spec.get("ensures") == ["==", "result", ["?:", valid, code, 0]],
            "shiftPair: incorrect sign or progress contract")

    base, offset = [-32767, 32767], [minimum, str((1 << 63) - 1)]
    rule = contract_rule(functions, ("shiftTotal", "advanceShift"), "signed displacement", "i64")
    maximum = offset[1]
    args = [["prior", offset], ["amount", offset], ["subtract", [0, 1]]]
    def accumulate(op, inverse, low, high):
        positive = ["&&", [">", "amount", 0], [low[0], "prior", [inverse, low[1], "amount"]]]
        negative = ["&&", ["<", "amount", 0], [high[0], "prior", [inverse, high[1], "amount"]]]
        return ["?:", ["||", positive, negative], minimum, [op, "prior", "amount"]]
    floor, ceiling = ("<", minimum), (">", maximum)
    total = ["?:", ["==", "subtract", 1], accumulate("-", "+", floor, ceiling),
             accumulate("+", "-", ceiling, floor)]
    rule("shiftTotal", args, offset, total, uses=["AdditionFits", "SubtractionFits"])
    used = at("used")
    rule("advanceShift", [["used", [0, 84192], [1]], *args], offset,
         ["?:", [">=", used, 65536], minimum, total],
         writes=["used", 0, ["?:", ["<", used, 65536], ["+", used, 1], used]], uses=["ShiftTotal"])
    unavailable = ["||", ["==", "source", 0], ["==", "offset", minimum]]
    distinct = ["&&", ["&&", ["==", "x", "y"], ["!=", "x", 0]], ["!=", "first", "second"]]
    for name, args, result, expected in (
            ("shiftBase", [["source", base], ["base", base], ["offset", offset]], base,
             ["?:", unavailable, 0, ["?:", ["<", "source", 0], ["-", "base"], "base"]]),
            ("differentShifts", [["x", base], ["y", base], ["first", offset], ["second", offset]], [0, 1],
             ["?:", distinct, 1, 0])):
        rules = [f for f in functions if f["fn"] == name]
        require(len(rules) == 1, "missing " + name)
        spec = rules[0]
        require(spec.get("unverified") is False and spec.get("arithmetic") == "i64" and spec["uses"] == []
                and spec["inputs"] == args and spec["output"] == result and spec.get("requires") is None
                and not spec.get("updates") and spec.get("ensures") == ["==", "result", expected],
                name + ": incorrect shift cache contract")


RECONSTRUCTION_FUNCTIONS = ("residualFits", "multipleRange", "wholeEdge", "remainderEdge", "remainderBound", "divisionEnd",
                            "digitForm", "digitShift", "signedShift", "remainingFactor", "doubleDivision",
                            "reversePlan", "reverseSum", "quotientPair")


def quotient_edge(side):
    """Derive a corner attaining the lower (-1) or upper (+1) quotient over the input box."""
    from prove_products import _mul
    from prove_runtime import ONE, ID, LAST, OFF, LEN, POS, START, entails, require
    a, b = ID, LAST
    ends = {"xl": OFF, "xh": LEN, "yl": POS, "yh": START}
    box = (ends["xl"]-a, a-ends["xh"], ends["yl"]-b, b-ends["yh"])
    zero = ONE.times(0)

    def corner(sign):
        name = "xh" if side*sign > 0 else "xl"
        x = ends[name]
        fixed = ONE-ends["yl"] if sign > 0 else ends["yh"]+ONE
        # Use yl when side*x > 0, yh otherwise. For each branch multiply
        # the oriented difference x/y - a/b by the positive denominator
        # y*b. Its numerator is a sum of two nonnegative products.
        divisors = ["yl", "yh"]
        for direction, key in zip((1, -1), divisors):
            y = ends[key]
            u, v = (x-a).times(side*sign), y.times(sign)
            w, z = x.times(side*direction), (b-y).times(direction)
            branch = ONE-w if direction > 0 else zero-w
            entails((*box, fixed, branch), (ONE-b.times(sign), ONE-v, zero-u, zero-w, zero-z),
                    "quotient corner factors")
            require((_mul(x, b)-_mul(a, y)).times(side) == _mul(u, v)+_mul(w, z),
                    "quotient corner enclosure")
        # Truncation toward zero preserves weak order on both sides of zero.
        return ["/", name, ["?:", [">" if side > 0 else "<", name, 0], *divisors]]

    return ["?:", [">", "yl", 0], corner(1), corner(-1)]


def check_reconstruction_rules(functions):
    """Tie the recovered row and its two bounds to the same signed division."""
    from prove_runtime import MIN, MAX
    rule = contract_rule(functions, RECONSTRUCTION_FUNCTIONS, "operand recovery")
    bit, row, live = [0, 1], [0, 32767], [33, 32767]
    full, radius = [str(MIN), str(MAX)], [0, str(MAX)]

    # Only look through a division when the older row owns exactly this value.
    divided = ["||", ["==", "kind", ["text", "/"]], ["==", "kind", ["text", "%"]]]
    older = ["&&", ["&&", ["&&", divided, ["<", "owner", "direct"]],
                    ["==", "directId", "owner"]], ["==", "ownerId", "owner"]]
    rule("digitForm", [[k, live] for k in ("direct", "owner", "directId", "ownerId")] + [["kind", ["string"]]],
         live, ["&&", ["==", "result", ["?:", older, "owner", "direct"]], ["<=", "result", "direct"]], full_post=True)
    rule("remainingFactor", [["leftId", live], ["rightId", live], ["rightMatches", bit], ["leftMatches", bit]],
         row, ["?:", ["==", "rightMatches", 1], "leftId", ["?:", ["==", "leftMatches", 1], "rightId", 0]])
    twice = ["&&", ["&&", ["==", "equal", 1], ["==", "lowD", 2]], ["==", "highD", 2]]
    rule("doubleDivision", [["lowD", full], ["highD", full], ["equal", bit], ["modulo", bit], ["firstRow", live]],
         [-1, 32767], ["?:", twice, ["?:", ["==", "modulo", 1], -1, "firstRow"], 0], width="i64")

    # The adjustment is a whole number of divisors. The MIN/-1 trap
    # must be excluded for the offset independently of the dividend.
    zero = ["||", ["==", "dLow", 0], ["&&", ["<", "dLow", 0], [">=", "dHigh", 0]]]
    variable = ["||", ["!=", "dLow", "dHigh"], ["!=", "lowDigit", "highDigit"]]
    trap = ["&&", ["==", "lowDigit", str(MIN)], ["==", "dLow", -1]]
    exact = ["?:", ["==", ["%", "lowDigit", "dLow"], 0], ["/", "lowDigit", "dLow"], 0]
    rule("digitShift", [[k, full] for k in ("dLow", "dHigh", "lowDigit", "highDigit")] + [["matched", bit]],
         full, ["?:", zero, 0, ["?:", ["==", "matched", 1], 1, ["?:", ["||", variable, trap], 0, exact]]], width="i64")
    subtract = ["==", "subtracting", 1]
    delta = ["?:", subtract, ["-", "amount"], "amount"]
    too_high = ["&&", [">", delta, 0], [">", "highFactor", ["-", str(MAX), delta]]]
    too_low = ["&&", ["<", delta, 0], ["<", "lowFactor", ["-", str(MIN), delta]]]
    rule("signedShift", [["amount", full], ["subtracting", bit], ["lowFactor", full], ["highFactor", full]],
         full, ["?:", ["&&", subtract, ["==", "amount", str(MIN)]], 0, ["?:", ["||", too_high, too_low], 0, delta]],
         uses=["AdditionFits"], width="i64")

    # A possible negative product excludes a positive signed residual,
    # and vice versa. Subtraction swaps those signs without negating MIN.
    plus = ["==", "subtracting", 0]
    negative, positive = ["<", "lowDigit", 0], [">", "highDigit", 0]
    left = ["&&", ["<", "lowPart", 0], ["?:", plus, positive, negative]]
    right = ["&&", [">", "highPart", 0], ["?:", plus, negative, positive]]
    bad = ["||", ["||", ["||", left, right], ["<", "lowDigit", ["-", "limit"]]], [">", "highDigit", "limit"]]
    rule("residualFits", [[k, full] for k in ("lowPart", "highPart", "lowDigit", "highDigit")] +
         [["limit", radius], ["subtracting", bit]], bit, ["?:", bad, 0, 1], width="i64")

    # On a single nonzero half-line, -1 occurs iff yh == -1.
    ordered = ["&&", ["<=", "xl", "xh"], ["<=", "yl", "yh"]]
    nonzero = ["||", [">", "yl", 0], ["<", "yh", 0]]
    safe = ["||", [">", "xl", str(MIN)], ["!=", "yh", -1]]
    point = ["&&", ["==", "xl", "xh"], ["==", "yl", "yh"]]
    rule("divisionEnd", [[k, full] for k in ("xl", "xh", "yl", "yh")] + [["mode", [0, 2]]], full,
         ["?:", ["==", "mode", 1], ["%", "xl", "yl"], ["?:", ["==", "mode", 0], quotient_edge(-1), quotient_edge(1)]],
         ["&&", ["&&", ["&&", ordered, nonzero], safe], ["||", ["!=", "mode", 1], point]], width="i64")

    def whole(x, upper):
        if upper:
            return ["?:", [">=", x, 0], x, ["?:", [">=", x, ["-", "limit"]], 0, ["+", x, "limit"]]]
        return ["?:", ["<=", x, 0], x, ["?:", ["<=", x, "limit"], 0, ["-", x, "limit"]]]

    def remainder(x, upper):
        if upper:
            return ["?:", [">", x, "limit"], "limit", ["?:", ["<", x, 0], 0, x]]
        return ["?:", ["<", x, ["-", "limit"]], ["-", "limit"], ["?:", [">", x, 0], 0, x]]

    rule("remainderBound", [["t", full]], [-1, str(MAX)],
         ["?:", ["<", "t", 0], ["-", ["+", "t", 1]], ["-", "t", 1]], width="i64")
    for name, edge, output in (("wholeEdge", whole, full), ("remainderEdge", remainder, [str(-MAX), str(MAX)])):
        rule(name, [["endpoint", full], ["limit", radius], ["upperEdge", bit]], output,
             ["?:", ["==", "upperEdge", 1], edge("endpoint", True), edge("endpoint", False)], width="i64")
    writes = [["endpoints", i, ["?:", ["==", "residue", 1], remainder(x, i), whole(x, i)]]
              for i, x in enumerate(("minimum", "maximum"))]
    rule("multipleRange", [["endpoints", full, [2]], ["minimum", full], ["maximum", full], ["limit", radius],
                           ["residue", bit]], [0, 0], 0, writes=writes, uses=["WholeEdge", "RemainderEdge"], width="i64")

    def flags(*names):
        return [[name, bit] for name in names]

    inner, outer, swapped = (["==", name, 1] for name in ("innerAdd", "outerAdd", "reversed"))
    rule("reversePlan", flags("innerAdd", "innerSubtract", "outerAdd", "reversed"), [0, 3],
         ["?:", inner, ["?:", ["&&", ["==", "outerAdd", 0], ["==", "reversed", 0]], 3, 0],
          ["?:", ["==", "innerSubtract", 0], 0, ["?:", outer, 2, "reversed"]]])
    first, second = ["==", "matchFirst", 1], ["==", "matchSecond", 1]
    rule("reverseSum", [["firstId", live], ["secondId", live],
                        *flags("innerAdd", "outerAdd", "reversed", "matchFirst", "matchSecond")], row,
         ["?:", inner, ["?:", ["||", outer, swapped], 0, ["?:", second, "firstId", ["?:", first, "secondId", 0]]],
          ["?:", outer, ["?:", second, "firstId", 0], ["?:", ["&&", swapped, first], "secondId", 0]]])
    matches = [["&&", ["==", side + "Quotient", 1], ["==", side + "Matches", 1]] for side in ("left", "right")]
    rule("quotientPair", [["leftId", live], ["rightId", live],
                          *flags("leftQuotient", "rightQuotient", "leftMatches", "rightMatches")], row,
         ["?:", matches[0], "leftId", ["?:", matches[1], "rightId", 0]])


def check_term_evidence(procedures):
    """Check the evidence passed from unverified traversal to the term rules."""
    from prove_runtime import require
    bodies = {p["proc"]: operations(p["body"]) for p in procedures if p["proc"] in TERM_PROCEDURES}
    require(set(TERM_PROCEDURES) == bodies.keys(), "missing term procedure")
    for rule, callers in (("sameTermOperand", set(VALUE_PAIRS) | {"unpackDigit", "rejoinParts", "readCell",
                                                               "compareReads", "matchCell"}),
                          ("operandProbe", {"sameTermOperand"}), ("sharedOperand", {"sameTermOperand", "compareValues"}),
                          ("pairTarget", {"sameTermOperand"}), ("nextPairProbe", {"sameTermOperand"}),
                          ("operandRow", {"sameTermOperand", "compareValues"}),
                          ("initialOrder", {"sameTermOperand", "knownOrder"}),
                          *((name, {"unpackDigit"}) for name in ("digitForm", "remainingFactor", "doubleDivision",
                                                                "digitShift", "signedShift", "residualFits")),
                          ("multipleRange", {"rejoinParts"}), ("divisionEnd", {"divide"}), ("reversePlan", {"rejoinParts"}),
                          ("reverseSum", {"rejoinParts"}), ("quotientPair", {"symbolic"}),
                          ("rejoinParts", {"readCell", "symbolic"}),
                          ("widthBase", {"symbolic"}), ("shiftPair", {"sameTermOperand"}),
                          ("shiftRow", {"sameTermOperand", "arithmeticTerm"}),
                          ("shiftTotal", {"arithmeticTerm", "entryWitness"}),
                          ("advanceShift", {"sameTermOperand"}),
                          ("subtractShift", {"sameTermOperand", "arithmeticTerm"}),
                          ("shiftBase", {"arithmeticTerm"}), ("differentShifts", {"arithmeticTerm"}),
                          ("termBase", {"arithmeticTerm"}), ("termOffset", {"arithmeticTerm"}),
                          ("sameTerms", {"knownOrder", "multiply", "sameTermOperand"}),
                          ("matchBases", {"knownOrder"}), ("orderRoute", {"refineOrder"}),
                          ("fixedEnd", {"refineOrder"})):
        require({p["proc"] for p in procedures if rule in p["uses"]} == callers, rule + ": unexpected clients")

    def stop(condition, answer=0):
        return ["if", condition, [["return", answer]], []]

    def bounds(row):
        return at("lo", row), at("hi", row)

    def terms(row):
        return ["slice", "delta", ["*", row, 16], 16]

    def fields(*names):
        return [cell(name, row) for name in names for row in ("b", "a")]

    # Row numbers are local to one path. A new interval must discard all
    # old evidence and a clone must inherit all fields from the same row.
    fresh = [cell(t, "v") for t in ("lo", "hi", "origin", "opaque")]
    form = [cell(t, "v") for t in ("formRow", "formKind", "formA", "formB", "identity")]
    def reject_empty(row):
        return ["if", ["!", row], [["do", call("error", ["text", "proof-budget"])]], []]

    require(bodies["interval"] == [
        ["var", "v", call("storeRow", "top", 32767)], reject_empty("v"),
        ["do", call("startForm", *form, "v")], ["do", call("clearTerms", terms("v"))],
        ["var", "width", call("initInterval", *fresh, "a", "b", "mode")],
        ["do", call("arbitrary", "axes", cell("opaque", "v"),
                    cell("delta", ["+", ["*", "v", 16], ["%", at("axes"), 16]]), "width")], ["return", "v"]],
        "interval: stale symbolic row")
    require(bodies["copyVal"] == [
        ["var", "b", call("reserveCopy", "top", "a", "requested")], reject_empty("b"),
        reset_form("b", at("formRow", "a")),
        ["do", call("copyTag", *fields("identity", "opaque"))],
        ["do", call("copyRange", *fields("lo", "hi", "origin"))],
        ["do", call("copyTerms", terms("b"), terms("a"))], ["return", "b"]],
        "copyVal: mixed symbolic rows")
    a, b = at("opaque", "a"), at("opaque", "b")
    # The proof may follow just one pair of older operands at a time.
    # Always match the original operation, including its orientation.
    def chain(op, first, *rest):
        for expr in rest:
            first = [op, first, expr]
        return first

    scratch = chain("&&", ["==", "plan", 3], at("facts"), ["<", at("top"), 32767],
                    call("subtractionFits", at("lo", "a"), at("hi", "b")),
                    call("subtractionFits", at("hi", "a"), at("lo", "b")))
    # Project a difference using one fixed operand per step. Both passes
    # have to end, and a bound query must discharge its sign before using
    # ordinary equality on the two remaining rows.
    def recognized(tag, operators):
        return chain("||", *[["==", tag, ["text", op]] for op in operators])

    minus = ["!=", "tag", ["text", "+"]]
    direction = call("subtractShift", "signedRow", minus, "fixed")
    constant = at("lo", ["?:", "fixed", "rhsRow", "lhsRow"])
    step = [
        ["set", "total", call("advanceShift", cell("termCount", 1), "total", constant, direction)],
        stop(["==", "total", str(-(1 << 63))])]
    select = [
        ["var", "lhsRow", at("formA", "root")], ["var", "rhsRow", at("formB", "root")],
        ["var", "fixed", ["==", *bounds("rhsRow")]],
        ["set", "next", call("shiftRow", "signedRow", minus, "lhsRow", "rhsRow",
                             ["==", *bounds("lhsRow")], "fixed")],
        ["if", "next", step, []]]
    visit = [
        ["var", "root", at("formRow", call("abs", "signedRow"))],
        ["var", "tag", at("formKind", "root")], ["var", "next", 0],
        ["if", recognized("tag", ("+", "-", "neg")), select, []],
        ["if", "next", [["set", "signedRow", "next"]], [
            ["if", ["!", "pass"], [["set", "first", "signedRow"], ["set", "signedRow", ["-", "b"]]], []],
            ["set", "pass", ["+", "pass", 1]]]]]
    shift = [
        stop(["==", "request", -3]),
        ["var", "signedRow", "a"], ["var", "first", 0], ["var", "total", 0], ["var", "pass", 0],
        ["while", ["<", "pass", 2], visit],
        ["set", "proof", call("shiftPair", "a", "b", "first", "signedRow", "request", "total", "proof")],
        ["set", "request", 0], ["set", "a", call("abs", "first")], ["set", "b", call("abs", "signedRow")]]
    x_kind, y_kind = at("formKind", "x"), at("formKind", "y")
    eligible = ["&&", ["&&", x_kind, ["==", x_kind, y_kind]], call("mathOp", x_kind)]
    shared = call("sharedOperand", call("byte", x_kind, 0),
                  *[call("sameTermOperand", x, y, -1) for x, y in VALUE_PAIRS["sameTermOperand"]])
    fields = [at("form"+side, root) for root in ("x", "y") for side in ("A", "B")]
    match = [
        ["set", "pair", shared],
        ["if", "pair", [
            ["set", "a", call("operandRow", "pair", 1, "a", *fields)],
            ["set", "b", call("operandRow", "pair", -1, "b", *fields)]], []]]
    probe = [
        ["var", "direct", initial_order(0)],
        stop(["||", ["!=", "direct", 3], ["==", "request", -1]], ["?:", "direct", 0, "proof"]),
        ["var", "linear", ["&&", ["!", a], ["!", b]]],
        stop(["&&", "linear", call("sameTerms", terms("a"), terms("b"))],
             ["?:", ["==", at("origin", "a"), at("origin", "b")], "proof", 0]),
        ["var", "plan", call("operandProbe", "request", at("termCount"), at("termCount", 1), at("orderCount", 2), "linear")],
        stop(["!", "plan"]),
        ["var", "before", at("steps")], ["var", "side", ["?:", [">=", "plan", 2], call("knownOrder", "a", "b", 1), 3]],
        ["do", call("chargeProbe", cell("termCount", 1), ["-", at("steps"), "before"], at("facts"))],
        stop(["==", "side", 0], "proof"),
        ["if", scratch, [
            ["var", "saved", at("top")], ["var", "diff", call("add", "a", "b", -1, 1)],
            ["var", "equal", ["==", call("classifyOffset", *bounds("diff")), 1]],
            ["set", at("top"), "saved"], stop("equal", "proof")], []],
        ["var", "x", at("formRow", "a")], ["var", "y", at("formRow", "b")],
        ["if", eligible, match, []]]
    probe = [["var", "pair", 0], ["if", ["<=", "request", 0], probe, []], ["if", ["!", "pair"], shift, []]]
    require(bodies["sameTermOperand"] == [pair_scan(), ["var", "proof", 1], ["while", ["&&", ["&&", "a", "b"], "proof"], probe], ["return", 0]],
        "sameTermOperand: unproved operand equality")

    # The original form feeds cancellation and division. Only a lookup
    # key may turn a multiplication into a repeated addition.
    product = ["==", "k", ["text", "*"]]
    plus = ["==", "k", ["text", "+"]]
    stored_width = recognized(at("formKind", "ownerId"), ("join", "span"))
    require(bodies["arithmeticTerm"][0] == ["if", ["==", "k", ["text", "#"]], [
        ["set", "v", length_row("a")], ["var", "ownerId", at("formRow", "a")],
        ["if", stored_width, [
            ["var", "width", call("copyVal", at("joinSize", "ownerId"), 0)],
            ["do", call("narrow", cell("lo", "width"), cell("hi", "width"), *bounds("v"))],
            ["return", call("refineOrder", "width")]], []]], []], "incorrect text length or stored width")
    term = bodies["arithmeticTerm"][1:]
    skip = ["&&", ["&&", ["!", at("opaque", "v")], ["!=", "k", ["text", "whole"]]], ["!=", "k", ["text", "%"]]]
    # Compose only a previous live owner's offset. The sentinel disables
    # the filter, even when it arose in the first subtraction.
    minus_key = ["!=", "k", ["text", "+"]]
    live = [">=", "prev", 0]
    parent = at("termBase", "prev")
    chosen = at("lo", ["?:", "fixed", "b", "a"])
    signed = call("subtractShift", "v", minus_key, "fixed")
    summary = [
        ["var", "total", at("termCount")], ["var", "base", 0], ["var", "offset", 0],
        ["if", recognized("k", ("+", "-", "neg")), [
            ["var", "fixed", ["==", *bounds("b")]],
            ["var", "source", call("shiftRow", "v", minus_key, "a", "b", ["==", *bounds("a")], "fixed")],
            ["if", "source", [
                ["var", "owner", at("identity", call("abs", "source"))],
                ["set", "offset", call("shiftTotal", 0, chosen, signed)],
                ["var", "prev", ["-", "total", 1]],
                ["while", ["&&", live, ["!=", at("termValue", "prev"), "owner"]], [["set", "prev", ["-", "prev", 1]]]],
                ["if", chain("&&", live, parent, ["!=", "offset", str(-(1 << 63))]), [
                    ["set", "offset", call("shiftTotal", "offset", at("termOffset", "prev"), ["<", "source", 0])],
                    ["set", "owner", parent]], []],
                ["set", "base", call("shiftBase", "source", "owner", "offset")]], []]], []]]
    normalization = [
        stop(["||", ["<=", "v", "a"], ["<=", "v", "b"]], "v"),
        ["do", call("recordOperands", cell("formA", "v"), cell("formB", "v"), "v", "a", "b",
                    cell("formRow", "v"), cell("formKind", "v"), "k")],
        stop(["||", ["!=", at("identity", "v"), "v"], skip], "v"),
        ["var", "twice", call("doubleOperand", product, *bounds("a"), *bounds("b"))],
        ["if", "twice", [["set", "k", ["text", "+"]],
                         ["set", "a", ["?:", ["==", "twice", 1], "a", "b"]], ["set", "b", "a"]], []],
        *summary, ["var", "i", "total"]]
    require(term[:len(normalization)] == normalization, "arithmeticTerm: incorrect normalization")

    def paired(x, y):
        return (call("sameTermOperand", at("termA", "i"), x, "direct"),
                call("sameTermOperand", at("termB", "i"), y, "direct"))

    head = call("byte", "k", 0)
    both = ["&&", *paired("a", "b")]
    crossed = chain("&&", ["!", "aligned"], call("exchangeable", head), *paired("b", "a"))

    def is_width(row):
        return ["==", at("formKind", at("formRow", row)), ["text", "#"]]

    either_length = ["||", ["==", "k", ["text", "#"]], ["&&", ["&&", plus, is_width("a")], is_width("b")]]
    inherited = ["do", call("narrow", cell("lo", "v"), cell("hi", "v"), *bounds(at("identity", "v")))]
    match = [["var", "aligned", both],
             ["var", "found", call("shareTerm", cell("identity", "v"), at("termValue", "i"),
                                   at("termOp", "i"), "k", head, "aligned", crossed)],
             ["if", "found", [["if", either_length, [inherited], []], ["return", call("refineOrder", "v")]], []]]
    slots = [cell(t, "total") for t in ("termOp", "termA", "termB", "termValue")]
    different = call("differentShifts", "base", at("termBase", "i"), "offset", at("termOffset", "i"))
    eligible = ["&&", ["==", at("termOp", "i"), "k"], ["||", ["!", "base"], ["!", different]]]
    require(term[len(normalization):] == [
        ["var", "direct", ["-", call("probeLimit", at("termCount", 1), at("orderCount", 2))]],
        ["while", "i", [["set", "i", ["-", "i", 1]], ["if", eligible, match, []],
                        ["if", ["&&", ["!", "i"], "direct"],
                         [["set", "direct", 0], ["set", "i", "total"]], []]]],
        ["if", ["&&", ["<", "total", 96], ["!=", *bounds("v")]], [["do", call("storeTerm", *slots, "k", "a", "b", "v")],
                               ["set", at("termBase", "total"), "base"], ["set", at("termOffset", "total"), "offset"],
                               ["set", at("termCount"), call("nextIndex", "total", 97)]], []],
        ["return", "v"]], "arithmeticTerm: incorrect term pairing")

    # Each pass checks ownership afresh. A second product can only
    # come from the other operand of a sum, never a difference.
    def refined(row):
        return call("refine", call("copyVal", row, 0), "at")

    args = next(p["args"] for p in procedures if p["proc"] == "unpackDigit")
    unpack = bodies["unpackDigit"]
    zero = constant_row(0)
    minus = ["==", "k", ["text", "-"]]
    lookup = [["var", "direct", at("formRow", "product")], ["var", "owner", at("identity", "product")],
              ["var", "root", call("digitForm", "direct", "owner", at("identity", "direct"),
                                   at("identity", "owner"), at("formKind", "direct"))],
              ["var", "k", at("formKind", "root")], ["var", "a", at("formA", "root")],
              ["var", "b", at("formB", "root")]]
    double = [["var", "partId", call("doubleDivision", *bounds("y"), call("sameTermOperand", "a", "b", 0),
                                     "modulo", "a")], stop(["<", "partId", 0], zero), stop("partId", refined("partId"))]
    split = [["set", "minus", minus],
             ["if", ["&&", ["&&", ["!", "minus"], ["==", at("lo", "y"), 2]], ["==", at("hi", "y"), 2]], double, []],
             ["set", "retry", ["?:", "minus", 0, "a"]], ["set", "product", "a"], ["set", "digitRow", "b"]]
    require(args == ["x", "y", "modulo", "at"] and unpack[:4] == [
        ["var", "product", "x"], ["var", "digitRow", 0], ["var", "retry", 0], ["var", "minus", 0]] and
        unpack[4][:2] == ["while", "product"] and unpack[4][2][:6] == lookup and
        unpack[4][2][6][:3] == ["if", ["&&", ["!", "digitRow"], ["||", plus, minus]], split],
        "unpackDigit: incorrect dividend or doubling evidence")

    # Only a matched factor permits cancellation. A nonzero adjustment
    # gives an exact multiple. Otherwise the signed residual must fit.
    left = ["&&", ["!", "rightMatches"], call("sameTermOperand", "a", "y", 0)]
    limit = call("min", *(call("remainderBound", v) for v in bounds("y")))
    fits = call("residualFits", *bounds("product"), *bounds("digitRow"), limit, "minus")
    amount = call("digitShift", *bounds("y"), *bounds("digitRow"), call("sameTermOperand", "digitRow", "y", -1))
    shift = ["?:", "digitRow", call("signedShift", amount, "minus", *bounds("otherFactor")), 0]
    exact = ["||", ["!", "digitRow"], "shift"]
    shifted = call("copyVal", call("add", "r", constant_row("shift"), 0, "at"), 0)
    recover = [stop(["&&", "modulo", exact], zero),
               ["var", "r", refined(["?:", "modulo", "digitRow", "otherFactor"])],
               ["return", ["?:", "shift", shifted, ["?:", ["&&", "modulo", "minus"], call("add", zero, "r", -1, "at"), "r"]]]]
    factors = [["var", "rightMatches", call("sameTermOperand", "b", "y", 0)],
               ["var", "otherFactor", call("remainingFactor", "a", "b", "rightMatches", left)],
               ["if", "otherFactor", [["var", "shift", shift], ["if", ["||", exact, fits], recover, []]], []]]
    attempt = [["if", product, factors, []], ["set", "product", ["?:", "retry", "digitRow", 0]],
               ["set", "digitRow", "retry"], ["set", "retry", 0]]
    branch = ["if", ["&&", ["!", "digitRow"], ["||", plus, minus]], split, attempt]
    require(unpack[4:] == [["while", "product", lookup + [branch]], ["return", 0]],
            "unpackDigit: incorrect factor or residual evidence")

    def kind(row, text):
        return ["==", at("formKind", row), ["text", text]]

    def same_value(a, b):
        return call("sameTermOperand", a, b, 0)

    def checked(value):
        return call("checked", value, "at")

    # Recover only an operand of the actual sum or difference. The
    # second pass swaps the roles of the input rows, not the operator.
    is_sum = kind("inner", "+")
    is_difference = ["||", kind("inner", "-"), kind("inner", "neg")]
    first, second = at("formA", "inner"), at("formB", "inner")
    hit_a = ["&&", ["&&", ["!", "hitB"], ["%", "plan", 2]], same_value(first, "outside")]
    recover_sum = [
        ["var", "inner", ["?:", "side", "right", "left"]], ["var", "outside", ["?:", "side", "a", "b"]],
        ["var", "plan", call("reversePlan", is_sum, is_difference, plus, "side")],
        ["var", "hitB", ["&&", [">=", "plan", 2], same_value(second, "outside")]],
        ["var", "recovered", ["?:", ["!", "plan"], 0,
                              call("reverseSum", first, second, is_sum, plus, "side", hit_a, "hitB")]],
        stop("recovered", refined("recovered")), ["set", "side", ["+", "side", 1]]]
    complement = ["&&", ["||", kind("right", "%"), kind("right", "whole")],
                  same_value("a", at("formA", "right"))]
    match = ["&&", kind("whole", "whole"), kind("rest", "%")]
    for field in ("formA", "formB"):
        match = ["&&", match, same_value(at(field, "whole"), at(field, "rest"))]
    # Any affine product must complete before publishing the signed
    # bounds. Copy an aliased result before changing either endpoint.
    products = [call("productFits", x, y) for x in bounds("a") for y in bounds("b")]
    safe = products[0]
    for guard in products[1:]:
        safe = ["&&", safe, guard]
    differences = ["&&", *(call("subtractionFits", x, y) for x, y in zip(bounds("a"), reversed(bounds("b"))))]
    affine = ["?:", ["==", "k", ["text", "*"]], ["?:", safe, call("multiply", "a", "b", "at", 0), 0],
              ["?:", differences, call("add", "a", "b", -1, "at"), 0]]
    radius = call("max", *(call("remainderBound", x) for x in bounds("d")))
    residue = kind("pair", "whole")
    alias = ["||", ["==", "v", "a"], ["==", "v", "b"]]
    corners = at("cornerRange"), at("cornerRange", 1)
    require(bodies["rejoinParts"] == [
        ["var", "left", at("formRow", "a")], ["var", "right", at("formRow", "b")],
        ["var", "side", ["?:", "pair", 2, 0]], ["while", ["<", "side", 2], recover_sum],
        ["if", plus, [["var", "whole", ["?:", kind("left", "%"), "right", "left"]],
                      ["var", "rest", ["?:", ["==", "whole", "left"], "right", "left"]],
                      ["return", ["?:", match, refined(at("formA", "whole")), 0]]], []],
        stop(["&&", ["!", "pair"], ["!", complement]]), ["set", "pair", ["?:", "pair", "pair", "right"]],
        ["var", "n", at("formA", "pair")], ["var", "d", at("formB", "pair")], ["var", "v", affine],
        ["do", call("multipleRange", "cornerRange", *bounds("n"), radius, residue)],
        ["set", "v", ["?:", ["!", "v"], call("interval", *corners, 0), ["?:", alias, call("copyVal", "v", 0), "v"]]],
        ["do", call("narrow", cell("lo", "v"), cell("hi", "v"), *corners)],
        ["return", call("arithmeticTerm", "v", ["?:", residue, ["text", "%"], ["text", "whole"]], "n", "d")]],
        "rejoinParts: incorrect operand recovery")

    # Check the original box and both signed exceptions before any
    # recovery. Only intersect a fresh quotient, never the source row.
    bad_zero = ["==", "safety", -1]
    issue = call("issue", at("loc", "e"), ["?:", bad_zero, ["text", "division-by-zero"], ["text", "overflow"]],
                 ["?:", bad_zero, ["text", "divisor may be zero"], ["text", "division"]])
    limits = ("xl", "xh", "yl", "yh")
    same = ["&&", call("excludesZero", "yl", "yh"), ["!", call("knownOrder", "x", "y", 0)]]
    narrow = call("narrow", ["slice", "lo", "exactRow", 1], ["slice", "hi", "exactRow", 1], division_end(0), division_end(2))
    require(bodies["divide"][:10] == [
        *[["var", name, source] for name, source in zip(limits, (*bounds("x"), *bounds("y")))],
        ["var", "safety", call("divisionSafety", *limits, same, at("activeWidth"))],
        ["if", ["<", "safety", 0], [["do", issue]], []],
        ["var", "modulo", ["==", at("op", "e"), ["text", "%"]]],
        stop("safety", constant_row(["?:", ["==", "safety", 1], ["!", "modulo"], division_end("modulo")])),
        ["var", "exactRow", call("unpackDigit", "x", "y", "modulo", at("loc", "e"))],
        ["if", "exactRow", [["if", ["!", "modulo"], [["do", narrow]], []], ["return", "exactRow"]], []]],
        "divide: missing or incorrect division guard")

    base = ["*", "e", 8]
    square = ["&&", ["&&", ["&&", ["==", at("op", "a"), ["text", "*"]],
               ["==", at("op", "b"), ["text", "id"]]],
               call("identical", at("child", ["*", "a", 8]), "b")],
              call("identical", at("child", ["+", ["*", "a", 8], 1]), "b")]
    rem = call("interval", call("remainderRange", "xl", "yl", "yh", 0), call("remainderRange", "xh", "yl", "yh", 1), 0)
    quotient = call("interval", division_end(0), division_end(2), 0)
    require(bodies["divide"][10:] == [
        ["var", "a", at("child", base)], ["var", "b", at("child", ["+", base, 1])],
        ["var", "square", square],
        ["var", "mode", call("divisionMode", *limits, "modulo", "square")],
        stop(["==", "mode", 3], ["?:", "modulo", "x", constant_row(0)]),
        ["return", ["?:", ["==", "mode", 4], rem, ["?:", ["==", "mode", 5], "x", ["?:", ["==", "mode", 1], "y", quotient]]]]],
        "divide: incorrect division or remainder range")

    def partial(condition, form, other):
        divisor = "endsA" if form == "a" else "endsB"
        return ["if", condition, [["set", "partial",
            call("partialProduct", at("formA", form), *bounds(divisor), *bounds(other),
                 call("knownOrder", other, divisor, 0))]], []]

    # Validate both original operands before any inverse law is used.
    left_match = ["&&", "leftQuotient", same_value("endsA", "y")]
    right_match = ["&&", ["&&", ["!", "matchedLeft"], "rightQuotient"],
                   same_value("endsB", "x")]
    mul = [
        ["var", "leftQuotient", kind("a", "/")], ["var", "rightQuotient", kind("b", "/")],
        ["var", "matchedLeft", left_match],
        ["var", "pair", call("quotientPair", "a", "b", "leftQuotient", "rightQuotient",
                             "matchedLeft", right_match)],
        stop("pair", checked(call("rejoinParts", "k", "x", "y", "at", "pair"))),
        ["var", "partial", 0], partial("leftQuotient", "a", "y"),
        partial(["&&", ["!", "partial"], "rightQuotient"], "b", "x"),
        ["return", checked(call("arithmeticTerm", call("multiply", "x", "y", "at", "partial"), "k", "x", "y"))]]
    mod = ["==", "k", ["text", "%"]]
    division = [
        ["var", "value", call("divide", "e", "x", "y")],
        ["var", "whole", kind("a", "whole")],
        ["var", "original", call("divisionSource", "x", at("formA", "a"), "whole",
                                 ["&&", "whole", same_value("endsA", "y")], mod)],
        stop(["!", "original"], zero),
        stop(["||", ["<=", "value", "x"], ["<=", "value", "y"]], checked("value")),
        ["return", checked(call("arithmeticTerm", "value", "k", "original", "y"))]]
    nonzero = ["||", ["!=", at("lo", "y"), 0], ["!=", at("hi", "y"), 0]]
    combine = ["||", plus, ["&&", ["!", call("sameTermOperand", "x", "y", -1)], nonzero]]
    addition = [["if", combine, [["var", "joined", call("rejoinParts", "k", "x", "y", "at", 0)],
                                stop("joined", checked("joined"))], []], stop("grouped", "grouped"),
                ["return", checked(call("arithmeticTerm", call("add", "x", "y", ["?:", plus, 1, -1], "at"),
                                        "k", "x", "y"))]]
    negative = [["var", "inner", at("formRow", "x")],
                stop(kind("inner", "neg"), checked(refined(at("formB", "inner")))),
                ["var", "zero", zero],
                ["return", checked(call("arithmeticTerm", call("add", "zero", "x", -1, "at"), "k", "zero", "x"))]]
    base = ["*", "e", 8]
    require(bodies["symbolic"][10] == ["var", "x", symbolic_left()] and
            bodies["symbolic"][14:] == [
        ["if", ["==", "k", ["text", "#"]], [["return", length_term("x", "k")]], []],
        ["if", ["==", "k", ["text", "neg"]], negative, []],
        ["var", "y", call("symbolic", at("child", ["+", base, 1]), "frame", 0)],
        loop_probe_answer(), *join_expression(), ["if", ["||", plus, minus], addition, []], ["if", product, mul, []],
        ["if", ["||", ["==", "k", ["text", "/"]], mod], division, []],
        text_comparison(),
        ["return", constant_row(call("compareReads", "x", "y", "k", "at", "e", "demand"))]],
        "symbolic: inconsistent arithmetic evidence")


def check_edge_index(procedures):
    """Tie the proved one-cell operations to the exact list, key and marker."""
    from prove_runtime import require
    bodies = {p["proc"]: operations(p["body"]) for p in procedures if p["proc"] in EDGE_PROCEDURES}
    require(bodies.keys() == set(EDGE_PROCEDURES), "missing dependency procedure")
    require(next(p["args"] for p in procedures if p["proc"] == "bindName") == ["e", "f", "ctx", "expected"]
            and {p["proc"] for p in procedures if "bindName" in p["uses"]} ==
            {"resolve", "visit", "bindFlow", "bindUpdate", "bindName"}, "bindName: incorrect expression clients")

    def guard(condition, action):
        return ["if", condition, [action], []]

    def fail(code):
        return ["do", call("error", ["text", code])]

    def take(token):
        return call("readWord", ["text", token])

    def need(token):
        return ["do", call("need", ["text", token])]

    # Parsing can resume after a lookup. Invalidate the cached statement
    # before overwriting its positions and reserve a zero terminator.
    require(bodies["edges"] == [
        need("["), ["var", "base", call("nextIndex", at("edgeTop"), 65536)],
        guard(["!", "base"], fail("limit")), ["var", "i", "base"],
        ["if", ["!", take("]")], [
            ["set", at("edgeWindow"), 0], ["var", "more", 1],
            ["while", "more", [
                ["var", "name", call("readWord", -2)],
                ["set", "i", call("declareEdge", cell("edgeIndex", "name"), cell("edge", "i"), "base", "i", "name")],
                guard(["<", "i", 0], ["do", call("issue", call("row", "currentToken"), ["text", "duplicate"], "name")]),
                guard(["!", "i"], fail("limit")), ["set", "more", take(",")]]],
            need("]")], []],
        ["return", call("finishEdges", "edgeTop", "base", "i", at("edge", "i"), at("seen", "i"))]],
        "edges: wrong declaration position")

    key = at("edge", "stop")
    require(bodies["has"] == [
        ["var", "d", "list"],
        ["while", [">", "d", 0], [
            ["set", "d", call("scanEdge", "list", "d", at("edge", "d"), "name", at("seen", "d"), at("edgeWindow", "owner"))]]],
        ["var", "stop", call("edgeStart", "d", "list")],
        ["while", key, [["set", "stop", call("indexEdge", cell("edgeIndex", key), "owner", "stop")]]],
        ["var", "k", call("indexedEdge", at("edgeIndex", "name"), "owner", "list", "edgeWindow", "d", "stop")],
        ["var", "hit", call("recordDependency", cell("seen", "k"), at("edge", "k"), "name", "reference", "k", "list")],
        ["return", ["?:", ["<", "hit", 0], call("issue", "at", call("edgeFault", "hit"),
              ["?:", "name", "name", at("edge", "k")]), "hit"]]], "has: incorrect dependency window or marker")
    # Only the two reverse lookups may search without recording a marker.
    direct = ["?:", at("spec", "i"),
              ["&&", "ruleId", call("has", at("uses", at("spec", "i")), at("contract", "f"), 1, -1, 1)],
              call("has", at("uses", "i"), "name", 1, -1, 1)]
    context = bodies["context"]
    require(context[0] == ["var", "f", at("fnIndex", "name")] and
            context[6] == ["var", "ruleId", at("spec", "f")] and
            context[11] == ["var", "list", at("uses", ["?:", "ruleId", "ruleId", "f"])] and
            context[-2][2][0] == ["var", "direct", direct], "context: incorrect reverse dependency lookup")
    callers = {p["proc"]: [s[1:] for s in graph_statements(p["body"]) if "has" in s[0]]
               for p in procedures if "has" in p["uses"]}
    require(callers.pop("context", []) == [["var", "direct", direct]] and
            callers.keys() == {"bindBuffers", "checkProcExpr", "checkBlock", "checkProcs", "visit",
                               "resolve", "bindFlow", "bindName"},
            "has: incorrect dependency clients")
    marker = call("referenceMark", "ctx", ["!=", "g", 0], at("slot", "e"))
    for caller, sites in callers.items():
        for statement in sites:
            request = statement[-1]
            allowed = (marker, at("spec", "g")) if caller == "bindName" else (0, 1)
            require(statement[:-1] in (["do"], ["var", "idx"]) and request[:2] == ["call", "has"] and
                    len(request) == 7 and request[5] in allowed, caller + ": incorrect reference or dependency")
    # No statement, contract, data-flow node or loop clause may close
    # a different list. The check must stay directly in its own block.
    def close(table, index, line):
        return ["do", call("has", at(table, index), 0, line, 0, int(table == "uses"))]

    def closures(block):
        return [s for s in block if s[0] == "do" and s[1][:2] == ["call", "has"] and s[1][3] == 0]

    for name, loop, table, index, line in (
            ("resolve", 4, "uses", "s", at("intentLine", "s")),
            ("checkBlock", 1, "deps", "i", at("stLine", "i"))):
        block = bodies[name][loop]
        test = "i" if index == "i" else ["<=", "f", at("nf")]
        require(block[:2] == ["while", test] and closures(block[2]) == [close(table, index, line)],
                name + ": wrong dependency closure")
    bind = flow_body(bodies)
    require(closures(bind) == [["do", call("has", "list", 0, "at", 0, 0)]], "bindFlow: wrong dependency closure")
    clauses = [s[2] for s in bind if s[:2] == ["if", ["==", "k", ["text", "while"]]]]
    require(clauses == [loop_closures()],
            "bindFlow: wrong loop dependency closure")
    # checkProcs closes raw uses inside a conditional, checked in full below.
    check_scope_index(bodies)
    check_flow_links(bodies)


def flow_body(bodies):
    """The cached local prefix and dependency list must belong to this frame and statement."""
    from prove_runtime import require
    flow = bodies["bindFlow"]
    require(len(flow) == 4 and flow[:2] == [["var", "exits", 0], ["var", "start", ["*", "f", 64]]]
            and flow[2][:2] == ["while", "i"] and flow[3] == ["return", "exits"]
            and flow[2][2][:2] == [["var", "at", at("stLine", "i")], ["var", "list", at("deps", "i")]],
            "bindFlow: wrong dependency closure or frame")
    return flow[2][2]


def loop_closures():
    # Type errors terminate at the header before the edge set can be closed.
    result = []
    for prefix, detail in (("inv", "invariant"), ("rank", "decreases")):
        deps = at(prefix + "Deps", "i")
        predicate = call("bindName", at(prefix + "Expr", "i"), "f", ["-", -1, deps], 0)
        fault = call("issue", "at", ["text", "type"], ["text", detail])
        outcomes = ("at", fault) if prefix == "inv" else (fault, "at")
        result.append(["do", call("has", deps, 0, ["?:", predicate, *outcomes], 0, 0)])
    return result


def begin_binding():
    return ["var", "transfer", call("beginBinding", cell("orderedUse", "f"), "flowScope", "n", "k", cell("scopeAt", "i"))]


def write_permission(expr, *, indexed=False):
    descriptor = at("target", expr)
    status = at("accessState", at("slot", expr))
    error, denied = ["text", "read-only"], ["!", "allowed"]
    if indexed:
        descriptor = ["?:", at("extent", descriptor), descriptor, 0]
        count = ["?:", [">=", "d", STATEMENT_ROWS], at("updateCount", ["-", "d", STATEMENT_ROWS]), 0]
        access = call("requireWrite", "loanCount", "d", count, status)
        line, code = ["?:", "d", at("loc", expr), "at"], ["?:", "d", error, ["text", "immutable"]]
    else:
        count = at("updateCount", call("formalPosition", "d"))
        access = call("outputAccess", "loanCount", "d", count, status,
                      at("varLo", "d"), at("varHi", "d"), at("varLo", parameter_row("p")), at("varHi", parameter_row("p")))
        denied = ["!=", "allowed", 1]
        line = at("loc", ["?:", "allowed", "e", expr])
        code = ["?:", "allowed", ["text", "array-range"], error]
    return [["var", "d", descriptor],
            ["var", "allowed", access],
            ["if", denied, [["do", call("issue", line, code, at("val", expr))]], []]]


def target_binding():
    # Invalid resource names fail before has. Valid local arrays always
    # require the edge, including a repeated seal or a released binding.
    slot = call("localIndex", ["slice", "local", "start", 64],
                "n", "subject", at("nameSlots", ["/", "subject", 2]))
    transition = call("transition", cell("slot", "l"), cell("target", "l"), "accessState", "declSlot",
                      slot, "transfer", ["==", "k", ["text", "seal"]])
    named = [["var", "subject", at("val", "l")], ["var", "fault", transition],
             ["if", ["&&", "transfer", at("target", "l")],
              [["do", call("has", "list", "subject", "at", 1, 0)]], []],
             ["if", "fault", [["do", call("issue", "at", call("bindingFault", "fault"), "subject")]], []]]
    resource = ["do", call("issue", "at", ["text", "resource"], ["text", "array name required"])]
    indexed = [["if", "transfer", [resource], []],
               ["do", call("bindName", "l", "f", ["-", -1, "list"], 0)], *write_permission("l", indexed=True)]
    return [["var", "value", at("rhs", "i")], ["var", "l", ["?:", "transfer", "value", at("lhs", "i")]],
            ["if", "l", [["if", ["==", at("op", "l"), ["text", "id"]], named, indexed]], []]]


def check_flow_links(bodies):
    """Tie the signed sibling links to the interpreter, emitted C and native cache keys."""
    from prove_runtime import require

    def live(node):
        return call("executable", node, at("statementAfter", node))

    def tag(kind):
        return ["==", "k", ["text", kind]]

    following = at("after", "point")
    require(bodies["resolve"][:3] == [
        ["do", call("link")], ["var", "point", at("stTop")],
        ["while", "point", [
            ["do", call("markStatement", cell("statementAfter", "point"), "point", following,
                at("statementAfter", following), at("action", "point"),
                ["text", "assert"], ["text", "seal"], ["text", "release"])],
            ["set", "point", ["-", "point", 1]]]]], "resolve: wrong annotation chain")
    after, yes, no = at("after", "i"), at("yes", "i"), at("no", "i")
    bind = flow_body(bodies)
    kind = ["var", "k", at("action", "i")]
    require(len(bind) == 23 and bind[2:6] == [
        ["if", "exits", [["do", call("issue", "at", ["text", "dead-node"], at("fnName", "f"))]], []],
        kind,
        ["if", tag("do"), [["do", call("issue", "at", ["text", "unused-result"], ["text", "call"])]], []],
        begin_binding()] and bind[-3:] == [
        ["var", "resume", call("planFlow", cell("statementAfter", "i"), "i", live(after), "tail", tag("while"))],
        ["set", "exits", ["?:", "branch", call("bindBranches", "f", "i", "n", "depth", "used", "resume"), tag("return")]],
        ["set", "i", after]],
        "bindFlow: wrong flow continuation")
    # The checked exchange reuses the entry row only after the left arm.
    # A deeper recursive call must never overwrite that row.
    branch = bodies["bindBranches"]
    pos = call("accessRow", "depth", "j")
    saved, active = cell("entryState", pos), cell("accessState", "j")
    reset = ["set", "j", "first"]
    cursor = ("j", "first", "n")

    def walk(step, *actions):
        return ["while", ["<", "j", "n"], [["set", "j", step], *actions]]

    def arm(name, edge):
        return ["var", name, call("bindFlow", "f", at(edge, "i"), "n", ["+", "depth", 1], "used", "resume")]

    failure = ["do", call("issue", at("stLine", "i"), ["text", "state-merge"], at("local", ["-", "j"]))]
    require(branch == [
        ["var", "first", at("arity", "f")], ["var", "j", "first"], walk(call("saveAccess", saved, active, 0, *cursor)),
        ["var", "prior", at("loanCount")], arm("left", "yes"),
        ["set", at("loopKind", "i"), call("loopPlan", "prior", at("loanCount"), "left")],
        reset, walk(call("saveAccess", saved, active, 1, *cursor)), arm("right", "no"),
        reset, walk(call("mergeAccess", at("entryState", pos), active, "left", "right", *cursor, "f"),
                    ["if", ["<", "j", 0], [failure], []]),
        ["return", ["&&", "left", "right"]]], "bindBranches: incorrect state transfer")
    require(bind[9:12] == target_binding(), "bindFlow: incorrect target selection")
    predicate = ["||", "branch", tag("assert")]
    expected = ["?:", ["==", "width", -1048577], "i", 0]
    check_value = ["!=", call("bindName", "value", "f", ["-", -1, "list"], expected), predicate]
    require(bind[15:18] == [["var", "branch", call("localGate", "writeRoot", "i", "k", "width", at("op", "l"))],
        ["if", ["!", "transfer"], [
            ["if", check_value, [["do", call("issue", "at", ["text", "type"], "k")]], []],
            ["set", at("writeRoot"), 0]], []],
        ["do", call("has", "list", 0, "at", 0, 0)]], "bindFlow: wrong call update context")
    require(bind[19] == ["if", tag("while"), loop_closures(), []], "bindFlow: wrong loop binding")

    body, step = at("body", "f"), at("stepId", "f")
    roots = [["var", "head", live(body)],
        ["return", call("initBody", cell("stepId", "f"), body, "head", at("rhs", "head"),
                        at("nodeExpr", at("order", ["*", "f", 32])))]]
    base, count = ["*", "f", 32], at("nodeCount", "f")
    slot = call("dataSlot", "frame", at("arity", "f"), "f", "n", count)
    publish = call("publishPure", cell("stepId", "f"), cell("env", slot), at("evalValue", "e"),
                   count, ["slice", "order", base, 32], "f")
    require(bodies["nextRoot"][2:4] == [
        ["var", "i", step], ["if", ["!", body], [
            ["var", "n", at("order", ["+", base, "i"])], ["var", "next", publish],
            ["return", ["?:", "next", at("nodeExpr", "next"), 0]]], []]],
        "nextRoot: incorrect result slot or schedule")
    require(bodies["nextRoot"][:2] == [
        ["var", "guard", at("pre", at("spec", "f"))],
        ["if", ["||", ["!", "e"], ["==", "e", "guard"]], [
            ["if", ["&&", ["!", "e"], "guard"], [["return", "guard"]], []],
            ["if", ["&&", "e", ["!", at("evalValue", "e")]], [["do", call("issue", at("fnLine", "f"),
                ["text", "precondition"], at("contract", "f"))]], []], *roots], []]]
        and bodies["nextRoot"][4:] == [
            ["var", "l", at("lhs", "i")],
            ["if", ["&&", ["&&", "l", ["==", "e", at("rhs", "i")]], ["==", at("op", "l"), ["text", "at"]]],
             [["return", at("child", ["*", "l", 8])]], []],
            ["return", call("stepFlow", "f", "i", "frame", "l")]], "nextRoot: incorrect statement root")
    require(bodies["stepFlow"][:5] == [kind, ["if", tag("return"), [["return", 0]], []],
        ["var", "x", at("evalValue", at("rhs", "i"))], ["var", "next", at("statementAfter", "i")],
        ["if", ["||", tag("if"), tag("while")], [
            ["var", "start", ["?:", "x", yes, no]], ["var", "branch", live("start")],
            ["set", "next", ["?:", "branch", "branch", ["?:", ["&&", tag("while"), "x"], "i", "next"]]]], []]]
        and bodies["stepFlow"][6:] == [["set", step, "next"],
            ["return", ["?:", "next", at("rhs", "next"), call("error", ["text", "missing-return"])]]],
        "stepFlow: wrong branch or fall-through")
    emit = bodies["emitFlow"]
    require(emit[1] == ["set", "i", live("i")] and emit[2][:2] == ["while", "i"] and
            emit[2][2][-1] == ["set", "i", live(after)] and emit[2][2][1][2][-2:] == [
                ["do", call("emitFlow", yes, "asText")], ["if", live(no), [
                    ["do", call("put", ["text", "else "])], ["do", call("emitFlow", no, "asText")]], []]],
            "emitFlow: wrong executable statement")
    alias = call("bindingText", DECIMAL_DIGITS, at("varSlot", "i"), 1, 5)
    require(emit[2][2][1][3][-1] == ["if", ["&&", ["==", "k", ["text", "var"]], "text"],
                [["stream", call("put", alias)]], [["do", call("put", ["text", ";\n"])]]],
            "emitFlow: wrong local string alias")
    graph = bodies["showBlock"][1:]
    native = ["==", "json", 2]
    following = ["?:", native, live(after), after]
    require(graph[1] == ["if", native, [["set", "i", live("i")]], []] and
            graph[2][:2] == ["while", "i"] and graph[2][2][-2:] == [
                ["set", "i", following],
                ["if", ["&&", "json", "i"], [["do", call("put", ["text", ","])]], []]],
            "showBlock: wrong executable key")


def check_scope_index(bodies):
    """Check which row is borrowed and how a proved lookup reaches the DFS."""
    from prove_runtime import require

    def blocks(body):
        yield body
        for stmt in body:
            if stmt[0] in ("if", "while"):
                for branch in stmt[2:]:
                    yield from blocks(branch)

    def sequence(owner, *expected):
        return sum(block[i:i + len(expected)] == list(expected)
                   for block in blocks(bodies[owner]) for i in range(len(block))) == 1

    def guard(condition, action):
        return ["if", condition, [action], []]

    def issue(line, code, key):
        return ["do", call("issue", line, ["text", code], key)]

    # The owner edge, never the site edge, holds the direct effect.
    def record(node):
        return ["var", "idx", call("has", at("uses", "f"), "name", at("loc", node), 1, 1)]

    def merge(mode):
        return ["do", call("mergeUse", cell("edgeMode", "idx"), ["?:", *mode])]

    require(sequence("bindBuffers", record("a"), ["set", at("target", "a"), "b"],
                     merge([at("updateCount", "p"), 3, 1])), "wrong loan effect")
    target = at("target", "e")
    require(any(block[i] == record("e") and block[i + 1][:3] == [
        "if", ["==", "k", ["text", "at"]], [
            ["set", target, at("bufIndex", "name")],
            guard(["!", target], issue(at("loc", "e"), "unknown-buffer", "name")),
            merge(["writing", 2, 1])]]
        for block in blocks(bodies["checkProcExpr"]) for i in range(len(block) - 1)),
        "wrong buffer effect")
    # The direct projection visits the immutable parameter prefix in
    # signature order. For raw signatures emit every name and drain the
    # buffer projection through both read and write lists.
    def advance(key):
        return ["set", key, ["+", key, 1]]

    def label(many, single):
        return ["do", call("put", ["?:", [">", "writes", 1], ["text", many], ["text", single]])]

    record = bodies["effectRecord"]
    check_edge_output(record)
    header = record[3][2]
    key = at("edge", "dep")
    copy = ["do", call("mergeUse", cell("listedMode", "b"), at("edgeMode", "dep"))]
    raw = [["var", "dep", "d"],
           ["while", key, [["var", "b", at("bufIndex", key)], guard("b", copy), advance("dep")]],
           ["do", call("showEffects", 0)]]
    cells = at("viewCells", "s")
    start = call("effectHead", at("fnName", "f"), "mode", "s", at("exempt", "f"), cells)
    name = at("local", ["+", ["*", "f", 64], "j"])
    selected = ["||", ["!", "s"], at("updateCount", ["+", ["*", "s", 8], "j"])]
    emit = ["stream", call("put", call("argumentLabel", name, "listed", 0, 1))]
    params = [["var", "j", 0], ["var", "listed", 0],
              ["while", ["<", "j", at("arity", "f")], [["if", selected, [emit, ["set", "listed", 1]], []], advance("j")]]]
    require(header[:7] == [
        ["set", "s", at("spec", "f")], ["set", "d", at("uses", ["?:", "s", "s", "f"])],
        ["stream", call("put", start)], guard(cells, ["do", call("num", cells)]),
        ["var", "writes", at("writeCount", "s")], guard("writes", label(',"updates":[', ',"updates":')),
        ["if", ["||", ["!", "s"], "writes"], params, []]]
        and len(header) == 8 and header[7][:2] == ["if", "s"] and header[7][3] == raw,
        "effectRecord: wrong direct effect projection")
    require(header[7][2] == [label('],"localCells":', ',"localCells":'), ["do", call("num", at("cellsUsed", "f"))],
                              ["do", call("put", ["text", ',"peakCells":'])], ["do", call("num", at("peakCells", "f"))]],
            "effectRecord: incorrect frame peak")
    key = at("edge", "d")
    require(any(block[i] == ["var", "b", at("bufIndex", key)] and
                block[i + 1][:3] == ["if", "b", [
                    ["do", call("mergeUse", cell("listedMode", "b"), at("edgeMode", "d"))]]]
                for block in blocks(bodies["summarize"]) for i in range(len(block) - 1)),
            "wrong reachable effects")

    row = ["slice", "local", ["*", "f", 64], 64]
    arity, count = at("arity", "f"), at("nodeCount", "f")
    prefix = ["-", ["+", arity, count], 1]
    slot, split = at("slot", "e"), at("split", "f")

    def lookup(key, visible="n"):
        return call("localIndex", row, visible, key, at("nameSlots", ["/", key, 2]))

    def declare(key, used="n"):
        return call("addLocal", row, used, key, cell("nameSlots", ["/", key, 2]))

    def miss(dest, key, line="at"):
        return guard(["<", dest, 0], issue(line, "unknown-value", key))

    # beginParameter returns f*8 + prior arity or zero on a full row.
    # Only the old prefix is visible when the duplicate check runs.
    reader = bodies["readProcs"]
    require(reader[4] == ["if", ["!", call("readWord", "close")], [
        ["while", ["||", ["!", arity], call("readWord", ["text", ","])], [
            ["var", "p", call("beginParameter", "f", cell("arity", "f"))],
            guard(["!", "p"], ["do", call("error", ["text", "arity"])]), ["var", "at", call("row", "currentToken")],
            ["set", at("argLine", "p"), "at"], ["var", "key", call("readWord", -2)],
            ["var", "added", declare("key", ["%", "p", 8])], guard(["!", "added"], issue("at", "duplicate", "key"))]],
        ["do", call("need", "close")]], []], "readProcs: wrong parameter slot")
    key = at("variable", "i")
    require(sequence("checkBlock", guard([">=", "n", 64], issue(at("varLine", "i"), "limit", key)),
                     ["set", "n", declare(key)], guard(["!", "n"], issue(at("varLine", "i"), "duplicate", key))),
            "checkBlock: wrong declaration slot")
    bind = flow_body(bodies)
    require(bind[6:9] == extent_binding(), "bindFlow: wrong length lookup")
    reserved = ["||", ["==", "name", ["text", "result"]], at("fnIndex", "name")]
    prepare = call("prepareLocal", cell("typed", "i"), cell("varLo", "i"), cell("varHi", "i"),
                   at("wide", at("spec", "f")), reserved, cell("varSlot", "i"), "n")
    bad_range = ["==", "invalid", ["text", "range"]]
    reject = ["do", call("issue", ["?:", bad_range, "at", at("varLine", "i")],
                         "invalid", ["?:", bad_range, ["text", "i32"], "name"])]
    invalid = ["!", call("localInitializer", "n", "width", at("op", "value"), at("val", "value"))]
    fault = ["do", call("issue", ["?:", "n", "at", at("varLine", "i")],
                        ["?:", "n", ["text", "zero-initializer"], ["text", "duplicate"]], "name")]
    added = call("addLocal", ["slice", "local", "start", 64], "n", "name", cell("nameSlots", ["/", "name", 2]))
    require(bind[12:15] == [["var", "name", key], ["var", "invalid", ["text", ""]],
                           guard("name", ["set", "invalid", prepare])]
            and bind[18][:2] == ["if", "name"] and bind[18][3] == [] and bind[18][2][:3] == [
        guard(["!=", "invalid", ["text", ""]], reject), ["set", "n", added], guard(invalid, fault)],
        "bindFlow: incorrect declaration or slot")
    for owner, dest, key, line in (
            ("checkBlock", at("slot", "l"), at("val", "l"), at("loc", "l")),
            ("checkProcExpr", slot, "name", at("loc", "e"))):
        require(sequence(owner, ["set", dest, lookup(key)], miss(dest, key, line)), owner + ": wrong visible slot")

    # Check the rejection as well as the lookup. Flow statements with
    # no declared variable have key zero and skip this test.
    variable = at("variable", "i")
    reject_name = issue(at("varLine", "i"), "reserved", variable)
    reserve = guard(["&&", variable, global_lookup(variable)], reject_name)
    require(sequence("checkBlock", guard(global_lookup(variable), reject_name),
                     guard([">=", "n", 64], issue(at("varLine", "i"), "limit", variable))),
            "checkBlock: incorrect local reservation")
    # The right block must be visited even if the left did not return.
    raw = bodies["checkBlock"][1][2]
    direct = ["==", at("op", "l"), ["text", "id"]]
    require(raw[1:4] == [["var", "k", at("action", "i")], ["var", "l", at("lhs", "i")], ["var", "held", 0]]
            and raw[4][:2] == ["if", "l"] and raw[4][2][0][:2] == ["if", direct]
            and raw[4][2][0][3] == [
                ["set", at("scratch", "f"), call("peak", at("scratch", "f"), 0,
                                                    call("checkProcExpr", "l", "f", "n", at("deps", "i"), 1))],
                ["set", "held", 1]]
            and raw[5] == ["var", "branch", call("writeGate", "writeRoot", "i", "k", 0, direct, 1)],
            "checkBlock: incorrect raw write gate")
    left = call("checkBlock", "f", at("yes", "i"), "n")
    right = call("checkBlock", "f", at("no", "i"), "n")
    require(raw[-3:] == [
        ["if", "branch", [["var", "left", left], ["set", "exits", ["&&", right, "left"]]], []],
        guard(["==", "k", ["text", "return"]], ["set", "exits", 1]),
        ["set", "i", at("after", "i")]], "checkBlock: incorrect branch traversal")
    name, line = at("fnName", "f"), at("fnLine", "f")
    builtin = builtin_lookup(name)
    conflict = ["||", at("bufIndex", name), [">=", builtin, 0]]
    problem = ["?:", ["||", "contracted", ["!", at("bufIndex", name)]], ["text", "reserved"], ["text", "duplicate"]]
    owner = ["?:", "contracted", at("spec", "f"), "f"]
    source = ["?:", ["<", "j", arity], at("argLine", ["+", ["*", owner, 8], "j"]),
              at("nodeIdLine", ["-", ["+", ["*", "f", 32], "j"], arity])]
    size = ["-", ["+", arity, count], "contracted"]
    raw = ["!", "contracted"]
    key = ["var", "key", at("local", ["+", ["*", "f", 64], "j"])]
    install = ["do", call("indexLocal", cell("nameSlots", ["/", "key", 2]), "key", "j")]
    body = at("body", "f")
    require(bodies["checkProcs"] == [
        ["var", "f", 1], ["while", ["<=", "f", at("nf")], [
            ["set", at("currentFn"), "f"], ["var", "contracted", ["!=", at("spec", "f"), 0]],
            guard(conflict, ["do", call("issue", line, problem, name)]),
            ["var", "i", body], ["if", ["&&", "contracted", "i"], declaration_scan(reserve, optional=False), []],
            ["var", "j", 0], ["while", ["<", "j", size], [
                key, guard(global_lookup("key"), issue(source, "reserved", "key")),
                guard(raw, install), advance("j")]],
            ["if", raw, [guard(["!", call("checkBlock", "f", "i", arity)], issue(line, "missing-return", name)),
                         ["do", call("has", at("uses", "f"), 0, line, 0, 1)]], []], advance("f")]],
        ["set", at("currentFn"), 0], ["return", 0]], "checkProcs: wrong name order, reservation or dependency closure")

    param = ["+", ["*", "s", 8], "n"]
    node = ["-", ["+", ["*", "f", 32], "n"], arity]
    is_arg = ["<", "n", arity]
    require(sequence("link", ["set", arity, at("inputs", "s")], ["var", "n", 0],
                     ["while", ["<", "n", prefix], [
        ["var", "name", ["?:", is_arg, at("parameter", param), at("nodeName", node)]],
        ["var", "at", ["?:", is_arg, at("argLine", param), at("nodeIdLine", node)]],
        guard(["||", ["==", "name", ["text", "result"]], at("fnIndex", "name")], issue("at", "reserved", "name")),
        ["if", is_arg, [["var", "p", param], ["var", "d", parameter_row("p")],
            ["do", call("linkView", cell("varLo", "d"), cell("varHi", "d"),
                cell("varUnit", "d"), at("lower", "p"), at("upper", "p"), at("paramUnit", "p"))]], []],
        ["set", "n", declare("name")], guard(["!", "n"], issue("at", "duplicate", "name"))]],
        ["set", at("local", ["+", ["*", "f", 64], "n"]), ["text", "result"]]),
        "link: incorrect scope row or view")

    def extent(position):
        return at("extent", parameter_row(["+", ["*", "s", 8], position]))

    require(sequence("resolve", ["var", "s", at("spec", "f")], ["var", "j", 0],
        ["while", ["<", "j", prefix], [key, install,
            guard(["<", "j", arity], ["set", at("declSlot", "j"), call("viewSlot", "s", "j", extent("j"))]),
            advance("j")]], guard(split, ["set", at("splitSlot", "f"), lookup(split, arity)])),
        "resolve: stale local or view slot")
    idx = ["var", "idx", at("splitSlot", "f")]
    require(bodies["verifyOne"][0] == proof_selection(), "verifyOne: incorrect split parameter")
    require(sequence("traceBlock", idx, miss("idx", split, at("splitLine", "f")),
                     ["do", call("traceExpr", 0, at("traceSlots", "idx"), 1, 0)]),
            "traceBlock: incorrect split parameter")

    deps = at("nodeDeps", "ctx")
    edge_list = ["?:", ["<", "ctx", 0], ["-", -1, "ctx"], deps]
    def tagged(kind):
        return ["==", "k", ["text", kind]]

    base = ["*", "e", 8]
    arg = at("child", ["+", base, "j"])
    name = ["var", "name", at("val", "e")]
    family = call("graphTag", "k")
    binder = bodies["bindName"]
    header = ["var", "k", at("op", "e")]
    line = ["var", "at", at("loc", "e")]
    callee = at("spec", "g")
    scope = call("referenceScope", "ctx", arity, count, at("flowScope"), ["!", "expected"])
    marker = call("referenceMark", "ctx", ["!=", "g", 0], slot)
    destination = at("target", "e")
    invalid = ["&&", ["!=", "k", ["text", "id"]], ["!=", "k", ["text", "slice"]]]
    result = ["&&", ["==", "ctx", -1], ["==", "name", ["text", "result"]]]
    array = at("extent", "d")
    width = ["?:", tagged("slice"), at("val", at("child", ["+", base, 1])), array]
    runtime = ["||", ["!=", at("op", at("child", base)), ["text", "num"]], at("lengthName", "d")]
    contract = ["||", ["==", "ctx", 0], ["==", "ctx", -1]]
    reference = ["==", "form", 1]
    bind_ref = ["if", reference, [
        ["if", tagged("call"), [
            ["set", "g", ["?:", contract, issue("at", "contract", "name")[1], at("fnIndex", "name")]],
            guard(["!", "g"], issue("at", "unknown-function", "name"))],
            [["set", slot, ["?:", result, call("retSlot", arity, count), lookup("name", scope)]]]],
        guard(["&&", "ctx", ["!=", "ctx", -1]], ["do", call("has", edge_list, "name", "at", marker, 0)]),
        ["if", "g", [
            ["do", call("has", at("uses", at("spec", "f")), at("intentName", callee), "at", callee, 1)],
            guard(["!=", at("count", "e"), at("arity", "g")], issue("at", "arity", "name"))], [
            miss(slot, "name"), ["set", "d", call("referenceView", "ctx", arity, slot, at("declSlot", slot))],
            ["var", "fault", call("viewFault", "k", "d", at("accessState", slot),
                                                            array, at("extent", "expected"), width)],
            guard(["!=", "fault", ["text", ""]], ["do", call("issue", "at", "fault", "name")]),
            guard(["&&", tagged("at"), runtime], ["set", at("orderedUse", "f"), 1])]],
        ["set", destination, ["?:", "g", "g", "d"]]], []]
    shape = ["if", "expected", [guard(invalid, issue("at", "array-argument", ["text", "name required"]))],
             [begin_expression()]]
    literal = ["==", "form", -1]
    failure = call("issue", "at", ["?:", literal, ["text", "range"], ["text", "slice-context"]],
                   ["?:", literal, ["text", "i32"], "name"])
    require(binder[4] == shape and binder[9] == bind_ref and binder[14] == loan_check(),
            "bindName: incorrect reference or dependency")

    # The shared loop checks every child in order, omitting only the
    # already validated literal slice width. Only calls supply a view.
    formal = parameter_row(["+", ["*", callee, 8], "j"])
    param = ["?:", "g", call("viewSlot", callee, "j", at("extent", formal)), 0]
    require(binder == [header, name, line, ["var", "form", 1], shape,
        guard(["!", "form"], ["return", 0]), guard(["<", "form", 0], ["do", failure]),
        ["var", "g", 0], ["var", "d", 0], bind_ref, ["var", "j", 0], ["var", "bits", 0],
        ["while", ["<", "j", ["-", at("count", "e"), tagged("slice")]], [
            ["set", "bits", ["+", ["*", "bits", 2], call("bindName", arg, "f", "ctx", param)]],
            guard(["&&", "bits", reference], issue("at", "type", "name")), advance("j")]],
        guard("g", ["return", call("bindWriteCall", "e", callee)]), loan_check(), guard(reference, ["return", 0]),
        ["var", "category", call("operatorType", ["?:", tagged("neg"), 6, family], "j", "bits")],
        ["return", ["?:", ["<", "category", 0], issue("at", "type", "k")[1], "category"]]],
        "bindName: incorrect operator typing")
    check_node_order(bodies, sequence, guard, issue)
    check_call_peaks(bodies, guard, issue)


def check_call_peaks(bodies, guard, issue):
    """Both kinds of dependency feed the same peak before the caller finishes."""
    from prove_runtime import require

    def start(fn, parent):
        return call("startVisit", cell("state", fn), cell("visitParent", fn), parent, fn,
                    at("uses", at("spec", fn)))

    key, binding = at("edge", "d"), at("seen", "d")
    target = call("advanceVisit", cell("state", "f"), key, binding, at("intentIndex", key),
                  at("intentName", binding), at("impl", binding))
    peak, local = at("peakCells", "f"), at("cellsUsed", "f")
    include = call("includePeak", "f", peak, at("peakCells", "g"))
    descend = [["var", "g", target],
               guard(["!", "g"], ["do", call("error", ["text", "internal-edge"])]),
               guard([">", at("state", "g"), 0], issue(at("fnLine", "g"), "cycle", at("fnName", "g"))),
               ["if", ["!", at("state", "g")], [["set", "f", start("g", "f")]], [["set", peak, include]]]]
    finish = call("finishVisit", cell("state", "f"), cell("visitParent", "f"),
                  cell("schedule", at("scheduled")), "scheduled", "f", cell("peakCells", "f"),
                  cell("peakCells", at("visitParent", "f")), local)
    require(bodies["sortFn"] == [
        guard(["<", at("state", "root"), 0], ["return", 0]), ["var", "f", start("root", 0)],
        ["while", "f", [["var", "d", at("state", "f")], ["if", key, descend, [["set", "f", finish]]]]],
        ["return", 0]], "sortFn: incorrect call schedule or frame peak")
    require(bodies["resolve"][-3:] == [
        ["set", "f", 1], ["while", ["<=", "f", at("nf")],
                         [["do", call("sortFn", "f")], ["set", "f", ["+", "f", 1]]]],
        ["return", 0]], "resolve: incomplete call schedule")
    site = ["?:", ["==", "width", -1048577], at("slot", "value"), "i"]
    publish = call("placeLocal", "declSlot", "accessState", cell("memOffset", "i"), cell("cellsUsed", "f"),
                   "n", "width", site, "used")
    require(flow_body(bodies)[18][2][3:] == [
        ["set", "used", publish], guard(["<", "used", 0], issue("at", "array-size", "name"))],
        "bindFlow: incorrect local frame peak")


def check_node_order(bodies, sequence, guard, issue):
    from prove_runtime import require
    count, first = at("nodeCount", "f"), ["*", "f", 32]
    line, name, deps = at("nodeLine", "i"), at("nodeName", "i"), at("nodeDeps", "i")
    edge = at("edge", "d")
    require(bodies["visit"] == [
        ["var", "stateId", call("beginNode", cell("wave", "i"))],
        guard([">", "stateId", 0], ["return", "placed"]),
        guard(["<", "stateId", 0], issue(line, "cycle", name)),
        guard(call("bindName", at("nodeExpr", "i"), "f", "i", 0), issue(line, "type", name)),
        ["var", "d", deps], ["do", call("has", "d", 0, line, 0, 0)], ["var", "level", 1],
        ["while", edge, [
            ["var", "parent", call("dataParent", "f", at("arity", "f"), count, at("seen", "d"))],
            guard(["||", ["<", "parent", 0], ["&&", "parent", ["!=", at("nodeName", "parent"), edge]]],
                  ["do", call("error", ["text", "internal-edge"])]),
            ["if", "parent", [["set", "placed", call("visit", "f", "parent", "placed")],
                ["set", "level", call("nextWave", "level", at("wave", "parent"))]], []],
            ["set", "d", ["+", "d", 1]]]],
        ["return", call("finishNode", cell("wave", "i"), cell("order", ["+", first, "placed"]),
                        "f", "i", "placed", count, "level")]], "visit: incorrect local schedule")
    body = at("body", "f")
    require(sequence("resolve", ["if", body, [
        guard(["!", call("bindFlow", "f", body, at("arity", "f"), 0, 0, 0)],
              issue(at("fnLine", "f"), "missing-return", at("fnName", "f")))],
        [["do", call("visit", "f", ["-", ["+", first, count], 1], 0)],
        ["var", "i", 0], ["while", ["<", "i", count], [
            ["var", "n", ["+", first, "i"]],
            guard(["!", at("wave", "n")], issue(at("nodeLine", "n"), "dead-node", at("nodeName", "n"))),
            ["set", "i", ["+", "i", 1]]]]]]), "resolve: wrong root or incomplete schedule")
    require(bodies["context"][7] == guard(["&&", "ruleId", ["!", body]], ["do", call("emitWaves", "f", 0)]),
            "context: incorrect wave selection")

    def put(value, op="do"):
        return [op, call("put", ["text", value] if isinstance(value, str) else value)]

    def choose(test, yes, no):
        return ["?:", test, ["text", yes], ["text", no]]

    def num(value):
        return ["do", call("num", value)]

    def expr(index, owned):
        return ["do", call("showExpr", at("nodeExpr", index), ["?:", owned, 3, 2])]

    def text(index):
        return ["==", at("nodeUnit", index), ["text", "$string"]]

    # Parallel declarations use source slots. Serial initializers follow
    # the verified permutation. Only intermediate strings need an alias.
    output = bodies["showC"]
    def stream(name, *args):
        return ["stream", call("put", call(name, *args))]

    row = ["+", first, "j"]
    advance = ["set", "j", ["+", "j", 1]]
    require(output[1:] == [
        ["var", "asText", ["==", at("outUnit", at("spec", "f")), ["text", "$string"]]],
        ["var", "args", at("arity", "f")],
        stream("functionHead", at("fnName", "f"), at("exempt", "f"), "asText", "args"),
        ["do", call("moduleSignature", "f", 1)],
        ["if", body, [put(" "), ["return", call("emitFlow", body, "asText")]], []],
        put(" {\n"), ["var", "nodes", count], ["var", "j", 0],
        ["while", ["<", "j", "nodes"], [
            ["var", "n", ["?:", "concurrent", row, at("order", row)]],
            ["var", "text", text("n")], ["var", "idx", ["+", "args", ["%", "n", 32]]],
            stream("bindingText", DECIMAL_DIGITS, "idx", "text", "concurrent"),
            ["if", ["!", "concurrent"], [expr("n", "text")], []],
            stream("bindingText", DECIMAL_DIGITS, "idx", "text", ["+", 2, ["<", ["+", "j", 1], "nodes"]]),
            advance]],
        guard("concurrent", ["do", call("emitWaves", "f", 1)]),
        stream("bindingText", DECIMAL_DIGITS, call("retSlot", "args", "nodes"), "asText", 4),
        ["return", 0]], "showC: incorrect declaration order, string alias or result")

    # Use the same range and predicate for the C width and both views.
    def scan(action):
        return ["while", ["<", "i", "limit"], [guard(["==", at("wave", "i"), "level"], action),
                                               ["set", "i", ["+", "i", 1]]]]

    multiple = [">", "width", 1]
    section = [guard(multiple, put("#ifdef _OPENMP\n#pragma omp section\n#endif\n")),
               ["var", "owned", text("i")], put(choose("owned", "    { s", "    { v")),
               num(["-", ["+", at("arity", "f"), "i"], "first"]), put(" = "), expr("i", "owned"), put("; }\n")]
    label = [guard("found", put(",")), ["do", call("quote", at("nodeName", "i"))], ["set", "found", 1]]
    header = [put("#ifdef _OPENMP\n#pragma omp parallel sections num_threads("), num("width"), put(")\n#endif\n    {\n")]
    start = [scan(["set", "width", ["+", "width", 1]]), ["if", multiple, header, []], ["set", "i", "first"]]
    require(bodies["emitWaves"] == [
        ["var", "first", first], ["var", "limit", ["+", "first", count]],
        guard(["!", "cOutput"], put(',"waves":[')), ["var", "level", 1],
        ["while", ["<=", "level", at("wave", ["-", "limit", 1])], [
            ["var", "width", 0], ["var", "i", "first"],
            ["if", "cOutput", start, [put(choose([">", "level", 1], "],[", "["))]],
            ["var", "found", 0], scan(["if", "cOutput", section, label]),
            guard(multiple, put("    }\n")), ["set", "level", ["+", "level", 1]]]],
        ["return", ["?:", "cOutput", 0, call("put", ["text", "]]"])]]],
        "emitWaves: incorrect wave bounds, width or node selection")


def minor(a, b, c, d):
    return call("witnessDifference", call("witnessProduct", a, b), call("witnessProduct", c, d))


PROOF_FUNCTIONS = ("beginProof", "loadDomain", "firstBox", "secondBox", "storeRow",
                   "recordChoice", "advance", "nextOperand")


def check_partition_rules(functions):
    """Check domain coverage, replay boundaries and lazy operand selection."""
    from functools import reduce
    from prove_runtime import require
    specs = {f["fn"]: f for f in functions if f["fn"] in PROOF_FUNCTIONS}
    require(specs.keys() == set(PROOF_FUNCTIONS), "missing proof domain rule")

    def rule(name, inputs, output, value, writes, pre=None, width="i32"):
        spec = specs[name]
        require(spec.get("unverified") is False and spec.get("uses") == []
                and spec.get("arithmetic", "i32") == width and spec["inputs"] == inputs
                and spec["output"] == output and spec.get("requires") == pre
                and spec.get("updates") == writes and spec.get("ensures") == ["==", "result", value],
                name + ": incorrect proof domain contract")

    steps = [0, 10000000]
    invalid = ["||", ["<", "position", 0], [">=", "position", "params"]]
    rule("beginProof", [["initial", steps, [1]], ["active", [0, 1], [1]], ["found", [-1, 1], [1]],
                        ["used", steps], ["width", [0, 1]], ["requested", [0, 65535]],
                        ["position", [-1, 63]], ["params", [0, 8]]], [-2, 7],
         ["?:", ["==", "requested", 0], -1, ["?:", invalid, -2, "position"]],
         [["initial", 0, "used"], ["active", 0, "width"], ["found", 0, 0]])
    full = [str(-(1 << 63)), str((1 << 63)-1)]
    rule("loadDomain", [[name, full, [8]] for name in ("lowCell", "highCell", "lowInput", "highInput")],
         [0, 0], 0, [[side+"Cell", j, at(side+"Input", j)] for side in ("low", "high") for j in range(8)],
         width="i64")
    valid = ["&&", ["&&", ["==", "length", 0], ["<", "floor", "point"]], ["<=", "point", at("ceiling")]]
    rule("firstBox", [["ceiling", full, [1]], ["floor", full], ["point", full], ["length", [0, 1024]]],
         [0, 1], ["?:", valid, 1, 0],
         ["ceiling", 0, ["?:", valid, ["-", "point", 1], at("ceiling")]], width="i64")
    left, right = at("leftCell"), at("rightCell")
    adjacent = ["&&", ["<=", left, right], ["<", right, "original"]]
    rule("secondBox", [["leftCell", full, [1]], ["rightCell", full, [1]], ["original", full]],
         [0, 0], 0, [["leftCell", 0, ["+", right, 1]], ["rightCell", 0, "original"]], adjacent, "i64")
    prior = at("cursorCell")
    rule("storeRow", [["cursorCell", [0, 32767], [1]], ["rowLimit", [1, 32767]]], [0, 32767],
         ["?:", [">=", prior, "rowLimit"], 0, ["+", prior, 1]],
         ["cursorCell", 0, ["?:", ["<", prior, "rowLimit"], ["+", prior, 1], prior]])

    def both(*terms):
        return reduce(lambda a, b: ["&&", a, b], terms)

    # A proof replay site must retain both full expression coordinates.
    radix = 1 << 18
    last_site = radix * radix - 1
    site_rule = contract_rule(functions, ("choiceSite",), "replay coordinate", "i64")
    site_rule("choiceSite", [["caller", [0, radix - 1]], ["expressionId", [1, radix - 1]]], [1, last_site],
              both(["==", "result", ["+", ["*", "caller", radix], "expressionId"]],
                   ["==", ["/", "result", radix], "caller"],
                   ["==", ["%", "result", radix], "expressionId"]), full_post=True)
    progress = ["progress", [0, 32], [3]]
    saved = ["saved", [-1, last_site], [3]]
    kind = ["factKind", [0, 3]]
    live, prefix, pivot = (at("progress", i) for i in range(3))
    following = ["+", live, 1]
    pending = ["<", live, prefix]
    digit = at("digits")
    selected = ["?:", pending, digit, "first"]
    bounds = ["?:", [">", "factKind", 2], both(["==", "first", 0], [">", "last", 0]),
              both(["<", "last", 2], ["?:", ["<", "factKind", 2], ["<", "first", ["+", "last", 1]], ["==", "first", "last"]])]
    identity = [["saved", 0, "siteId"], ["saved", 1, "first"], ["saved", 2, "last"], ["kinds", 0, "factKind"]]
    matching = both(*[["==", at(buf, offset), value] for buf, offset, value in identity],
                    ["<", "first", ["+", digit, 1]], ["<", digit, ["+", "last", 1]])
    rule("recordChoice", [progress, saved, ["kinds", [0, 3], [1]], ["digits", [-1, 7], [1]],
                          ["siteId", [1, last_site]], ["first", [-1, 7]], ["last", [-1, 7]], kind],
         [1, 32], following, [*identity, ["digits", 0, selected],
         ["progress", 2, ["?:", ["<", selected, "last"], following, pivot]], ["progress", 0, following]],
         both(["<", live, 32], ["<", pivot, following], bounds,
              ["||", [">=", live, prefix], matching]), "i64")

    digit = at("digitCell")
    terminal = ["==", pivot, 0]
    step = ["+", digit, 1]
    available = both(["!=", "factKind", 2], ["<", at("saved", 1), step],
                     ["<", digit, at("saved", 2)], ["<", at("saved", 2), 8])
    rule("advance", [progress, ["digitCell", [-1, 7], [1]], saved, kind], [-1, 1],
         ["?:", pending, -1, ["?:", terminal, 0, 1]],
         [["digitCell", 0, ["?:", ["||", pending, terminal], digit, step]],
          ["progress", 0, ["?:", pending, live, 0]], ["progress", 1, ["?:", pending, prefix, pivot]],
          ["progress", 2, ["?:", pending, pivot, 0]]],
         ["||", pending, both(["<", pivot, following], ["||", terminal, available])], "i64")

    first = ["==", "firstTrue", 1]
    stop = ["||", both(["==", "andOp", 1], ["==", "firstTrue", 0]), both(["==", "orOp", 1], first)]
    arm = ["?:", ["==", "resumeAt", 1], ["?:", first, 1, 2], -1]
    choice = ["?:", both(["==", "selection", 1], ["==", "total", 3]), arm, "resumeAt"]
    rule("nextOperand", [["total", [0, 8]], ["resumeAt", [0, 8]],
                         *[[k, [0, 1]] for k in ("selection", "firstTrue", "andOp", "orOp")]], [-1, 7],
         ["?:", [">=", "resumeAt", "total"], -1, ["?:", ["==", "resumeAt", 0], 0,
          ["?:", stop, -1, choice]]], None)


def proof_selection():
    return ["var", "idx", call("beginProof", "proofStart", "activeWidth", "witness", at("steps"),
                               at("wide", "s"), at("split", "f"), at("splitSlot", "f"), at("arity", "f"))]


ENTRY_FUNCTIONS = ("tryArithmetic", "arithmeticError", "firstSample", "sampleAxis", "sampleAddress", "sampleCell", "beginDigit", "carryDigit", "trialLink",
                   "orientTrial", "trialDigit", "trialPart", "trialProduct", "advanceDigit", "raiseTrial",
                   "quotientStart", "residueDistance", "setTrial", "trialMove", "moveCoordinate", "trialResidual")


def check_entry_contracts(functions):
    """Pin the meaning of each strict operation used in a concrete trial."""
    from prove_runtime import require, MIN, MAX
    specs = {f["fn"]: f for f in functions}
    low, high = str(MIN), str(MAX)
    full, bit, axis = [low, high], [0, 1], [0, 16]
    offset = [0, str(1 << 54)]

    def contract(name, inputs, output, answer, updates=None, pre=None, extra=None):
        f = specs.get(name)
        post = ["==", "result", answer]
        if extra is not None:
            post = ["&&", post, extra]
        require(f and f.get("unverified") is False and f["inputs"] == inputs and f["output"] == output
                and f.get("requires") == pre and f.get("updates") == updates
                and f.get("ensures") == post, name + ": incorrect entry contract")

    def pair(test, yes, no):
        return ["?:", test, yes, no]

    def both(*items):
        value = items[0]
        for term in items[1:]:
            value = ["&&", value, term]
        return value

    # Check success and the new cell independently. On failure the entry
    # value must survive, even when the mathematical result would be zero.
    def fits(test):
        return pair(test, 1, 0)

    def dispatch(options):
        result = options[-1]
        for code in reversed(range(1, len(options))):
            result = pair(["==", "code", code], options[code - 1], result)
        return result

    positive, negative = [">", "b", 0], ["<", "b", 0]
    add = pair(positive, fits(["<=", "a", ["-", high, "b"]]),
               pair(negative, fits([">=", "a", ["-", low, "b"]]), 1))
    sub = pair(positive, fits([">=", "a", ["+", low, "b"]]),
               pair(negative, fits(["<=", "a", ["+", high, "b"]]), 1))
    mul = pair(["==", "a", 0], 1, pair([">", "a", 0],
               pair(positive, fits(["<=", "a", ["/", high, "b"]]), fits([">=", "b", ["/", low, "a"]])),
               pair(positive, fits([">=", "a", ["/", low, "b"]]), fits([">=", "b", ["/", high, "a"]]))))
    minimum = ["||", ["==", "a", low], both(["==", "isWide", 0], ["==", "a", -(1 << 31)])]
    div = pair(["||", ["==", "b", 0], both(minimum, ["==", "b", -1])], 0, 1)
    valid = dispatch([add, sub, mul, div])
    value = dispatch([[op, "a", "b"] for op in "+-*/%"])
    op_code = ["code", [1, 5]]
    contract("tryArithmetic", [["out", full, [1]], op_code, ["a", full], ["b", full], ["isWide", bit]],
             bit, valid, ["out", 0, pair(["==", valid, 1], value, at("out"))])
    require(specs["tryArithmetic"].get("arithmetic") == "i64"
            and specs["tryArithmetic"]["uses"] == ["AdditionFits", "SubtractionFits", "ProductFits"],
            "wrong arithmetic width or guards")
    errors = ("addition overflow", "subtraction overflow", "multiplication overflow",
              "invalid division", "invalid remainder")
    contract("arithmeticError", [op_code], ["string"], dispatch([["text", msg] for msg in errors]))

    # A stale match cannot precede an active match. Test the active
    # prefix before dereferencing the coordinate in the value table.
    first = 16
    for i in reversed(range(16)):
        first = pair(["==", at("sources", i), "e"], i, first)
    contract("firstSample", [["sources", [-8, 262143], [16]], ["e", [1, 262143]]], axis, first)
    contract("sampleAxis", [["first", axis], ["active", axis]], axis, pair(["<", "first", "active"], "first", 16))
    position = ["+", "base", "index"]
    outside = ["||", ["<", "index", 0], [">=", "index", "width"]]
    invalid = ["||", ["||", outside, [">", position, 1023]], [">", ["+", "base", "width"], 1024]]
    contract("sampleAddress", [["base", [0, 65535]], ["width", [0, 1024]], ["index", full]], [-2, 1023],
             pair(["==", "width", 0], -2, pair(invalid, -1, position)))
    owner, dest, sample = at("owner"), at("dest"), at("samples", "axis")
    alias = both(["!=", owner, 0], ["!=", owner, "expressionId"])
    bad = ["||", ["<", sample, "lowEnd"], [">", sample, "highEnd"]]
    def pick(prior, fallback, previous, accepted):
        return pair(alias, previous, pair(["==", "axis", 16], pair(["<=", "lowEnd", "highEnd"], fallback, prior),
                                          pair(bad, prior, accepted)))
    contract("sampleCell", [["owner", [0, 262143], [1]], ["dest", full, [1]], ["samples", full, [16]],
                            ["axis", axis], ["lowEnd", full], ["highEnd", full], ["expressionId", [1, 262143]],
                            ["previous", full]], bit, pick(0, 1, 1, 1),
             [["owner", 0, pair(["==", owner, 0], "expressionId", owner)],
              ["dest", 0, pick(dest, "lowEnd", "previous", sample)]])

    opposite = both(["!=", "first", low], ["==", "lowEnd", ["-", "first"]])
    compatible = ["||", ["||", ["==", "first", 0], ["==", "lowEnd", "first"]], opposite]
    contract("trialLink", [["first", full], ["lowEnd", full], ["highEnd", full]], full,
             pair(both(["==", "lowEnd", "highEnd"], ["!=", "lowEnd", 0], compatible), "lowEnd", 0))
    ascending = ["==", "descending", "negativeScale"]
    link = ["+", "prior", 2]
    contract("beginDigit", [["orderCell", [-96, 96], [1]], ["pointCell", full, [1]], ["lowEnd", full],
                            ["highEnd", full], ["descending", bit], ["negativeScale", bit],
                            ["prior", [-1, 94]], ["carry", bit]], [0, 0], 0,
             [["orderCell", 0, pair(ascending, link, ["-", link])],
              ["pointCell", 0, pair(["==", "carry", 0], at("pointCell"), pair(ascending, "lowEnd", "highEnd"))]])
    contract("orientTrial", [["v", full], ["descending", bit]], full,
             pair(["==", "descending", 0], "v", pair(["==", "v", low], high, ["-", "v"])))

    def product(op, x, end, y):
        return pair([op, x, ["/", end, y]], ["*", "q", "d"], low)
    contract("trialProduct", [["q", full], ["d", full]], full, pair(["==", "q", 0], 0, pair([">", "q", 0],
             pair([">", "d", 0], product("<=", "q", high, "d"), product(">=", "d", low, "q")),
             pair([">", "d", 0], product(">=", "q", low, "d"), product(">=", "d", high, "q")))))
    mod = ["==", "modulo", 1]
    part = pair(both(["==", "d", -1], ["==", "v", low]), pair(mod, 0, high),
                pair(mod, ["%", "v", "d"], ["/", "v", "d"]))
    args = [["v", full], ["d", full], ["modulo", bit]]
    contract("trialPart", args, full, part, pre=["!=", "d", 0])
    code = at("chainCode")
    contract("carryDigit", [["pointCell", full, [1]], *args, ["carry", bit], ["position", [0, 95]],
                            ["chainCode", [-96, 96], [1]], ["parent", [0, 95]]], [-1, 94],
             pair(["<", code, 0], ["-", ["-", code], 2], ["-", code, 2]),
             [["chainCode", 0, pair(["==", "carry", 0], "parent", code)],
              ["pointCell", 0, pair(both(mod, ["==", "carry", 1]), at("pointCell"), part)]],
             pre=both(["!=", "d", 0], ["!=", code, 0], [">", code, ["-", -2, "position"]],
                      ["<", code, ["+", "position", 2]], ["<", "parent", ["+", "position", 1]]),
             extra=["<", "result", "position"])
    contract("trialDigit", [[key, full] for key in ("base", "current", "first", "last")], full,
             pair(both([">=", "current", "first"], ["<=", "current", "last"]), "current",
                  pair(both([">=", "base", 0], ["<", "first", 0]), 0, "first")))
    contract("advanceDigit", [[key, full] for key in ("base", "targetDigit", "distance")], full,
             pair(both(["<", "base", 0], [">", "targetDigit", 0]), "targetDigit",
                  pair(["<=", "distance", 0], "base",
                       pair([">", "base", ["-", high, "distance"]], "base", ["+", "base", "distance"]))))
    def raise_cell(key):
        applies = both([">=", ["*", "slope", "side"], 0], [">", "bound", at(key)], ["<=", "bound", "maximum"])
        return [key, 0, pair(applies, "bound", at(key))]
    contract("raiseTrial", [["minimum", offset, [1]], ["point", offset, [1]], ["maximum", offset],
                            ["bound", [str(-3*(1 << 54)), str(3*(1 << 54)+1)]],
                            ["slope", [str(-(1 << 54)), str(1 << 54)]], ["side", [-1, 1]]], [0, 0], 0,
             [raise_cell("minimum"), raise_cell("point")],
             both(["<=", at("minimum"), at("point")], ["<=", at("point"), "maximum"]))
    unit = 1 << 54
    total = ["value", [str(-17 * unit), str(17 * unit)]]
    span = ["span", [str(-unit), str(unit)]]
    width = ["width", [1, str(unit)]]
    slope = ["/", "span", "width"]
    equality = ["==", "side", 0]
    pending = ["||", equality, pair([">", "side", 0], ["<=", "value", 0], [">=", "value", 0])]
    signed = ["*", "side", "result"]
    contract("trialMove", [total, ["side", [-1, 1]], span, width], [str(-17 * unit - 1), str(17 * unit + 1)],
             ["-", pair(["<", slope, 0], ["-", "side"], "side"), ["/", "value", slope]],
             pre=both(["==", ["%", "span", "width"], 0], ["!=", slope, 0], pending),
             extra=["||", equality, pair([">", slope, 0], [">", signed, 0], ["<", signed, 0])])
    rest = ["-", "value", ["*", slope, "prior"]]
    contract("trialResidual", [total, ["prior", offset], ["moved", offset], span, width], total[1],
             ["+", rest, ["*", slope, "moved"]],
             pre=both(["<=", "prior", "width"], ["<=", "moved", "width"],
                      [">=", rest, str(-16 * unit)], ["<=", rest, str(16 * unit)]))
    point = at("offsets", "position")
    proposed = ["+", point, "amount"]
    actual = pair(["<", proposed, "minimum"], "minimum",
                  pair([">", proposed, "maximum"], "maximum", proposed))
    contract("moveCoordinate", [["offsets", offset, [16]], ["position", [0, 15]],
                                ["minimum", offset], ["maximum", offset], ["amount", [str(-(1 << 60)), str(1 << 60)]]],
             offset, actual, updates=["offsets", "position", actual],
             pre=both(["<=", "minimum", point], ["<=", point, "maximum"]))
    for name in ("trialMove", "moveCoordinate", "trialResidual"):
        require(specs[name].get("arithmetic") == "i64" and specs[name].get("uses") == [],
                name + ": incorrect coordinate arithmetic")


def equation(row):
    return call("equationFact", at("choiceKind", row), at("direction", row))


def check_entry_witness(procedures):
    """A proposed offset cannot itself establish the truth of a precondition."""
    from prove_runtime import require, MIN, MAX
    raw = {p["proc"]: p["body"] for p in procedures if p["proc"] in ENTRY_PROCEDURES}
    require(raw.keys() == set(ENTRY_PROCEDURES), "missing entry procedure")
    bodies = {name: operations(body) for name, body in raw.items()}

    def returns(name):
        return [s[2] for s in graph_statements(raw[name]) if s[1] == "return"]

    def reject(condition):
        return ["if", condition, [["return", 0]], []]

    def outside(value, low, high):
        return reject(["||", ["<", value, low], [">", value, high]])

    def arg(index):
        return at("env", call("argumentSlot", 64, index))

    # Re-evaluate the original expression in a separate concrete frame.
    # Array reads must agree at a shared address, including symbolic aliases.
    index = ["*", "e", 8]
    first = at("evalValue", at("child", index))
    step = ["set", "j", ["+", "j", 1]]
    value = at("evalValue", "e")
    sample = [["var", "d", at("target", "e")], ["var", "index", first],
              ["var", "base", arg(at("slot", "e"))],
              ["var", "address", call("sampleAddress", "base", at("extent", "d"), "index")],
              ["if", ["==", "address", -2], [["set", value, call("byte", "base", "index")],
                                            ["return", ["!=", value, 0]]], []],
              reject(["<", "address", 0]), ["var", "earlier", at("chosenCell", "address")],
              ["var", "axis", call("sampleAxis", call("firstSample", "axisSource", "e"), at("axes"))],
              ["return", call("sampleCell", cell("chosenCell", "address"), cell("evalValue", "e"),
                              "axisSample", "axis", at("varLo", "d"), at("varHi", "d"), "e",
                              ["?:", "earlier", at("evalValue", "earlier"), 0])]]

    def kind(op):
        return ["==", "k", ["text", op]]

    def either(*conditions):
        result = conditions[0]
        for condition in conditions[1:]:
            result = ["||", result, condition]
        return result

    def fail(code):
        return [["do", call("error", ["text", code])]]

    second = at("evalValue", at("child", ["+", index, 1]))
    last = at("evalValue", at("child", ["+", index, ["!=", "k", ["text", "neg"]]]))
    attempt = call("tryArithmetic", cell("evalValue", "e"), "code", ["?:", kind("neg"), 0, first], last, at("activeWidth"))
    exceeds_i32 = either(["<", "value", -2147483648], [">", "value", 2147483647])
    require(bodies["evaluateGuard"] == [
        *debit(1),
        ["var", "k", at("op", "e")], ["if", kind("call"), fail("contract"), []],
        ["var", "resumeAt", 0],
        ["while", [">=", "resumeAt", 0], [
            ["set", "resumeAt", operand_choice()],
            ["if", [">=", "resumeAt", 0], [
                reject(["!", call("evaluateGuard", at("child", ["+", index, "resumeAt"]))]),
                ["set", "resumeAt", ["+", "resumeAt", 1]]], []]]],
        reject(["&&", kind("span"), ["!", call("spanFits", first, at("evalValue", at("child", ["+", index, 1])),
               call("len", at("env", call("argumentSlot", 64, at("slot", "e")))))]]),
        ["if", kind("at"), sample, []],
        ["var", "code", ["?:", ["&&", kind("+"), ["==", at("slot", "e"), 3]], 0, call("mathOp", "k")]],
        reject(["&&", ["&&", kind("+"), ["!", "code"]],
                ["<", call("joinedSize", call("len", first), call("len", second)), 0]]),
        ["var", "prior", value],
        ["if", "code", [["var", "valid", attempt], reject(["!", "valid"])], []],
        ["var", "value", ["?:", "code", value, call("applyValue", "e", 64)]],
        ["if", ["&&", ["!", at("activeWidth")], exceeds_i32], [["set", value, "prior"], ["return", 0]], []],
        ["set", value, "value"], ["return", 1]], "evaluateGuard: incorrect concrete evaluation")

    pre = at("pre", "s")
    sample = at("axisSample", "j")

    # The trial must always be replayed with an actual interned string.
    def extend(left, right):
        return ["set", "sample", call("joinText", left, right)]

    def trial(test, *items):
        return ["if", test, list(items), []]

    valid = ["&&", "id", literal_length("id", "operand")]
    choice = call("choosePrefix", "best", "id", "strict", call("knownOrder", "orderRow", at("termValue", "q"), 0))
    probe = trial(["==", at("termOp", "q"), ["text", "lex"]],
        ["var", "operand", at("termA", "q")],
        ["var", "id", literal_id("operand")], trial(valid, ["var", "pick", choice],
            trial("pick", ["set", "best", "id"], ["set", "strict", ["==", "pick", 2]])))
    limit = call("textBytes", at("hi", at("axisRow", "j")))
    grow = trial(["&&", "best", ["<=", ["+", call("len", "best"), "strict"], limit]],
        ["set", "sample", "best"], trial("strict", extend("best", ["text", "\t"])),
        ["set", "copied", call("len", "sample")], ["set", "width", call("max", "width", "copied")])
    propose = [["var", "best", 0], ["var", "strict", 0],
               ["var", "q", ["?:", "orderRow", at("termCount"), 0]],
               ["while", "q", [["set", "q", ["-", "q", 1]], probe]], grow]
    free = ["<", "position", 0]
    default = call("part", ["text", "ABCDEFGH"], ["%", ["-", "sample", 1], 8], 1)
    ordered = call("part", ["text", " !{|}~"], call("min", "position", 5), 1)
    repeat = [["set", "sample", ["?:", free, default, ordered]], ["var", "copied", 1], *propose,
              ["while", ["<", "copied", "width"], [
                  ["var", "chunk", call("min", "copied", ["-", "width", "copied"])],
                  extend("sample", call("spanText", "sample", 0, "chunk")),
                  ["set", "copied", ["+", "copied", "chunk"]]]]]
    alphabet = ["text", "".join(map(chr, range(32, 127)))]
    octet = call("byte", "sample", "index")
    low, high = at("lo", "cell"), at("hi", "cell")
    amend = trial(["==", "index", at("hi", "indexRow")],
        ["var", "offset", call("printableOffset", "index", "width", low, high)],
        trial(["&&", [">=", "offset", 0], ["||", ["<", octet, low], [">", octet, high]]],
              ["set", "patch", call("part", alphabet, "offset", 1)]))
    literal = ["&&", ["&&", "id", ["==", at("formKind", "indexRow"), ["text", "ends"]]],
               literal_length("id", "cell")]
    position = call("spanPosition", at("lo", "beginRow"), at("hi", "beginRow"),
                    at("lo", "endRow"), at("hi", "endRow"), "width", call("len", "id"))
    span = [["var", "id", literal_id("cell")],
            trial(literal, ["var", "beginRow", at("formA", "indexRow")], ["var", "endRow", at("formB", "indexRow")],
                  ["set", "index", position], trial([">=", "index", 0], ["set", "patch", "id"]))]
    match = ["&&", ["||", ["==", "kind", ["text", "byte"]], ["==", "kind", ["text", "span"]]],
             ["==", call("knownOrder", at("termA", "t"), at("axisRow", "j"), 1), 0]]
    suffix = call("spanText", "sample", ["+", "index", call("len", "patch")], "width")
    replace = trial(match, ["var", "indexRow", at("termB", "t")], ["var", "cell", at("termValue", "t")],
        ["var", "patch", 0], ["var", "index", at("lo", "indexRow")],
        ["if", ["==", "kind", ["text", "byte"]], [amend], span],
        trial("patch", ["set", "sample", call("assembleText", call("spanText", "sample", 0, "index"), "patch", suffix)]))
    param_kind = at("paramUnit", ["+", ["*", "s", 8], "param"])
    materialize = ["if", ["&&", ["==", param_kind, ["text", "$string"]], "sample"], [
        ["var", "width", call("textBytes", "sample")],
        ["var", "candidate", call("literalId", "sample", "sample", at("strings", 1))],
        ["if", ["&&", ["&&", free, "candidate"], ["==", call("len", "candidate"), "width"]],
         [["set", "sample", "candidate"]], repeat],
        ["var", "t", 0], ["while", ["<", "t", at("termCount")], [
            ["var", "kind", at("termOp", "t")], replace,
            ["set", "t", ["+", "t", 1]]]]], []]
    axis = at("axisRow", "j")
    varying = ["!=", at("lo", axis), at("hi", axis)]
    same = ["==", call("knownOrder", at("termA", "p"), axis, 1), 0]
    lex = ["&&", ["==", at("termOp", "p"), ["text", "lex"]], same]
    choose = ["if", ["&&", ["==", param_kind, ["text", "$string"]], varying], [
        ["var", "p", 0], ["while", ["<", "p", at("termCount")], [
            ["if", lex, [["set", "orderRow", at("termValue", "p")], ["set", "position", at("lo", "orderRow")]], []],
            ["set", "p", ["+", "p", 1]]]]], []]
    prefix = ["if", ["&&", ["!", "sample"], [">", "position", 0]],
              [["set", "sample", call("part", ["text", "~~~~~~~~"], 0, call("min", "position", 8))]], []]
    require(bodies["confirmEntry"] == [
        ["var", "j", 0], ["var", "base", 0],
        ["while", ["<", "j", at("inputs", "s")], [
            ["var", "width", at("extent", parameter_row(["+", ["*", "s", 8], "j"]))],
            ["if", "width", [
                ["set", arg("j"), "base"], ["set", "base", call("reserveCells", "base", "width")],
                reject(["<", "base", 0])], [["set", arg("j"), at("low", "j")]]], step]],
        ["while", "base", [["set", "base", ["-", "base", 1]], ["set", at("chosenCell", "base"), 0]]],
        ["set", "j", 0],
        ["while", ["<", "j", "n"], [
            ["set", sample, ["+", ["?:", "useUpper", at("axisCeil", "j"), at("axisBase", "j")], at("axisOffset", "j")]],
            ["var", "param", ["-", -1, at("axisSource", "j")]],
            ["if", [">=", "param", 0], [
                outside(sample, at("low", "param"), at("high", "param")), ["var", "sample", sample],
                ["var", "position", -1], ["var", "orderRow", 0], choose, materialize, prefix, ["set", arg("param"), "sample"]], []], step]],
        ["return", ["&&", call("evaluateGuard", pre), at("evalValue", pre)]]],
        "confirmEntry: missing concrete precondition")

    # Every normalized width comes from its registered original row.
    # Reinitialize the unused tail before using the full 16-slot formula.
    base = at("origin", "original")
    left, right = at("lo", "bound"), at("hi", "bound")
    slots = [cell(t, "j") for t in ("axisBase", "axisCeil", "axisMin", "axisMax")]
    width, distance = at("axisWidth", "j"), at("axisOffset", "j")
    require(bodies["entryWitness"][:4] == [
        ["var", "j", 0], ["var", "hasWideAxis", 0],
        ["while", ["<", "j", "n"], [
            ["var", "original", at("axisRow", "j")],
            ["var", "bound", call("refine", call("copyVal", "original", 0), at("intentLine", "s"))],
            reject([">", left, right]), ["var", "width", at("delta", ["+", ["*", "original", 16], "j"])],
            ["var", "unit", call("trialAxis", *slots, base, "width", left, right)],
            ["set", width, "unit"],
            ["if", ["&&", ["!", "width"], ["!=", left, right]], [["set", "hasWideAxis", 1]], []],
            ["set", distance, at("axisMin", "j")], step]],
        ["while", ["<", "j", 16], [["set", width, 1], ["set", distance, 0], step]]],
        "entryWitness: invalid coordinate initialization")

    def evaluation(row):
        return call("entryValue", at("origin", row), ["slice", "delta", ["*", row, 16], 16],
                    "axisWidth", "axisOffset")

    for owner, row in (("entryWitness", "i"), ("separateIndices", "indexRow")):
        require([s[-1] for s in graph_statements(raw[owner]) if "entryValue" in s[0]] == [evaluation(row)],
                owner + ": incorrect affine evaluation")
    require([s[-1] for s in graph_statements(raw["separateIndices"]) if "excludeOffset" in s[0]] ==
            [call("excludeOffset", "span", "width", "gap", distance, at("axisMin", "j"))],
            "separateIndices: wrong excluded position")

    def coefficient(row, col):
        return at("delta", ["+", ["*", row, 16], col])

    def pin(sign):
        return call("projectEquations", "a", "b", sign, "n")

    pair = [["var", "plus", pin(1)], ["var", "minus", pin(-1)],
            ["if", ["&&", ["<", "plus", 0], ["<", "minus", 0]], [["do", pin(0)]], []]]
    for row, start in (("b", ["+", "a", 1]), ("a", 1)):
        pair = [["var", row, start], ["while", ["<=", row, at("facts")], [
            ["if", equation(row), pair, []], ["set", row, ["+", row, 1]]]]]
    require(bodies["entryWitness"][4:6] == pair, "entryWitness: incorrect equation pairs")
    require(bodies["separateIndices"][2][2][:3] == [
        ["var", "width", coefficient(at("axisRow", "j"), "j")],
        ["var", "linked", at("facts")],
        ["while", "linked", [
            ["if", ["&&", equation("linked"), coefficient("linked", "j")], [["set", "width", 0]], []],
            ["set", "linked", ["-", "linked", 1]]]]], "separateIndices: incorrect linked equations")

    col = coefficient("i", "j")
    single = ["&&", [">=", "single", 0], ["<", "single", "n"]]
    scale = call("exactSlope", coefficient("i", "single"), coefficient(at("axisRow", "single"), "single"))
    tighten = [["var", "multiplier", scale],
               ["var", "lowerLimit", call("scaledBound", 0, at("origin", "i"), "multiplier", "side", 1)],
               ["do", call("raiseTrial", cell("axisMin", "single"), cell("axisOffset", "single"), at("axisMax", "single"),
                           "lowerLimit", "multiplier", "side")]]
    columns = [["var", "rangeSize", coefficient(at("axisRow", "j"), "j")],
               ["if", ["&&", "rangeSize", col], [reject(["%", col, "rangeSize"]),
                   ["set", "single", ["?:", ["<", "single", 0], "j", 16]]], []], step]
    projection = [["set", "j", 0], ["var", "single", -1], ["while", ["<", "j", "n"], columns],
                  ["var", "side", at("direction", "i")], ["if", single, tighten, []]]
    # Move only on an unsatisfied row. Consume the clamped offset,
    # not the proposed displacement, when replacing its contribution.
    move = call("trialMove", "v", "side", "span", "width")
    clamped = call("moveCoordinate", "axisOffset", "j", at("axisMin", "j"), at("axisMax", "j"), move)
    residual = call("trialResidual", "v", "prior", "moved", "span", "width")
    updates = [["var", "prior", distance], ["var", "moved", clamped], ["set", "v", residual]]
    pending = ["&&", ["<", "j", "n"], ["!=", call("sign", "v"), "side"]]
    projection += [["var", "v", evaluation("i")], ["set", "j", 0],
                   ["while", pending, [["var", "width", coefficient(at("axisRow", "j"), "j")],
                                       ["var", "span", col], ["if", ["&&", "width", "span"], updates, []], step]]]
    require([stmt[2] for loop in bodies["entryWitness"] if loop[0] == "while"
             for stmt in loop[2] if stmt[:2] == ["if", call("affineFact", at("choiceKind", "i"))]] == [projection],
            "entryWitness: incorrect affine displacement or residual")

    # Treat all candidate generation as untrusted. Only confirmation may
    # return success. Keep the original symbolic state for the body.
    confirmed = either(call("confirmEntry", "n", "s", 0), ["&&", "hasWideAxis", call("confirmEntry", "n", "s", 1)])
    accepted = ["if", confirmed, [["return", 1]], []]
    added = ["&&", "adjusted", call("confirmEntry", "n", "s", 0)]
    axis = at("axisRow", "j")
    unfit = either([">=", at("axisBase", "j"), at("axisCeil", "j")],
                   ["&&", ["!=", axis, "left"], ["!=", axis, "right"]])
    count, op = at("orderCount"), at("formKind", "root")
    plus = ["==", op, ["text", "+"]]
    total = at("lo", "total")
    adjust = [["var", "first", ["==", axis, "left"]],
              ["var", "mode", ["?:", plus, 0, ["?:", "first", 1, -1]]],
              ["var", "peer", at("lo", ["?:", "first", "right", "left"])],
              ["var", "point", call("inverseEnd", total, total, "peer", "peer", "mode", 0)],
              ["set", "adjusted", call("alignTrial", cell("axisBase", "j"), at("axisCeil", "j"), "point", "adjusted")]]
    choose = [["var", "left", at("identity", at("formA", "root"))],
              ["var", "right", at("identity", at("formB", "root"))], ["set", "j", 0],
              ["while", ["&&", ["<", "j", "n"], unfit], [step]], ["if", ["<", "j", "n"], adjust, []]]
    align = [["set", "pos", ["-", "pos", 1]],
             ["var", "total", call("boundRow", "termValue", "orderLeft", "orderRight", 0, count, "pos")],
             ["var", "root", at("formRow", "total")],
             ["if", either(plus, ["==", op, ["text", "-"]]), choose, []]]
    # Truncating division. Only consume later terms of the same path,
    # with the same dividend identity and a matching nonzero singleton.
    def divided(token):
        return either(["==", token, ["text", "/"]], ["==", token, ["text", "%"]])

    def trial(axis_index, row, value):
        return ["set", "changed", call("setTrial", cell("axisBase", axis_index),
                cell("axisOffset", axis_index), at("lo", row), at("hi", row), value, "changed")]

    def back(name):
        return ["set", name, ["-", name, 1]]

    same = ["==", at("identity", at("termA", "childPos")), "trialRow"]
    def orient(value):
        return call("orientTrial", value, "reverse")

    quotient = ["==", "trialOp", ["text", "/"]]
    link = call("trialLink", "divisor", at("lo", "operand"), at("hi", "operand"))
    begin = call("beginDigit", cell("termChain", "childPos"), cell("termTrial", "childPos"),
                 at("lo", "partRow"), at("hi", "partRow"), "reverse",
                 ["&&", quotient, ["<", "d", 0]], "digitHead", "carry")
    start = call("quotientStart", call("trialProduct", "endpoint", "d"), call("remainderBound", "d"))
    end = orient(["?:", "reverse", at("lo", "partRow"), at("hi", "partRow")])
    attach = [["set", "divisor", "d"], ["var", "partRow", at("termValue", "childPos")],
              ["do", begin], ["set", "digitHead", "childPos"],
              ["var", "endpoint", orient(at("termTrial", "childPos"))],
              ["if", quotient, [["set", "floorValue", call("max", "floorValue", start)]],
               [["set", "firstDigit", call("max", "firstDigit", "endpoint")],
                ["set", "lastDigit", call("min", "lastDigit", end)]]]]
    collect = [["var", "trialOp", at("termOp", "childPos")],
               ["if", ["&&", divided("trialOp"), same], [
                   ["var", "operand", at("termB", "childPos")], ["var", "d", link], ["if", "d", attach, []]], []],
               ["set", "childPos", ["+", "childPos", 1]]]

    # Each child follows its parent. The head therefore decreases on
    # writeback. Reuse the consumed links as one-based parent positions.
    idx = ["-", "trialPos", "n"]
    is_axis = ["<", "trialPos", "n"]
    parent = ["?:", is_axis, 0, ["+", idx, 1]]
    descending = ["&&", [">=", "trialPos", "n"], ["<", at("termChain", idx), 0]]
    reconstruct = ["if", [">=", "trialPos", "n"], [["set", at("termTrial", idx), "floorValue"]],
                   [trial("trialPos", "trialRow", "floorValue")]]
    gap = call("shiftTotal", "wanted", "currentDigit", 1)

    def operands(index):
        return at("lo", at("termB", index)), ["==", at("termOp", index), ["text", "%"]]

    write = call("carryDigit", cell("termTrial", "digitHead"), "floorValue", *operands("digitHead"),
                 "carry", "digitHead", cell("termChain", "digitHead"), parent)
    solve = [["var", "currentDigit", call("trialPart", "floorValue", "divisor", 1)],
             ["var", "wanted", call("trialDigit", "floorValue", "currentDigit", "firstDigit", "lastDigit")],
             ["var", "distance", call("residueDistance", gap, call("remainderBound", "divisor"))],
             ["set", "floorValue", orient(call("advanceDigit", "floorValue", "wanted", "distance"))],
             ["while", [">=", "digitHead", 0], [["set", "digitHead", write]]],
             ["if", ["!", "carry"], [reconstruct], []]]
    part = call("trialPart", at("termTrial", ["-", "parent", 1]), *operands("i"))
    refresh = [["var", "parent", at("termChain", "i")],
               ["if", [">", "parent", 0], [["set", at("termTrial", "i"), part]], []],
               ["set", "i", ["+", "i", 1]]]
    passes = ["*", 2, "spanRows"]
    minimum = call("max", at("lo", "trialRow"),
                   call("shiftTotal", at("axisBase", "trialPos"), at("axisMin", "trialPos"), 0))
    project = [["var", "carry", [">", "visits", "spanRows"]],
               ["var", "trialPos", ["?:", "carry", ["-", passes, "visits"], ["-", "visits", 1]]], back("visits"),
               ["var", "trialRow", ["?:", is_axis, at("axisRow", "trialPos"), at("termValue", idx)]],
               ["var", "reverse", descending],
               ["var", "floorValue", ["?:", is_axis, minimum, orient(at("termTrial", idx))]], ["var", "divisor", 0],
               ["var", "digitHead", -1], ["var", "firstDigit", str(MIN)], ["var", "lastDigit", str(MAX)],
               ["var", "childPos", parent],
               ["while", ["<", "childPos", "terms"], collect], ["if", "divisor", solve, []]]

    prev = ["-", "t", 1]
    selected = at("termValue", prev)
    align_peer = [["var", "otherRow", ["?:", ["==", selected, "leftPeer"], "rightPeer", "leftPeer"]],
                  ["set", "j", 0], ["while", ["&&", ["<", "j", "n"], ["!=", axis, "otherRow"]], [step]],
                  ["if", ["<", "j", "n"], [trial("j", "otherRow", at("termTrial", prev))], []]]
    skip = ["&&", ["&&", "t", ["!=", selected, "leftPeer"]], ["!=", selected, "rightPeer"]]
    peers = [["var", "leftPeer", at("orderLeft", "peerEdge")],
             ["if", ["&&", "leftPeer", ["!", at("orderDir", "peerEdge")]], [
                 ["var", "rightPeer", at("orderRight", "peerEdge")], ["var", "t", "terms"],
                 ["while", skip, [back("t")]], ["if", ["&&", "t", divided(at("termOp", prev))], align_peer, []]], []],
             back("peerEdge")]
    last = at("termOp", ["-", "terms", 1])
    trim = ["&&", ["&&", "terms", ["!=", last, ["text", "/"]]], ["!=", last, ["text", "%"]]]
    checked = ["&&", "changed", call("confirmEntry", "n", "s", 0)]
    tail = [
        accepted, ["if", ["&&", [">=", at("readCount"), 2], call("separateIndices", "n")], [accepted], []],
        ["var", "pos", ["?:", "hasWideAxis", ["*", 2, count], 0]],
        *debit(["*", "pos", ["+", "n", 1]], "trialCharged"), ["var", "adjusted", 0],
        ["while", "pos", align], ["if", added, [["return", 1]], []],
        ["var", "terms", at("termCount")], ["while", trim, [back("terms")]], reject(["!", "terms"]),
        ["var", "spanRows", ["+", "terms", "n"]], *debit(STEP_COSTS["entryWitness"][-1], "paid"),
        ["var", "changed", 0], ["set", "i", 0],
        ["while", ["<", "i", "terms"], [["set", at("termTrial", "i"), at("lo", at("termValue", "i"))],
                                          ["set", at("termChain", "i"), 0],
                                          ["set", "i", ["+", "i", 1]]]],
        ["var", "visits", passes], ["while", "visits", project],
        ["var", "peerEdge", count], ["set", "i", 0], ["while", ["&&", "peerEdge", ["<", "i", "terms"]], refresh],
        ["while", "peerEdge", peers], ["return", checked]]
    require(bodies["entryWitness"][-len(tail):] == tail and returns("entryWitness") == [0, 0, 1, 1, 1, 0, checked],
            "entryWitness: unconfirmed candidate")

    witness = at("witness")
    pending = ["!=", witness, 1]
    path = bodies["checkPath"]
    require(path[6][2][1][3] == [
        ["var", "axis", at("axes")], ["var", "v", call("interval", at("low", "j"), at("high", "j"), 1)],
        ["var", "nextAxis", call("entryAxis", "axisRow", "axisSource", "axisKey", "axis", "v", ["-", -1, "j"], 0)],
        ["set", at("axes"), "nextAxis"], ["set", at("env", "j"), "v"]], "checkPath: wrong scalar axis")
    require(path[7:9] == [
        ["if", pre, [
            ["set", at("collecting"), 1], ["var", "accepts", at("lo", call("symbolic", pre, 0, 1))],
            ["set", at("collecting"), 0], reject(["!", "accepts"]),
            reject(call("propagateEntry", at("axes"), at("intentLine", "s")))], []],
        ["if", pending, [
            ["var", "scratchStart", at("top")],
            ["set", witness, ["?:", either(["!", pre], call("entryWitness", at("axes"), "s")), 1, -1]],
            ["set", at("top"), "scratchStart"]], []]], "checkPath: incorrect witness status")
    verify = bodies["verifyOne"]
    reason = ["?:", witness, ["text", "domain-unproved"], ["text", "empty-domain"]]
    # Only the chosen parameter may change between the two checks.
    # The witness belongs to the union, while the path budget is shared.
    invalid = [["do", call("issue", at("fnLine", "f"), ["text", "invalid-proof"], at("split", "f"))]]
    start = ["*", "s", 8]
    cut = at("cut", "f")
    run = ["do", call("checkBox", "f")]
    require(verify == [
        proof_selection(), ["if", ["==", "idx", -2], invalid, []],
        ["do", call("loadDomain", "low", "high", ["slice", "lower", start, 8], ["slice", "upper", start, 8])],
        ["if", [">=", "idx", 0], [
            ["var", "p", ["+", start, "idx"]],
            ["var", "valid", call("firstBox", cell("high", "idx"), at("low", "idx"), cut, at("extent", parameter_row("p")))],
            ["if", ["!", "valid"], invalid, []], run,
            ["do", call("secondBox", cell("low", "idx"), cell("high", "idx"), at("upper", "p"))]], []],
        run, ["if", pending, [["do", call("issue", at("intentLine", "s"), reason, at("intentName", "s"))]], []],
        ["return", 0]], "verifyOne: incorrect proof domain or entry witness")
    writes = [s[2] for s in graph_statements(raw["checkPath"]) if s[1] == "set" and s[2] == witness]
    require(writes == [witness], "checkPath: extra witness write")


def check_equation_projection(procedures):
    """Only current affine equalities may restrict the symbolic input ranges."""
    from prove_runtime import require
    bodies = {p["proc"]: operations(p["body"]) for p in procedures if p["proc"] in EQUATION_PROCEDURES}
    require(bodies.keys() == set(EQUATION_PROCEDURES), "missing equation procedure")

    def occurrences(tree):
        if not isinstance(tree, list):
            return 0
        return int(tree[:2] == ["call", "projectEquations"]) + sum(occurrences(node) for node in tree)

    def advance(name):
        return ["set", name, ["+", name, 1]]

    # The adjacent witness block is checked separately. The loop must be
    # outside that branch and visit only the currently reconstructed facts.
    path = bodies["checkPath"]
    invoke = call("projectEquations", "factId", "otherId", 2, at("axes"))
    require(path[9:11] == [
        ["var", "factId", 1],
        ["while", ["&&", ["<=", "factId", at("facts")], at("axes")], [
            ["if", equation("factId"), [
                ["var", "otherId", "factId"],
                ["while", ["<=", "otherId", at("facts")], [
                    ["if", equation("otherId"), [["do", invoke]], []], advance("otherId")]]], []],
            advance("factId")]]] and occurrences(path) == 1
        and {p["proc"]: occurrences(p["body"]) for p in procedures if "projectEquations" in p["uses"]} ==
            {"checkPath": 1, "entryWitness": 3}
        and next(p["args"] for p in procedures if p["proc"] == "projectEquations") == ["a", "b", "k", "n"],
        "checkPath: invalid equation premise")

    def combine(op, *terms):
        result = terms[0]
        for term in terms[1:]:
            result = [op, result, term]
        return result

    def reject(*conditions):
        return ["if", combine("||", *conditions), [["return", 0]], []]

    def coeff(row, column):
        return at("delta", ["+", ["*", row, 16], column])

    # Each proof checks the complete support, even outside the current
    # input range. A trial may substitute a fixed coordinate. In proof
    # mode that guard short-circuits before reading any candidate cells.
    left, right = coeff("a", "j"), coeff("b", "j")
    pivot = coeff("rowId", "j")
    basis = call("basisWidth", "rowId", at("top"), at("opaque", "rowId"), at("identity", "rowId"),
                 at("origin", "rowId"), ["slice", "delta", ["*", "rowId", 16], 16], pivot)
    fixed = ["&&", ["!", "proof"], ["==", at("axisMin", "j"), at("axisMax", "j")]]
    ax, bx = ["/", "left", "width"], ["/", "right", "width"]
    column = call("equationColumn", ["slice", "residualRow", ["*", "used", 3], 3], "used", "j", "n", ax, bx)
    scan = [
        ["var", "left", ["+", left, ["*", "blend", right]]],
        ["var", "right", ["?:", "blend", 0, right]],
        ["if", ["||", "left", "right"], [
            ["var", "rowId", at("axisRow", "j")],
            ["var", "width", ["?:", ["!", "proof"], pivot, ["?:", [">=", "j", "n"], 0, basis]]],
            reject(["<=", "width", 0], ["%", "left", "width"], ["%", "right", "width"]),
            ["if", fixed, [
                ["set", "u", ["+", "u", ["*", ax, at("axisMin", "j")]]],
                ["set", "v", ["+", "v", ["*", bx, at("axisMin", "j")]]]], [
                ["if", ["&&", "blend", "used"], [["return", -1]], []],
                ["set", "used", column], reject(["==", "used", 3])]]], []], advance("j")]
    project = bodies["projectEquations"]
    require(project[:11] == [
        ["var", "proof", ["==", "k", 2]],
        reject(["&&", "proof", ["||", at("opaque", "a"), at("opaque", "b")]]),
        *debit(["?:", "proof", 33, ["+", "n", 1]]),
        ["var", "blend", ["?:", "proof", 0, "k"]], ["var", "v", at("origin", "b")],
        ["var", "u", ["+", at("origin", "a"), ["*", "blend", "v"]]],
        ["var", "used", 0], ["var", "j", 0],
        ["while", ["<", "j", ["?:", "proof", 16, "n"]], scan],
        reject(["!=", "used", ["?:", ["||", "blend", ["==", "a", "b"]], 1, 2]])],
        "projectEquations: incomplete affine basis")

    # A single axis starts at -u/ax. In the two-axis case divisor
    # still holds ax until both checked numerators have been computed.
    scratch = lambda index: at("residualRow", index)
    require(project[11:15] == [
        ["var", "divisor", scratch(1)], ["var", "first", ["-", "u"]], ["var", "second", 0],
        ["if", ["==", "used", 2], [
            ["var", "bx", scratch(2)], ["var", "ay", scratch(4)], ["var", "by", scratch(5)],
            ["set", "first", minor("ay", "v", "by", "u")],
            ["set", "second", minor("bx", "u", "divisor", "v")],
            ["set", "divisor", minor("divisor", "by", "ay", "bx")]], []]],
        "projectEquations: incorrect determinant")

    def commit(name, *args):
        return ["if", "commit", [["do", call(name, *args)]], []]

    # Both results must pass before any write in the two-axis case.
    # The two branches have disjoint destinations and no shared bounds.
    target = "axisId"
    apply = [
        ["var", "axis", scratch(["*", "j", 3])],
        ["var", "value", call("witnessOffset", ["?:", "j", "second", "first"], "divisor")],
        ["if", "proof", [
            ["var", target, at("axisRow", "axis")],
            ["set", "value", call("forcedInput", at("origin", target), coeff(target, "axis"),
                                  "value", at("lo", target), at("hi", target))],
            reject(["==", "value", "-9223372036854775808"]),
            commit("narrow", cell("lo", target), cell("hi", target), "value", "value")], [
            reject(["<", "value", at("axisMin", "axis")], [">", "value", at("axisMax", "axis")]),
            commit("pinCoordinate", cell("axisMin", "axis"), cell("axisMax", "axis"),
                   cell("axisOffset", "axis"), "value")]],
        advance("j")]
    require(project[15:] == [
        ["var", "commit", ["==", "used", 1]],
        ["while", ["<", "commit", 2], [
            ["set", "j", 0], ["while", ["<", "j", "used"], apply], advance("commit")]],
        ["return", 1]], "projectEquations: unsupported range restriction")

    def resolve(x, y, a, b):
        return call("rootMatch", x, y, at("lo", a), at("hi", a), at("lo", b), at("hi", b))

    roots = resolve("rootA", "rootB", "rootA", "rootB")
    bounds = call("indexBounds", at("lo", "a"), at("hi", "a"), at("lo", "b"), at("hi", "b"))
    ordered = call("indexOrder", call("knownOrder", "a", "b", 0), "rootA", "rootB", at("top"))
    settled = ["if", [">=", "match", 0], [["return", "match"]], []]
    require(bodies["matchCell"][:8] == [
        ["var", "match", bounds], settled,
        ["var", "rootA", at("identity", "a")], ["var", "rootB", at("identity", "b")],
        ["set", "match", ["?:", call("sameTermOperand", "a", "b", -2), 0, ordered]],
        ["if", ["==", "match", -2], [["set", "match", roots]], []], settled,
        ["if", combine("&&", ["||", at("opaque", "a"), at("opaque", "b")],
                       call("sameTermOperand", "a", "b", 0)), [["return", 1]], []]],
        "matchCell: incorrect saved index identity")

    def refined(index):
        return call("checked", call("refine", call("copyVal", index, 0), "at"), "at")

    relative = call("classifyOffset", at("lo", "diff"), at("hi", "diff"))
    unresolved = ["<", "match", 0]
    require(bodies["matchCell"][8:] == [
        ["var", "savedTop", at("top")], ["var", "diff", call("add", "a", "b", -1, "at")],
        ["set", "match", relative],
        ["if", ["&&", unresolved, at("facts")], [
            ["var", "x", refined("a")], ["var", "y", refined("b")],
            ["set", "match", resolve(at("identity", "x"), at("identity", "y"), "x", "y")]], []],
        ["if", ["&&", unresolved, [">=", at("facts"), 2]], [
            ["do", call("inRange", "diff", 0, 0)], ["set", "match", relative]], []],
        ["set", at("top"), "savedTop"], ["return", "match"]], "matchCell: incorrect refined index identity")


def check_join_preamble(source, spec, span):
    """Check the actual helper compiled into every partition before publishing any artifacts."""
    from prove_runtime import require
    prefix = ('/* Generated by Codelang. z_ procedures and the C runtime are unverified. */\n'
              '#include "cl_runtime.h"\n#define cl_text_different strcmp\n#define cl_text_length strlen\n')
    expected = (prefix + join_source(spec, False) + span_source(span) + "static V b_").encode("ascii")
    require(source.startswith(expected), "compiler C preamble differs from verified string helper")


EXEMPTION_FIELDS = ("statements", "expressions", "dependencySlots")


def read_limits(data, *, historical=False):
    """Only old Git baselines may lack per-procedure expression or dependency counts."""
    record = json.loads(data)
    if not isinstance(record, dict):
        raise ValueError("invalid compiler exemption record")
    if historical and all(type(n) is int for n in record.values()):
        # Through 1.139, the root map contained just statement counts.
        old, totals = record, {}
    elif historical and set(record) == {"procedures", "expressions", "dependencySlots"}:
        # From 1.139.1 through 1.144, the two additional counts were global.
        old = record.pop("procedures")
        totals = record
    else:
        if set(record) != {"procedures"} or not isinstance(record["procedures"], dict):
            raise ValueError("missing or unknown compiler exemption fields")
        limits = record["procedures"]
        for name, counts in limits.items():
            if (not isinstance(counts, dict) or set(counts) != set(EXEMPTION_FIELDS)
                    or any(type(n) is not int or n <= 0 for n in counts.values())):
                raise ValueError(f"{name}: invalid compiler exemption limits")
        return limits, {key: sum(row[key] for row in limits.values()) for key in EXEMPTION_FIELDS[1:]}
    if not isinstance(old, dict) or any(type(n) is not int or n <= 0 for n in old.values()):
        raise ValueError("invalid historical compiler exemption limits")
    if any(type(n) is not int or n < 0 for n in totals.values()):
        raise ValueError("invalid historical compiler exemption totals")
    return {name: {"statements": n} for name, n in old.items()}, totals


def native_exemptions(data):
    try:
        return {(path, name) for path, file in json.loads(data).items()
                for name, decl in file["declarations"].items() if decl.get("unverified") is True}
    except (KeyError, TypeError, AttributeError) as exc:
        raise ValueError("invalid native declaration graph") from exc


def compare_exemptions(before, after, old_c, new_c):
    # A deletion cannot pay for a different waiver, even in the same file.
    previous, old_totals = before
    current, totals = after
    for name, counts in current.items():
        if name not in previous:
            raise ValueError(f"{name}: new compiler exemption")
        for field, limit in previous[name].items():
            if field not in counts or counts[field] > limit:
                raise ValueError(f"{name}: exemption limit for {field} cannot exceed {limit}")
    for key, old in old_totals.items():
        if key not in totals or totals[key] > old:
            raise ValueError(f"{key}: exemption total cannot exceed {old}")
    for path, name in sorted(new_c - old_c):
        raise ValueError(f"{path}: {name}: new C exemption")


def check_exemption_history(base=None):
    """Compare both ledgers to the same local commit, without checking out a tree."""
    automatic = base is None
    if automatic:
        if not (ROOT / ".git").exists() or not shutil.which("git"):
            return
        base = "HEAD"

    def git(*args, allow_missing=False):
        result = subprocess.run(["git", *args], cwd=ROOT, capture_output=True)
        if allow_missing and result.returncode == 1:
            return b""  # Fresh repository with no first commit.
        if result.returncode:
            reason = result.stderr.decode(errors="replace").strip() or "unknown revision"
            raise ValueError(f"cannot read exemption baseline {base}: {reason}")
        return result.stdout.strip()

    commit = git("rev-parse", "--verify", "--quiet", "--end-of-options", base + "^{commit}",
                 allow_missing=automatic).decode("ascii")
    if not commit:
        return
    old = read_limits(git("cat-file", "blob", commit + ":bootstrap/exemptions.json"), historical=True)
    old_c = native_exemptions(git("cat-file", "blob", commit + ":bootstrap/native.json"))
    limits = read_limits(EXEMPTIONS.read_bytes())
    native = native_exemptions(RECORD.read_bytes())
    compare_exemptions(old, limits, old_c, native)
    previous, old_totals = old
    current, totals = limits
    changes = ", ".join(f"{old_totals.get(key, 'unrecorded')} -> {value} {key}" for key, value in totals.items())
    previous_count = sum(row["statements"] for row in previous.values())
    current_count = sum(row["statements"] for row in current.values())
    print(f"Exemptions vs {commit[:12]}: {len(previous)} -> {len(current)} procedures, "
          f"{previous_count} -> {current_count} statements, {changes}, "
          f"{len(old_c)} -> {len(native)} C declarations.")


def expression_size(expr):
    # The graph represents a name or number as one scalar. For a call
    # or buffer access the name is part of the operator, not a child.
    if not isinstance(expr, list) or expr[0] in ("text", "num"):
        return 1
    start = 2 if expr[0] in ("call", "at", "slice", "span") else 1
    return 1 + sum(expression_size(child) for child in expr[start:])


def exemption_size(proc):
    # Each uses list and each statement list owns a terminating slot.
    count, nodes, slots = 0, 0, len(proc["uses"]) + 1
    for deps, kind, *args in graph_statements(proc["body"]):
        count += 1
        slots += len(deps) + 1
        if kind in ("if", "while"):
            args = args[:1]  # graph_statements visits the nested bodies.
        elif kind == "var":
            args = args[1:]  # The new name is not an input expression.
        nodes += sum(expression_size(arg) for arg in args)
    return count, nodes, slots


def check_exemptions(graph, ledger=EXEMPTIONS):
    """Pin each bootstrap waiver independently of regenerable contract and effect locks."""
    from prove_runtime import require
    limits, totals = read_limits(ledger.read_bytes())
    for f in graph["functions"]:
        require(f["unverified"] is False and "allows" not in f, f["fn"] + ": new compiler exemption")
    seen = set()
    for proc in graph["procedures"]:
        name = proc["proc"]
        require(proc["unverified"] is True and name not in seen and name in limits,
                name + ": unreviewed compiler exemption")
        seen.add(name)
        for key, actual in zip(EXEMPTION_FIELDS, exemption_size(proc)):
            recorded = limits[name][key]
            require(actual <= recorded, f"{name}: exemption grew from {recorded} to {actual} {key}")
            require(actual == recorded, f"{name}: lower {key} limit from {recorded} to {actual}")
    for name in limits:
        require(name in seen, f"{name}: remove unused exemption")
    return len(seen), sum(row["statements"] for row in limits.values()), totals


def audit_compiler(clc, source=None):
    check_exemption_history()
    project = ROOT / "compiler"
    graph = subprocess.check_output([clc, "graph", project / "compiler.cl",
                                     "--require-contracts", project / "contracts.json",
                                     "--require-effects", project / "effects.json"])
    audit_graph(json.loads(graph), source)


def audit_graph(parsed, source=None):
    """Audit exactly the checked graph consumed by either compiler backend."""
    try:
        procedures = parsed["procedures"]
        check_definition_storage(dict(parsed["buffers"]))
        check_expression_storage(procedures, dict(parsed["buffers"]))
        check_dispatch_tables(parsed)
        check_exclusion_contracts(parsed["functions"])
        check_literal_layout(procedures)
        check_cursor_contracts(parsed["functions"])
        check_registration(parsed["functions"])
        check_declarations(procedures)
        check_format_contracts(parsed["functions"])
        check_format_output(procedures)
        check_unit_contracts(parsed["functions"])
        if source is not None:
            specs = {f["fn"]: f for f in parsed["functions"]}
            check_join_preamble(source, specs["emitJoin"], specs["emitSpan"])
        check_unit_storage(procedures, dict(parsed["buffers"]))
        check_token_storage(procedures, dict(parsed["buffers"]))
        check_coefficient(procedures)
        check_frame_access(procedures)
        check_argument_layout(procedures, parsed["functions"])
        check_choice_rules(parsed["functions"])
        check_contract_import(procedures)
        check_range_flow(procedures)
        check_range_rules(parsed["functions"])
        check_trace_storage(procedures, parsed["functions"])
        check_product_evidence(procedures, parsed["functions"])
        check_value_arguments(procedures)
        check_interval_rules(parsed["functions"])
        check_reconstruction_rules(parsed["functions"])
        check_interval_calls(procedures)
        check_shift_contract(parsed["functions"])
        check_term_evidence(procedures)
        check_edge_index(procedures)
        check_partition_rules(parsed["functions"])
        check_entry_contracts(parsed["functions"])
        check_entry_witness(procedures)
        check_equation_projection(procedures)
        check_write_rules(parsed["functions"])
        check_write_history(procedures)
        check_step_meter(procedures)
        check_order_search(procedures)
        check_lookup_rules(parsed["functions"])
        check_window_rules(parsed["functions"])
        check_windows(procedures)
        check_peak_rules(parsed["functions"])
        check_integer_rules(parsed["functions"])
        check_definition_rules(parsed["functions"])
        check_snapshot_lookup(procedures)
        check_propagation(procedures)
        check_copy_sources(procedures)
        exempt, statements, totals = check_exemptions(parsed)
        strict = len(parsed["functions"])
    except (IndexError, KeyError, TypeError) as exc:
        raise ValueError("unexpected compiler graph structure") from exc
    print("Checked compiler dispatch, nominal units, string joins, output formatters, packed tokens, signed coefficients, literal layout, concrete frame accesses, argument layout, contract imports, local graph storage, "
          "symbolic comparisons, arithmetic terms, product bounds, dependency lists, local scopes and schedules, "
          "entry witnesses, scaled ranges, versioned read hints, equation projections, "
          "expression construction, array window bounds, write histories and step charges.")
    print(f"Compiler graph: {strict} strict definitions, 0 allows definitions, "
          f"{exempt} exempt definitions, {statements} statements, {totals['expressions']} expressions "
          f"and {totals['dependencySlots']} dependency slots in exempt bodies.")


def tree(node):
    """Compare ASTs including declaration types and literals, ignoring coordinates."""
    return (type(node).__name__, tuple(getattr(node, k) for k in node.attr_names),
            tuple((k, tree(child)) for k, child in node.children()))


def check_builtin(f, seen):
    from pycparser import c_ast as c
    from prove_runtime import require, text_type
    name = f.decl.name[2:]
    sig = f.decl.type
    require(name in BUILTINS and name not in seen and f.decl.storage == ["static"]
            and not f.decl.funcspec and isinstance(sig, c.FuncDecl) and sig.args
            and text_type(sig.type) == "V" and not f.param_decls, "builtin definition " + name)
    params = sig.args.params
    if BUILTINS[name]:
        require(len(params) == BUILTINS[name] and all(isinstance(p, c.Decl)
                and text_type(p.type) == "V" for p in params), "builtin parameters " + name)
    else:
        require(len(params) == 1 and isinstance(params[0], c.Typename)
                and text_type(params[0].type) == "void", "builtin void prototype " + name)
    seen.add(name)


def check_disabled_cache(f):
    """The no-store build may discard arguments but can never claim a hit."""
    from pycparser import c_ast as c
    from prove_runtime import decimal, identifier, require, text_type
    params = [p.name for p in f.decl.type.args.params if isinstance(p, c.Decl)]
    body = f.body.block_items
    require(body and len(body) == len(params) + 1 and isinstance(body[-1], c.Return)
            and decimal(body[-1].expr) == 0, "disabled cache must return zero")
    for arg, stmt in zip(params, body):
        require(isinstance(stmt, c.Cast) and text_type(stmt.to_type.type) == "void"
                and identifier(stmt.expr, arg), "side effect in disabled cache")


def cache_functions(ast):
    from pycparser import c_ast as c
    return {f.decl.name: tree(f) for f in ast.ext
            if isinstance(f, c.FuncDef) and (f.decl.name in CACHE_STUBS or f.decl.name.startswith("cache_"))}


def runtime_variant(ast, mode=None, expected=None, cache=None, verified=None):
    """Check ownership separately from the common proof over the default AST."""
    from pycparser import c_ast as c
    from prove_runtime import ARG_STORAGE, CAPTURE_STORAGE, PROVEN, TEXT_STORAGE, require, runtime_layout, text_type
    from prove_stream import check_put

    class ReadOnlyCasts(c.NodeVisitor):
        # The two headers use pointer casts only to view bytes. Reject
        # casting away const even when the source is a local alias. Calls
        # through external interfaces still require a non-mutation premise.
        def visit_Cast(self, node):
            dest = node.to_type.type
            if isinstance(dest, c.PtrDecl):
                require(isinstance(dest.type, c.TypeDecl) and dest.type.quals == ["const"]
                        and text_type(dest) in ("const char *", "const unsigned char *"),
                        "runtime cast to a writable pointer")
            self.generic_visit(node)

    ReadOnlyCasts().visit(ast)
    limits = runtime_layout(ast, mode)
    functions, assumptions, builtins, full = {}, [], set(), {}
    capture_users = {"z_capture", "cl_write", "cl_take_capture", "z_finish", "z_matchFile"}
    if cache is not None:
        capture_users |= CACHE_STUBS
    for node in ast.ext:
        name = node.decl.name if isinstance(node, c.FuncDef) else None
        symbols = refs(node)
        if name not in capture_users:
            require(not (CAPTURE_STORAGE | {"cl_take_capture"}).intersection(symbols),
                    "unexpected capture state access")
        if name not in ("cl_enter", "cl_leave"):
            require("cl_depth" not in symbols, "unexpected depth access")
        if isinstance(node, c.Decl):
            require(node.name not in PROVEN and not (node.name or "").startswith("z_"),
                    "unexpected native redeclaration")
        if isinstance(node, c.StaticAssert) or (isinstance(node, c.Typedef) and node.name == "V"):
            assumptions.append(tree(node))
        if isinstance(node, c.FuncDef):
            require(name not in full, name + " duplicate definition")
            full[name] = node
            if name.startswith("z_"):
                check_builtin(node, builtins)
            if name in CACHE_STUBS and cache is None:
                check_disabled_cache(node)
            if name in PROVEN:
                functions[name] = tree(node)
            if name in TEXT_ACCESS:
                continue  # Each is checked by prove() on the identical default AST.
            if name == "z_put":
                check_put(node)
                continue
        if name not in ("z_nargs", "z_arg", "z_failAt"):
            require(not ARG_STORAGE.intersection(symbols), "unexpected argument vector access")
        # Reject even taking the address of storage, including in a global
        # initializer. Inspect all references before subtracting local names.
        require(not TEXT_STORAGE.intersection(symbols), "unexpected direct text table access")
    require(builtins == BUILTINS.keys(), "missing runtime builtin")
    require(functions.keys() == PROVEN, "missing native definition")
    if cache is not None:
        from prove_capture_cache import cache_widths, check_cache_layout, check_cache_protocol
        require(assumptions and assumptions.pop() == tree(cache_widths()), "cache pointer and file widths")
    result = (functions, limits, assumptions)
    if expected is not None:
        require(result == expected, "runtime variant changes a verified definition or capacity")
    if cache is not None:
        require(cache_functions(ast) == cache, "enabled cache differs from reviewed implementation")
        rules = check_cache_protocol(full, check_cache_layout(ast))
        require(cache.keys() == rules.keys(), "missing cache function rule")
        if verified is not None:
            verified.update(rules)
    return result


def check_runtime_variants(cc, ast):
    default = runtime_variant(ast)
    cache = cache_functions(syntax(cc, RUNTIME[1]))
    for mode in (None, "CL_PART", "CL_OWNER"):
        flags = (mode,) if mode else ()
        if mode:
            runtime_variant(syntax(cc, RUNTIME[0], flags), mode, default)
        with_cache = syntax(cc, RUNTIME[0], (*flags, "_WIN32", "CLC_LOCAL_CACHE"))
        runtime_variant(with_cache, mode, default, cache)


def operation(node, locals_, generator):
    from pycparser import c_ast as c
    if node is None:
        return []
    part = lambda n: operation(n, locals_, generator)
    inputs = lambda n: sorted(refs(n))
    if isinstance(node, c.Compound):
        return [part(st) for st in node.block_items or ()]
    if isinstance(node, c.DeclList):
        return [part(st) for st in node.decls]
    if isinstance(node, c.Decl):
        locals_.add(node.name)
        return ["var", node.name, inputs(node)]
    if isinstance(node, c.Assignment):
        reads = refs(node.rvalue)
        if node.op != "=" or not isinstance(node.lvalue, c.ID):
            reads |= refs(node.lvalue)
        return [node.op, generator.visit(node.lvalue), sorted(reads)]
    if isinstance(node, c.If):
        return ["if", inputs(node.cond), part(node.iftrue), part(node.iffalse)]
    if isinstance(node, c.For):
        return ["for", part(node.init), inputs(node.cond), part(node.next), part(node.stmt)]
    if isinstance(node, (c.While, c.DoWhile, c.Switch)):
        return [node.__class__.__name__, inputs(node.cond), part(node.stmt)]
    if isinstance(node, (c.Case, c.Default)):
        return ["case", inputs(getattr(node, "expr", None)), [part(st) for st in node.stmts]]
    if isinstance(node, c.Return):
        return ["return", inputs(node.expr)]
    if isinstance(node, c.Cast):
        return ["cast", inputs(node.expr)]
    if isinstance(node, c.UnaryOp):
        return [node.op, generator.visit(node.expr), inputs(node.expr)]
    if isinstance(node, c.FuncCall):
        return ["call", generator.visit(node.name), inputs(node.args)]
    if isinstance(node, (c.Break, c.Continue, c.EmptyStatement)):
        return [node.__class__.__name__]
    raise ValueError(f"unhandled C statement {type(node).__name__} at {node.coord}")


def inspect(cc, name):
    from pycparser import c_ast as c, c_generator
    from prove_runtime import ARG_STORAGE, PROVEN, ASSUMPTIONS, TEXT_STORAGE, check_macros, prove
    generator = c_generator.CGenerator()
    declarations = {}
    ast = syntax(cc, name)
    reference_proofs = {}
    if name.startswith("src/"):
        import prove_reference as reference
        rule = {
            "src/cl.h": reference.prove_same, "src/parse.c": reference.prove_parser,
            "src/resolve.c": reference.prove_resolver, "src/proof.c": reference.prove,
            "src/run.c": reference.prove_run, "src/emit.c": reference.prove_emit,
            "src/diagnostic.c": reference.prove_diagnostic, "src/main.c": reference.prove_main,
        }.get(name)
        if rule:
            reference_proofs = rule(ast)
    elif name == RUNTIME[0]:
        check_macros(source(name))
        prove(ast)
        check_runtime_variants(cc, ast)
    elif name == RUNTIME[1]:
        if (TEXT_STORAGE | ARG_STORAGE).intersection(refs(ast)):
            raise ValueError("unexpected direct text table access in local_cache.h")
        # The standalone dependency graph must describe exactly the code
        # checked with the runtime storage and the target assumptions.
        cache_proofs = {}
        enabled = syntax(cc, RUNTIME[0], ("_WIN32", "CLC_LOCAL_CACHE"))
        runtime_variant(enabled, cache=cache_functions(ast), verified=cache_proofs)
    for n in ast.ext:
        if isinstance(n, c.FuncDef):
            symbol = n.decl.name
            if symbol == "same" and name != "src/cl.h":
                continue
            args = n.decl.type.args
            params = [x.name for x in args.params if isinstance(x, c.Decl)] if args else []
            local = set(params)
            block = operation(n.body, local, generator)
            if name == RUNTIME[0] and symbol in PROVEN:
                status = dict(proof=symbol)
                if symbol in ASSUMPTIONS:
                    status["assumes"] = ASSUMPTIONS[symbol]
            elif name == RUNTIME[0] and symbol in CACHE_STUBS:
                status = dict(proof=symbol, assumes=["local cache disabled"])
            elif name == RUNTIME[1] and symbol in cache_proofs:
                status = dict(proof=symbol, assumes=cache_proofs[symbol])
            elif symbol in reference_proofs:
                status = dict(proof=symbol)
                if reference_proofs[symbol]:
                    status["assumes"] = reference_proofs[symbol]
            else:
                # An unchecked declaration stays visible for review in --preview.
                status = dict(proof_required=True)
            declarations[symbol] = dict(**status, args=params, uses=sorted(refs(n.body) - local), body=block)
        elif isinstance(n, c.Decl) and n.name and not isinstance(n.type, c.FuncDecl) and "extern" not in n.storage:
            declarations[n.name] = dict(storage=True, uses=sorted(refs(n)))
    return dict(sha256=fingerprint(name), declarations=declarations)


def render(graph):
    # One line per declaration for readable review diffs.
    compact = lambda v: json.dumps(v, separators=(",", ":"))
    blocks = []
    for file, info in graph.items():
        lines = [f'    {compact(k)}:{compact(v)}' for k, v in info["declarations"].items()]
        blocks.append(f'  "{file}":{{"sha256":"{info["sha256"]}","declarations":{{\n'
                      + ",\n".join(lines) + "\n  }}")
    return "{\n" + ",\n".join(blocks) + "\n}\n"


def check_native_graph(graph, expected):
    for file, info in graph.items():
        for name, record in info["declarations"].items():
            if not record.get("storage") and (record.get("proof") != name or record.get("unverified")):
                raise ValueError(f"{file}: {name} requires a native proof rule")
    if expected != graph:
        for file in sorted(set(expected) | set(graph)):
            left, right = [x.get(file, {}).get("declarations", {}) for x in (expected, graph)]
            changed = [k for k in set(left) | set(right) if left.get(k) != right.get(k)]
            if changed:
                raise ValueError(f"{file}: native declaration mismatch: {', '.join(sorted(changed))}")
        raise ValueError("native implementation changed, review source and dependency graph together")


def audit(cc, preview):
    # The stored graph is a comparison target. It grants no C exemptions.
    graph = {name: inspect(cc, name) for name in RUNTIME + REFERENCE}
    if preview:
        sys.stdout.write(render(graph))
        return
    check_native_graph(graph, json.loads(RECORD.read_text(encoding="utf-8")))
    for files, label in ((RUNTIME, "runtime"), (REFERENCE, "reference")):
        count = sum(d.get("unverified", False) for f in files for d in graph[f]["declarations"].values())
        proofs = sum("proof" in d for f in files for d in graph[f]["declarations"].values())
        kind = "guards" if files is RUNTIME else "functions"
        print(f"{label}: {proofs} checked {kind}, {count} explicit C exemptions, dependencies checked")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", default="gcc")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--compiler", help="validate the compiler project's builtin and operator tables")
    mode.add_argument("--preview", action="store_true", help="print a candidate graph for review")
    mode.add_argument("--exemptions-since", metavar="REV", help="compare compiler and C exemptions with a Git revision")
    args = parser.parse_args()
    try:
        if args.exemptions_since is not None:
            check_exemption_history(args.exemptions_since)
        elif args.compiler:
            audit_compiler(args.compiler)
        else:
            audit(args.cc, args.preview)
    except (ValueError, OSError, ImportError) as e:
        sys.exit(str(e))

