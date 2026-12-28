"""Independently compare generated C statements with the declared CL graph."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

from pycparser import c_ast as c, c_parser

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from audit_native import (BUILTINS, SIGNED_PAIRS, check_argument_layout, check_choice_rules, check_coefficient, check_contract_import,
                          check_copy_sources,
                          check_cursor_contracts, check_declarations, check_registration, check_definition_storage, check_dispatch_tables, check_exclusion_contracts,
                          check_edge_index, check_entry_contracts, check_entry_witness, check_exemptions, compare_exemptions,
                          exemption_size, read_limits,
                          check_expression_storage, check_literal_layout,
                          check_equation_projection, check_frame_access, check_order_search, check_product_evidence,
                          check_interval_calls, check_interval_rules, check_partition_rules, check_propagation,
                          check_reconstruction_rules,
                          check_range_flow, check_range_rules, check_shift_contract, check_format_contracts, check_format_output,
                          check_lookup_rules, check_peak_rules, check_integer_rules, check_definition_rules, check_snapshot_lookup, check_step_meter, check_term_evidence,
                          check_token_storage, check_trace_storage, check_unit_contracts, check_unit_storage,
                          check_value_arguments, check_write_history, check_write_rules, check_windows, check_window_rules, graph_statements,
                          choice_record, refs, value_comparison, operations, lex_exclusion, join_source, span_source, TEXT_HEADER, TEXT_HELPERS)
import translation

INTERNAL = {"AT", "CL_INDEX", "cl_index", "cl_stop", "t", "cl_sub", "cl_add", "cl_mul", "cl_div", "cl_mod",
            "cl_enter", "cl_leave", "cl_literal", "l"}


def structure(node):
    """Compare a fixed C ABI template without comparing source locations."""
    return (type(node), tuple(getattr(node, key) for key in node.attr_names),
            tuple((key, structure(child)) for key, child in node.children()))


MAIN = structure(c_parser.CParser().parse("""
typedef long long V;
int main(int n, char **a) {
    cl_ac = n;
    cl_av = a;
    V r = z_main();
    return fflush(stdout) || ferror(stdout) ? 2 : (int)r;
}
""").ext[-1])

# emit-c includes the whole strict core. Use an entry with two unrestricted
# signed inputs to audit both 64-bit argument conversions as well.
CORE_MAIN = structure(c_parser.CParser().parse(r"""
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    char *end;
    (void)argv;
    (void)sizeof end;
    long long v0;
    errno = 0;
    v0 = strtoll(argv[1], &end, 10);
    if (errno || end == argv[1] || *end || v0 < (-9223372036854775807LL - 1LL)
            || v0 > 9223372036854775807LL) return 2;
    long long v1;
    errno = 0;
    v1 = strtoll(argv[2], &end, 10);
    if (errno || end == argv[2] || *end || v1 < (-9223372036854775807LL - 1LL)
            || v1 > 9223372036854775807LL) return 2;
    return printf("%lld\n", f_productFits(v0, v1)) < 0 || fflush(stdout) ? 2 : 0;
}
""").ext[0])


def require(condition, message):
    if not condition:
        raise ValueError(message)


def entry(function):
    require(structure(function) == MAIN, "wrong main signature, argument forwarding or exit status")


def declarations(nodes, procedures):
    """Only the runtime buffers and forward procedure declarations may occur."""
    buffers = {}
    prototypes = {"z_" + p["proc"]: ["v_" + a for a in p["args"]] for p in procedures}
    for node in nodes:
        if isinstance(node, c.FuncDef):
            continue
        require(isinstance(node, c.Decl) and node.name, f"{node.coord}: unexpected global declaration")
        if node.name.startswith("b_"):
            name = node.name[2:]
            require(name not in buffers, f"{node.coord}: duplicate buffer")
            buffers[name] = translation.runtime_array(node, static=True)
        else:
            require(node.name in prototypes, f"{node.coord}: unexpected global {node.name}")
            translation.signature(node, prototypes.pop(node.name), "V")
    require(not prototypes, f"missing prototypes {list(prototypes)}")
    return buffers


def raw_symbols(names, prefixes):
    # A direct writer implements one call to its producer and one to put.
    found = {n[2:] for n in names if n.startswith(prefixes)}
    writers = {n[2:] for n in names if n.startswith("w_")}
    return found | writers | ({"put"} if writers else set())


def direct(node, visible):
    names = refs(node)
    extra = {n for n in names - INTERNAL if not n.startswith(("v_", "z_", "w_", "b_"))}
    extra.update(n for n in names if n.startswith("v_") and n[2:] not in visible)
    require(not extra, f"{node.coord}: undeclared C access {extra}")
    return raw_symbols(names, ("v_", "z_", "b_"))


def compare_block(body, statements, contracts, buffers, visible=(), reserved=(), literals=None):
    visible = set(visible)
    emitted = iter((body.block_items or ()) if body else ())
    total = 0
    for expected, action, *operands in statements:
        total += 1
        store = None
        item = next(emitted, None)
        require(item is not None, "missing statement")
        if action == "var":
            name = operands[0]
            require(isinstance(item, c.Decl) and item.name == "v_" + name, str(item.coord))
            require(name not in visible and name not in reserved and name not in contracts
                    and name not in buffers and name not in BUILTINS, f"{item.coord}: shadowed {name}")
            actual = direct(item.init, visible)
            visible.add(name)
        elif action == "set":
            require(isinstance(item, c.Assignment), str(item.coord))
            actual = direct(item.rvalue, visible)
            target = operands[0]
            if isinstance(target, list):
                require(target[0] == "at" and isinstance(item.rvalue, c.FuncCall)
                        and item.rvalue.name.name == "CL_INDEX", f"{item.coord}: unchecked store")
                store = next(emitted, None)
                require(isinstance(store, c.Assignment) and isinstance(store.lvalue, c.ArrayRef)
                        and store.lvalue.name.name == "b_" + target[1]
                        and item.rvalue.args.exprs[0].name == store.lvalue.name.name
                        and isinstance(item.lvalue, c.ArrayRef)
                        and item.lvalue.name.name == store.lvalue.subscript.name.name == "t"
                        and item.lvalue.subscript.value == store.lvalue.subscript.subscript.value,
                        f"{item.coord}: mismatched address")
                actual |= direct(store.rvalue, visible)
            else:
                require(target in visible and isinstance(item.lvalue, c.ID)
                        and item.lvalue.name == "v_" + target, f"{item.coord}: invalid scalar target")
        elif action in ("if", "while"):
            require(isinstance(item, c.If if action == "if" else c.While), str(item.coord))
            actual = direct(item.cond, visible)
        else:
            require(action in ("return", "do", "stream") and isinstance(item, c.Return) == (action == "return"),
                    str(item.coord))
            actual = direct(item, visible)
        translation.runtime_statement(item, action, operands, store, contracts, buffers, literals)
        require(len(actual) == len(expected) and actual == set(expected),
                f"{item.coord}: expected {expected}, got {actual}")
        # Static literal numbering follows source order, including both arms.
        if action == "if":
            total += compare_block(item.iftrue, operands[1], contracts, buffers, visible, reserved, literals)
            total += compare_block(item.iffalse, operands[2], contracts, buffers, visible, reserved, literals)
        elif action == "while":
            total += compare_block(item.stmt, operands[1], contracts, buffers, visible, reserved, literals)
    require(next(emitted, None) is None, "undeclared statement")
    return total


class Temporaries(c.NodeVisitor):
    def __init__(self, n, cells=0):
        self.n = n
        self.cells = cells
        self.peak = 0

    def visit_Assignment(self, node):
        if isinstance(node.lvalue, c.ArrayRef) and node.lvalue.name.name.startswith("b_"):
            # A store has its CL_INDEX checked in compare_block. Loads must
            # always go through AT, never through a bare C subscript.
            self.visit(node.lvalue.subscript)
            self.visit(node.rvalue)
        else:
            self.generic_visit(node)

    def visit_UnaryOp(self, node):
        if node.op == "&" and isinstance(node.expr, c.ArrayRef):
            ref = node.expr
            require(isinstance(ref.name, c.ID) and ref.name.name == "l"
                    and isinstance(ref.subscript, c.Constant) and 0 <= int(ref.subscript.value) < self.cells,
                    f"{node.coord}: invalid literal address")
            return
        # sizeof(b_name[0]) in a slice guard is unevaluated. BufferAccess
        # verifies the exact guard and its connection to the saved offset.
        if node.op == "sizeof" and isinstance(node.expr, c.ArrayRef):
            ref = node.expr
            require(isinstance(ref.name, c.ID) and ref.name.name.startswith("b_")
                    and isinstance(ref.subscript, c.Constant) and ref.subscript.value == "0",
                    f"{node.coord}: invalid element size")
            return
        self.generic_visit(node)

    def visit_ArrayRef(self, node):
        require(node.name.name == "t", f"{node.coord}: unchecked array read")
        require(isinstance(node.subscript, c.Constant) and 0 <= int(node.subscript.value) < self.n,
                f"{node.coord}: temporary out of bounds")
        self.peak = max(self.peak, int(node.subscript.value) + 1)
        self.generic_visit(node)


def compare_raw(body, statements, contracts, buffers, visible=(), reserved=()):
    count, cells = translation.runtime_prefix(body)
    slots = Temporaries(count, cells)
    slots.visit(body)
    require(slots.peak == count, f"{body.coord}: temporary count")
    literals = iter(range(cells))
    total = compare_block(body.block_items[-1], statements, contracts, buffers, visible, reserved, literals)
    require(next(literals, None) is None, f"{body.coord}: unused literal cell")
    return total


def compare_flow(items, statements, slots, calls, limits):
    """Reconstruct lexical slots independently from the emitted C tree."""
    statements = [s for s in statements if s[1] not in ("seal", "release", "assert")]
    emitted = iter(items)
    total = len(statements)
    for expected, action, *args in statements:
        item = next(emitted, None)
        require(item is not None, "missing contracted statement")
        if action == "var" and args[1] == [0, "string"]:
            view = next(emitted, None)
            require(isinstance(item, c.Decl) and item.name == f"s{len(slots)}"
                    and isinstance(view, c.Decl) and view.name == f"v{len(slots)}"
                    and refs(view.init) == {item.name}, "wrong string storage or view")
            read = refs(item.init)
            slots[view.name] = args[0]
        elif action == "var":
            require(isinstance(item, c.Decl) and item.name == f"v{len(slots)}", str(item.coord))
            extent = args[1][0]
            if isinstance(extent, str):
                require(extent in expected, str(item.coord))
                expected = set(expected) - {extent}
                extent = limits[extent]
            require(isinstance(item.type, c.ArrayDecl) == bool(extent), str(item.coord))
            if extent:
                require(int(item.type.dim.value) == extent, str(item.coord))
            read = refs(item.init)
            slots[item.name] = args[0]
        elif action == "set":
            require(isinstance(item, c.Assignment), str(item.coord))
            read = refs(item.rvalue)
            if isinstance(args[0], list):
                require(isinstance(item.lvalue, c.ArrayRef) and slots[item.lvalue.name.name] == args[0][1],
                        str(item.coord))
                read |= refs(item.lvalue)
            else:
                target = item.lvalue.name
                require(slots["v" + target[1:] if target.startswith("s") else target] == args[0], str(item.coord))
        elif action == "return":
            require(isinstance(item, c.Return), str(item.coord))
            read = refs(item.expr)
        else:
            require(isinstance(item, c.If if action == "if" else c.While), str(item.coord))
            read = refs(item.cond)
            branches = [(item.iftrue, args[1]), (item.iffalse, args[2])] if action == "if" else [(item.stmt, args[2])]
            for branch, body in branches:
                total += compare_flow((branch.block_items or []) if branch else [], body, slots.copy(), calls, limits)
        actual = set()
        for symbol in read:
            if symbol.startswith("f_"):
                calls.add(symbol[2:])
                actual.add(symbol[2:])
            elif symbol not in ("cl_text_different", "cl_text_join", "cl_text_length", "cl_text_span"):
                # The exact C helper and all operands are checked by translation.contracted.
                actual.add(slots[symbol])
        require(actual == set(expected), f"{item.coord}: expected {expected}, got {actual}")
    require(next(emitted, None) is None, "extra contracted statement")
    return total


def check_vector_loop(spec):
    """Independently enumerate the signed row kernels used in the compiler."""
    name = spec["fn"]
    if name not in {"clearTerms", "copyTerms", "residualTerms"}:
        return
    init, loop, result = spec["body"]
    require(init[1:] == ["var", "axis", [0, 0, 16], 0] and result[1] == "return" and
            loop[1:4] == ["while", ["<", "axis", 16],
                          [["axis"], ["<=", "axis", 16], ["axis"], ["-", 16, "axis"]]],
            f"{name}: invalid vector iteration range")
    store, advance = loop[4]
    require(advance[1:] == ["set", "axis", ["+", "axis", 1]] and
            store[1] == "set" and store[2][0] == "at", f"{name}: invalid vector step")

    def substitute(expr, index):
        if not isinstance(expr, list):
            return index if expr == "axis" else expr
        if expr[:2] == ["call", "residualTerm"]:
            v, a, b, ka, kb = [substitute(x, index) for x in expr[2:]]
            first = ["-", v, ["*", ka, a]]
            return first if kb == 0 else ["-", first, ["*", kb, b]]
        return [substitute(x, index) for x in expr]

    dest, value = store[2:]
    require([[dest[1], substitute(dest[2], j), substitute(value, j)] for j in range(16)] == spec["updates"],
            f"{name}: loop disagrees with an entry-state update")


def compare_checked(function, spec, specs, effect, peaks, reserved=()):
    """Check the same source, effects and emitted C relationships in both backends."""
    name = spec["fn"]
    check_vector_loop(spec)
    audit = translation.contracted(function, spec, specs, reserved)
    children = audit.executable | audit.proofs
    require(not spec["unverified"] and not effect["unverified"]
            and len(effect["calls"]) == len(children) and set(effect["calls"]) == children,
            f"{name}: invalid contract effects")
    require(translation.update_effect(spec) == effect.get("updates"), f"{name}: update effect")
    require(sum(v[2][0] for v in spec["inputs"] if len(v) == 3) == effect.get("inputCells", 0),
            f"{name}: input array size")
    require(children <= peaks.keys(), f"{name}: missing or unordered callees")
    peak = audit.cells + max((peaks[k] for k in children), default=0)
    require(effect["localCells"] == audit.cells and effect["peakCells"] == peak,
            f"{name}: wrong array storage")
    peaks[name] = peak

    block = function.body.block_items
    slots = {f"v{i}": v[0] for i, v in enumerate(spec["inputs"])}
    emitted = set()
    if "body" in spec:
        limits = {p[0]: p[1][1] for p in spec["inputs"] if p[1] != ["string"]}
        total = compare_flow(block, spec["body"], slots, emitted, limits)
    else:
        total = len(spec["nodes"])
        declarations = iter(block)
        for node in spec["nodes"]:
            decl = next(declarations)
            read = set()
            for symbol in refs(decl.init):
                if symbol.startswith("f_"):
                    read.add(symbol[2:])
                    emitted.add(symbol[2:])
                elif symbol not in ("cl_text_different", "cl_text_join", "cl_text_length", "cl_text_span"):
                    read.add(slots[symbol])
            require(read == set(node["depends"]), f"{name}: wrong node dependencies")
            if node["id"] in audit.text_nodes and node["id"] != "result":
                decl = next(declarations)
            slots[decl.name] = node["id"]
        require(slots[block[-1].expr.name] == "result", f"{name}: wrong result")
    require(audit.executable == emitted, f"{name}: invalid executable calls")
    return total


def tables(graph, effects):
    specs = {f["fn"]: f for f in graph["functions"]}
    access = {f["name"]: f for f in effects["functions"]}
    require(len(specs) == len(graph["functions"]) == len({f["intent"] for f in specs.values()}),
            "duplicate contract or function")
    require(len(access) == len(effects["functions"]), "duplicate effect")
    return specs, access


def compare_core(graph, effects, unit, specs, access, definitions):
    """Match by name, including bodies. Independent declarations may be reordered."""
    require(graph["version"] == 1 and not graph.get("procedures") and not graph.get("buffers")
            and not effects["buffers"], "unexpected unverified state in the strict core")
    core, core_access = tables(graph, effects)
    require(core.keys() == specs.keys() == core_access.keys(), "strict core function set differs")
    require(all(isinstance(node, c.FuncDef) for node in unit.ext), "extra strict C declaration")
    emitted = {node.decl.name: node for node in unit.ext}
    require(len(emitted) == len(unit.ext) and set(emitted) == {"main"} | {"f_" + k for k in core},
            "duplicate, missing or extra strict C function")
    require(structure(emitted.pop("main")) == CORE_MAIN, "wrong strict core entry")
    peaks = {}
    for symbol, fn in emitted.items():
        name = symbol[2:]
        spec = core[name]
        require(spec == specs[name] and "ensures" in spec and "allows" not in spec,
                f"{name}: strict core graph differs from compiler")
        require(core_access[name] == access[name], f"{name}: strict core effects differ from compiler")
        compare_checked(fn, spec, core, core_access[name], peaks)
        require(structure(fn) == structure(definitions[symbol]), f"{name}: strict and embedded C differ")


def check_core(specs, access, definitions):
    path = ROOT / "compiler/core.cl"
    flags = ["--strict", "--require-contracts", ROOT / "compiler/contracts.json"]
    graph = json.loads(subprocess.check_output([sys.argv[1], "graph", path, *flags]))
    effects = json.loads(subprocess.check_output([sys.argv[1], "effects", path, *flags]))
    source = subprocess.check_output([sys.argv[1], "emit-c", path, "productFits", *flags], text=True)
    header = "#include <stdio.h>\n#include <stdlib.h>\n#include <errno.h>\n"
    header += """#include <string.h>
#define cl_text_different strcmp
#define cl_text_length strlen
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <shellapi.h>
#ifdef _MSC_VER
#pragma comment(lib,"shell32.lib")
#endif
static inline const char *cl_text_arg(int n, int i, char *out) {
    int count = 0;
    LPWSTR *args = CommandLineToArgvW(GetCommandLineW(), &count);
    if (!args) return NULL;
    int ok = count == n && i > 0 && i < count && WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, args[i], -1, out, 4097, NULL, NULL);
    LocalFree(args);
    return ok ? out : NULL;
}
#endif
"""
    header += join_source(specs["emitJoin"], False) + span_source(specs["emitSpan"])
    require(source.startswith(header), "unexpected strict C preamble")
    unit = c_parser.CParser().parse(source[len(header):], filename="core.c")
    compare_core(graph, effects, unit, specs, access, definitions)
    if len(sys.argv) == 2:
        # Enumeration order is independent of the order of C declarations.
        graph["functions"].reverse()
        effects["functions"].reverse()
        compare_core(graph, effects, unit, specs, access, definitions)
        funcs = graph["functions"]
        funcs.append(funcs[0])
        rejects(lambda: compare_core(graph, effects, unit, specs, access, definitions),
                "duplicate strict function with identical graph")
        funcs.pop()
        unit.ext.append(unit.ext[0])
        rejects(lambda: compare_core(graph, effects, unit, specs, access, definitions),
                "duplicate strict C definition")


def statement_call(item):
    """Find the final call in an allowed scalar statement, after saving arguments."""
    if isinstance(item, c.Decl) and isinstance(item.type, c.TypeDecl) and item.name.startswith("v_"):
        expr = item.init
    elif (isinstance(item, c.Assignment) and item.op == "=" and isinstance(item.lvalue, c.ID)
          and item.lvalue.name.startswith("v_")):
        expr = item.rvalue
    elif isinstance(item, c.Return):
        leave = item.expr
        if not (isinstance(leave, c.FuncCall) and isinstance(leave.name, c.ID)
                and leave.name.name == "cl_leave" and len(translation.args(leave)) == 1):
            return None
        expr = translation.args(leave)[0]
    else:
        expr = item
    if isinstance(expr, c.ExprList):
        expr = expr.exprs[-1]
    return expr if isinstance(expr, c.FuncCall) else None


class BufferAccess(c.NodeVisitor):
    """Recover actual reads and writes from C, independently of call expressions in CL."""
    def __init__(self, contracts, buffers, arities=BUILTINS):
        self.contracts = contracts
        self.buffers = buffers
        self.arities = arities
        self.reads, self.writes = set(), set()
        self.allowed_update = None
        self.slices = {}
        self.guards = set()
        self.stops = set()

    def visit_Compound(self, node):
        saved = self.allowed_update
        for item in node.block_items or []:
            self.allowed_update = statement_call(item)
            self.visit(item)
        self.allowed_update = saved

    def buffer_name(self, arg):
        require(isinstance(arg, c.ID) and arg.name.startswith("b_")
                and arg.name[2:] in self.buffers, f"{arg.coord}: expected a declared global buffer")
        return arg.name[2:]

    @staticmethod
    def saved_origin(node, index, limit):
        """Recognize the saved C offset independently from the graph-based analysis."""
        def constant(expr):
            if isinstance(expr, tuple) and expr[0] == "number" and expr[1].endswith("LL"):
                return int(expr[1][:-2])
            return None

        def local(expr):
            return isinstance(expr, str) and expr.startswith("v_")

        expr = translation.tree(node)
        value = constant(expr)
        if value is not None and 0 <= value <= limit:
            return 0, value
        if local(expr):
            return expr, 0
        if isinstance(expr, tuple) and len(expr) == 4 and expr[0] == "sequence":
            _, first, second, calc = expr
            a, b = translation.temp(index), translation.temp(index + 1)
            if (isinstance(first, tuple) and len(first) == 3 and first[:2] == ("=", a)
                    and isinstance(second, tuple) and len(second) == 3 and second[:2] == ("=", b)):
                x, y = first[2], second[2]
                if calc == ("call", "cl_add", a, b) and local(y):
                    x, y = y, x
                value = constant(y)
                if local(x) and value is not None and 0 <= value < 1048576:
                    if calc == ("call", "cl_add", a, b):
                        return x, value
                    if calc == ("call", "cl_sub", a, b):
                        return x, -value
        return None, 0

    def check_alias_guards(self, call, slices, checks):
        # Recover the expected pairs from C pointers and saved offsets,
        # independently of the source graph's borrow list.
        pairs = []
        for j, (name, right, width, start, writer) in enumerate(slices):
            for other, left, length, first, writes in slices[:j]:
                if name != other or not (writer or writes):
                    continue
                if first[0] is not None and first[0] == start[0]:
                    if first[1] + length <= start[1] or start[1] + width <= first[1]:
                        continue
                    require(first[0] != 0, f"{call.coord}: overlapping writable slices")
                pairs.append(translation.alias_guard(left, length, right, width))
        require(len(checks) == len(pairs), f"{call.coord}: wrong number of alias guards")
        for check, expected in zip(checks, pairs):
            translation.match(check, expected)
            self.stops.add(check.iffalse)

    def visit_ExprList(self, node):
        # A sliced pointer is valid only as the final argument use of an
        # offset saved in this call's own left-to-right comma expression.
        *saved, call = node.exprs
        if isinstance(call, c.FuncCall) and isinstance(call.name, c.ID) and call.name.name.startswith(("z_", "w_")):
            spec = self.contracts.get(call.name.name[2:])
            args = translation.args(call)
            if spec and any(isinstance(arg, c.BinaryOp) for arg in args):
                values = [(p, a) for p, a in zip(spec["inputs"], args)
                          if len(p) == 2 or not isinstance(a, c.ID)]
                require(len(saved) >= len(values), f"{call.coord}: missing slice temporaries")
                updates = translation.update_parameters(spec)
                slices = []
                previous = None
                for assignment, (param, arg) in zip(saved, values):
                    slot = arg.right if isinstance(arg, c.BinaryOp) else arg
                    require(isinstance(assignment, c.Assignment) and assignment.op == "="
                            and isinstance(slot, c.ArrayRef) and isinstance(slot.name, c.ID)
                            and slot.name.name == "t" and isinstance(slot.subscript, c.Constant)
                            and structure(assignment.lvalue) == structure(slot),
                            f"{arg.coord}: mismatched slice or scalar temporary")
                    index = int(slot.subscript.value)
                    require(previous is None or index == previous + 1, f"{arg.coord}: overwritten temporary")
                    previous = index
                    if len(param) == 2:
                        continue
                    require(isinstance(arg, c.BinaryOp) and arg.op == "+", f"{arg.coord}: slice pointer")
                    name = self.buffer_name(arg.left)
                    width = translation.view_extent(param)
                    require(width <= self.buffers[name], f"{arg.coord}: short slice backing array")
                    guard = assignment.rvalue
                    require(isinstance(guard, c.FuncCall) and isinstance(guard.name, c.ID)
                            and guard.name.name == "cl_index" and len(translation.args(guard)) == 2,
                            f"{assignment.coord}: missing slice range check")
                    translation.match(translation.args(guard)[1], translation.slice_limit("b_" + name, width))
                    offset = translation.args(guard)[0]
                    start = self.saved_origin(offset, index, self.buffers[name] - width)
                    slices.append((name, translation.temp(index), width, start, param[0] in updates))
                    self.slices[arg] = name
                    self.guards.add(guard)
                self.check_alias_guards(call, slices, saved[len(values):])
        self.generic_visit(node)

    def visit_FuncCall(self, node):
        require(isinstance(node.name, c.ID), f"{node.coord}: indirect call")
        name = node.name.name
        args = translation.args(node)
        if name == "cl_index":
            require(node in self.guards, f"{node.coord}: unpaired slice guard")
        elif name == "cl_stop":
            require(node in self.stops, f"{node.coord}: unpaired alias guard")
        elif name in {"AT", "CL_INDEX"}:
            require(len(args) == 2, f"{node.coord}: buffer access arity")
            (self.reads if name == "AT" else self.writes).add(self.buffer_name(args[0]))
        elif name.startswith(("z_", "w_")) and name[2:] in self.contracts:
            contract = self.contracts[name[2:]]
            require(len(args) == len(contract["inputs"]), f"{node.coord}: boundary arity")
            updates = translation.update_parameters(contract)
            views, writers, whole = [], [], set()
            for param, arg in zip(contract["inputs"], args):
                if len(param) == 3:
                    if isinstance(arg, c.BinaryOp):
                        require(arg in self.slices, f"{arg.coord}: unchecked slice")
                        symbol = self.slices[arg]
                    else:
                        symbol = self.buffer_name(arg)
                        require(self.buffers[symbol] == param[2][0], f"{arg.coord}: buffer extent")
                        whole.add(symbol)
                    views.append(symbol)
                    if param[0] in updates:
                        writers.append(symbol)
                else:
                    require(isinstance(arg, c.ArrayRef) and isinstance(arg.name, c.ID)
                            and arg.name.name == "t", f"{arg.coord}: scalar temporary")
            self.reads.update(views)
            if writers:
                require(node is self.allowed_update, f"{node.coord}: hidden update call")
                require(all(symbol not in whole or views.count(symbol) == 1 for symbol in writers),
                        f"{node.coord}: alias of writable whole array")
                self.writes.update(writers)
        elif name.startswith("z_"):
            require(self.arities.get(name[2:]) == len(args), f"{node.coord}: invalid call to {name}")
        elif name in ("cl_add", "cl_sub", "cl_mul", "cl_div", "cl_mod"):
            require(len(args) == 2, f"{node.coord}: invalid arithmetic call to {name}")
        else:
            require({"cl_enter": 0, "cl_leave": 1, "cl_literal": 2}.get(name) == len(args),
                    f"{node.coord}: unexpected runtime call to {name}")
        self.generic_visit(node)


def rejects(test, label):
    try:
        test()
    except ValueError:
        return
    raise ValueError(f"translation validator accepted {label}")


def check_exemption_changes():
    # Both the graph and its limits could be edited together. Compare each
    # name with its previous limit, including the file for C declarations.
    def record(procedures):
        return read_limits(json.dumps({"procedures": procedures}))

    names = {"first": 3, "second": 2}
    rows = {"first": {"statements": 3, "expressions": 5, "dependencySlots": 7},
            "second": {"statements": 2, "expressions": 4, "dependencySlots": 6}}
    previous = record(rows)
    old_c = {("one.c", "read")}
    legacy = read_limits(json.dumps(names), historical=True)
    aggregate = json.dumps({"procedures": names, "expressions": 9, "dependencySlots": 13})
    old = read_limits(aggregate, historical=True)
    require(previous[1] == old[1], "per-procedure counts disagree with totals")
    for prior in (legacy, old, previous):
        compare_exemptions(prior, previous, old_c, old_c)
        compare_exemptions(prior, record({"second": rows["second"]}), old_c, set())
        compare_exemptions(prior, record({"first": rows["second"]}), old_c, old_c)
        rejects(lambda: compare_exemptions(prior, record({"third": rows["first"]}), old_c, old_c),
                "transferred compiler exemption")
    for data in (json.dumps(names), aggregate, json.dumps({"procedures": names})):
        rejects(lambda: read_limits(data), "old waiver format for current checkout")
    for invalid in (dict(json.loads(aggregate), expressions=True),
                    dict(json.loads(aggregate), dependencySlots=-1), {"first": 0}):
        rejects(lambda: read_limits(json.dumps(invalid), historical=True), "bad historical counts")
    for field in rows["first"]:
        for invalid in (True, 0, -1, 1.5):
            rejects(lambda: record({"first": {**rows["first"], field: invalid}}), "invalid " + field)
        rejects(lambda: record({"first": {k: v for k, v in rows["first"].items() if k != field}}),
                "missing " + field)
        # Move counts while keeping totals fixed, or remove the donor altogether.
        pooled = {k: rows["first"][k] + rows["second"][k] if k == field else rows["first"][k]
                  for k in rows["first"]}
        moved = json.loads(json.dumps(rows))
        moved["first"][field] += 1
        moved["second"][field] -= 1
        for current in (record(moved), record({"first": pooled})):
            rejects(lambda: compare_exemptions(previous, current, old_c, old_c), "transferred " + field)
        increased = record({"first": {**pooled, field: pooled[field] + 1}})
        rejects(lambda: compare_exemptions(old, increased, old_c, old_c), "relaxed historical " + field)
    for current in (legacy, old):
        rejects(lambda: compare_exemptions(previous, current, old_c, old_c), "missing procedure counts")
    for current in ({("one.c", "write")}, {("two.c", "read")}):
        rejects(lambda: compare_exemptions(previous, record({}), old_c, current), "transferred C exemption")

    sample = {"uses": ["write", "cells"], "body": [
        [[], "var", "i", 0],
        [["i"], "if", ["<", "i", 8], [
            [["write", "cells", "i"], "do", ["call", "write", ["slice", "cells", "i", 1], ["text", "v"]]]],
            [[["cells"], "set", ["at", "cells", 0], 1]]]]}
    # Nodes: 1 initializer, 3 predicate, 5 call, 3 assignment.
    # Slots: every list has one terminator, including the empty list.
    require(exemption_size(sample) == (4, 12, 12), "wrong exemption totals for nested bodies")


def check_storage():
    nodes = c_parser.CParser().parse("""
        typedef long long V;
        static V b_cells[16];
        static V z_work(void) { V t[2]; cl_enter(); { V v_i = 0LL; } }
    """).ext
    _, buffer, work = nodes
    require(declarations([buffer], []) == {"cells": 16}, "buffer fixture")
    require(translation.runtime_prefix(work.body) == (2, 0), "temporary fixture")
    temp, enter, body = work.body.block_items
    local = body.block_items[0]
    translation.runtime_statement(local, "var", ["i", 0])
    local.storage = ["static"]
    rejects(lambda: translation.runtime_statement(local, "var", ["i", 0]), "persistent local")
    buffer.init = local.init
    rejects(lambda: declarations([buffer], []), "buffer initializer")
    buffer.init = None
    buffer.type.dim.value = "016"
    rejects(lambda: declarations([buffer], []), "octal buffer size")
    buffer.type.dim.value = "16"
    buffer.storage = []
    rejects(lambda: declarations([buffer], []), "external buffer")
    temp.type.type.type.names = ["int"]
    rejects(lambda: translation.runtime_prefix(work.body), "narrow temporary")
    temp.type.type.type.names = ["V"]
    temp.storage = ["static"]
    rejects(lambda: translation.runtime_prefix(work.body), "shared temporary")
    temp.storage = []
    enter.name.name = "cl_leave"
    rejects(lambda: translation.runtime_prefix(work.body), "wrong procedure entry")

    raw = """typedef long long V;
        static V z_word(void) { static V l[2]; cl_enter(); {
            if (cl_literal(&l[0],"a")) { return cl_leave(cl_literal(&l[1],"b")); }
            return cl_leave(0LL);
        } }"""
    statements = [[[], "if", ["text", "a"], [[[], "return", ["text", "b"]]], []],
                  [[], "return", ["text", ""]]]

    def check_cells(source):
        body = c_parser.CParser().parse(source).ext[1].body
        compare_raw(body, statements, {}, {})

    check_cells(raw)
    for token, change in [("static V l", "V l"), ("static V l", "static int l"),
                          ("l[2];", "l[2] = {1,0};"),
                          ("l[2]", "l[1]"), ("l[2]", "l[3]"), ("l[1]", "l[0]"),
                          ('"b"', '"a"'), ('cl_literal(&l[0],"a")', 'cl_s("a")'),
                          ("0LL", 'cl_literal(&l[0],"")')]:
        rejects(lambda: check_cells(raw.replace(token, change)), f"literal storage {change}")
    rejects(lambda: translation.runtime(["text", "a\0b"], literals=iter([0])), "truncated literal")


def check_erasure():
    # The else only proves an assertion. Its call still belongs to the source
    # graph, but neither the call nor the else needs a C instruction.
    spec = {"fn": "choose", "inputs": [["x", [0, 10]]], "unverified": False, "uses": ["Identity", "Lemma"],
            "body": [[["x"], "if", ["==", "x", 0],
                      [[["x", "identity"], "return", ["call", "identity", "x"]]],
                      [[["x", "lemma"], "assert", ["==", ["call", "lemma", "x"], "x"]]]],
                     [["x"], "return", "x"]]}
    fn = c_parser.CParser().parse("""
        static long long f_choose(long long v0) {
            if (v0 == 0LL) { return f_identity(v0); }
            return v0;
        }
    """).ext[0]
    specs = {name: {"inputs": spec["inputs"], "intent": name.title()} for name in ("identity", "lemma")}
    effect = {"calls": ["identity", "lemma"], "unverified": False, "localCells": 0, "peakCells": 0}
    peaks = {"identity": 0, "lemma": 0}
    compare_checked(fn, spec, specs, effect, peaks)
    rejects(lambda: compare_checked(fn, spec, specs, dict(effect, calls=["identity"]), peaks),
            "missing assertion dependency")
    rejects(lambda: compare_checked(fn, dict(spec, uses=["Identity"]), specs, effect, peaks),
            "assertion missing from intent uses")
    fn.body.block_items[0].iftrue.block_items[0].expr.name.name = "f_lemma"
    rejects(lambda: compare_checked(fn, spec, specs, effect, peaks),
            "executable proof call")


def check_dataflow_strings():
    spec = {"fn": "label", "inputs": [["name", ["string"]]], "output": ["string"],
            "uses": [], "requires": None, "unverified": False, "nodes": [
                {"id": "wrapped", "depends": ["name"], "expr": ["+", ["text", "["], "name"]},
                {"id": "result", "depends": ["wrapped"], "expr": ["+", "wrapped", ["text", "]"]]}]}
    fn = c_parser.CParser().parse("""
        static struct cl_string f_label(const char *v0) {
            struct cl_string s1 = cl_text_join("[", v0);
            const char *v1 = s1.data;
            struct cl_string s2 = cl_text_join(v1, "]");
            return s2;
        }
    """).ext[0]
    effect = {"calls": [], "unverified": False, "localCells": 0, "peakCells": 0}
    compare_checked(fn, spec, {}, effect, {})
    _, view, result, ret = fn.body.block_items
    for node, wrong in ((view.init.name, "s0"), (result.init.args.exprs[0], "v0"), (ret.expr, "s1")):
        saved = node.name
        node.name = wrong
        rejects(lambda: translation.contracted(fn, spec), "wrong string dataflow slot")
        node.name = saved


def check_i64():
    low, high = "-9223372036854775808", "9223372036854775807"
    spec = {"fn": "floor", "arithmetic": "i64", "inputs": [["x", [low, high]]], "uses": [],
            "requires": None, "body": [[["x"], "assert", [">=", "x", low]], [[], "return", low]]}
    _, fn, wrapper, sample = c_parser.CParser().parse("""
        typedef long long V;
        static long long f_floor(long long v0) { return (-9223372036854775807LL - 1LL); }
        static V z_floor(V v0) {
            if (v0 < (-9223372036854775807LL - 1LL) || v0 > 9223372036854775807LL)
                cl_stop("argument-range");
            return f_floor(v0);
        }
        void sample(void) {
            -9223372036854775808LL;
            9007199254740991LL;
            9007199254740992LL;
            cl_literal(&l[0],"9223372036854775807");
        }
    """).ext
    translation.contracted(fn, spec, {})
    invalid, last, first, text = sample.body.block_items
    translation.match(fn.body.block_items[0].expr, translation.runtime(low))
    translation.match(last, translation.runtime(9007199254740991))
    translation.match(first, translation.runtime("9007199254740992"))
    translation.match(text, translation.runtime(["text", high], literals=iter([0])))
    rejects(lambda: translation.tree(invalid), "unrepresentable positive C token")
    for value in (int(low), 9007199254740992, "9007199254740991", "09223372036854775807",
                  "-9223372036854775809", "9223372036854775808"):
        rejects(lambda: translation.runtime(value), f"noncanonical graph number {value!r}")
    # Only an exact, full V interval has no argument check. A single
    # excluded endpoint needs a guard, even when the other one is MIN/MAX.
    unnecessary = wrapper.body.block_items.pop(0)
    translation.boundary(wrapper, spec)
    for limits in ([str(int(low) + 1), high], [low, str(int(high) - 1)], [-(1 << 31), (1 << 31) - 1]):
        restricted = dict(spec, inputs=[["x", limits]])
        rejects(lambda: translation.boundary(wrapper, restricted), "missing narrow range check")
    rejects(lambda: translation.boundary(wrapper, dict(spec, requires=["==", "x", low])),
            "omitted full-width precondition")
    wrapper.body.block_items.insert(0, unnecessary)
    rejects(lambda: translation.boundary(wrapper, spec), "redundant full-width check")
    restricted = dict(spec, inputs=[["x", [low, str(int(high) - 1)]]])
    unnecessary.cond.right.right.value = str(int(high) - 1) + "LL"
    translation.boundary(wrapper, restricted)
    unnecessary.cond.left.right.right.value = "0LL"
    rejects(lambda: translation.boundary(wrapper, restricted), "off-by-one i64 minimum")
    del spec["arithmetic"]
    rejects(lambda: translation.contracted(fn, spec), "i64 literal with default i32")


def check_operator_pairs():
    # Corrupt the graph and C in the same way. A structural comparison
    # alone would accept the unsupported operator or wrong helper arity.
    def raw(code):
        return c_parser.CParser().parse(
            f"typedef long long V; V sample(void) {{ return cl_leave({code}); }}").ext[-1].body

    for expr, code in (
        (["+", 1, 2, 3], "(t[0]=1LL,t[1]=2LL,t[2]=3LL,cl_add(t[0],t[1],t[2]))"),
        (["*", 1], "(t[0]=1LL,cl_mul(t[0]))"),
        (["<<", 1, 2], "(t[0]=1LL,t[1]=2LL,t[0]<<t[1])"),
    ):
        body = raw(code)
        rejects(lambda: compare_block(body, [[[], "return", expr]], {}, {}), f"raw operator {expr}")
        if expr[0] != "<<":
            rejects(lambda: BufferAccess({}, {}).visit(body), f"C arithmetic arity {expr}")

    fn = c_parser.CParser().parse(
        "static long long f_inc(long long v0) { long long v1 = v0 = 1LL; return v1; }").ext[0]
    spec = dict(fn="inc", inputs=[["x", [0, 1]]], uses=[],
                nodes=[dict(id="result", expr=["=", "x", 1], depends=["x"])])
    rejects(lambda: translation.contracted(fn, spec), "assignment in checked expression")
    for expr in (["!", 0, 1], ["?:", 0, 1], ["-", 1, 2, 3], ["call", "f", *range(9)]):
        rejects(lambda: translation.pure(expr, {}), f"checked operator {expr}")
        rejects(lambda: translation.runtime(expr), f"raw operator {expr}")


def check_mixed_inputs():
    # Two equal-sized arrays still have distinct permissions.
    dest, src = ["at", "dest", 0], ["at", "src", 0]
    spec = {"fn": "copy", "inputs": [["src", [0, 9], [2]], ["dest", [0, 9], [2]]],
            "updates": ["dest", 0, src], "unverified": False, "uses": [],
            "body": [[["dest", "src"], "set", dest, src], [["src"], "return", src]]}
    fn = c_parser.CParser().parse("""
        static long long f_copy(const long long v0[2], long long v1[2]) {
            v1[0LL] = v0[0LL];
            return v0[0LL];
        }
    """).ext[0]
    translation.contracted(fn, spec)
    rejects(lambda: translation.contracted(fn, dict(spec, updates=["src", 0, src])),
            "swapped update permission")
    readonly, writable = fn.decl.type.args.params
    writable.quals = writable.type.type.quals = ["const"]
    rejects(lambda: translation.contracted(fn, spec), "read-only update target")
    writable.quals = writable.type.type.quals = []
    readonly.quals = readonly.type.type.quals = []
    rejects(lambda: translation.contracted(fn, spec), "extra writable input")
    readonly.quals = readonly.type.type.quals = ["const"]
    # Even a matching graph and C statement cannot write another input.
    fn.body.block_items[0].lvalue.name.name = "v0"
    spec["body"][0][2] = src
    rejects(lambda: translation.contracted(fn, spec), "write to another input")


def check_projection():
    # Keep graph and C in agreement even for the rejected cases. A textual
    # translation can match while the projected child permissions are wrong.
    copy = {"intent": "Copy", "inputs": [["src", [0, 9], [3]], ["dst", [0, 9], [3]]],
            "body": [], "updates": ["dst", 0, ["at", "src", 0]]}

    def inspect(src=1, dst=0, length=3, upper=9, hidden=False):
        inputs = [["data", [0, upper], [3]], ["other", [0, 9], [length]]]
        call = ["call", "copy", inputs[src][0], inputs[dst][0]]
        expr = f"f_copy(v{src},v{dst})"
        edges = list(dict.fromkeys(call[1:]))
        if hidden:
            call, expr = ["+", call, 0], expr + "+0LL"
        spec = {"fn": "send", "inputs": inputs, "uses": ["Copy"],
                "body": [[edges, "return", call]], "updates": ["data", 0, ["at", "other", 0]]}
        fn = c_parser.CParser().parse(f"""
            static long long f_send(long long v0[3], const long long v1[{length}]) {{
                return {expr};
            }}
        """).ext[0]
        translation.contracted(fn, spec, {"copy": copy})

    inspect()
    rejects(lambda: inspect(src=0), "writable argument aliased by a read-only argument")
    rejects(lambda: inspect(src=0, dst=1), "projected write to a read-only input")
    rejects(lambda: inspect(length=2), "wrong array length at a checked call")
    rejects(lambda: inspect(upper=8), "narrow destination at a checked call")
    rejects(lambda: inspect(hidden=True), "nested checked update")


def check_multiple_updates():
    # Three clauses name two writers in reverse parameter order. Only
    # the read-only arguments may be aliases of one another.
    inputs = [[name, [0, 9], [3]] for name in ("left", "src", "right", "extra")]
    clauses = [["right", 0, 1], ["left", 0, 2], ["left", 1, 3]]
    change = {"fn": "change", "intent": "Change", "inputs": inputs, "body": [], "updates": clauses}
    contracts = {"change": change}
    require(translation.update_effect(change) == ["left", "right"], "update effect order")
    require(translation.update_effect(dict(change, updates=clauses[1:])) == "left",
            "multiple cells in a single output array")
    for bad in ([], [clauses[0]], clauses + [clauses[0]], clauses + [["other", 0, 4]],
                clauses + [["right", 1]]):
        rejects(lambda: translation.update_parameters(dict(change, updates=bad)), "malformed updates")
    limit = dict(change, inputs=[["cells", [0, 9], [17]]], updates=[["cells", i, 0] for i in range(16)])
    require(translation.update_effect(limit) == "cells", "sixteen cells in one array")
    limit["updates"].append(["cells", 16, 0])
    rejects(lambda: translation.update_parameters(limit), "seventeenth update")

    buffers = {"a": 3, "b": 3, "c": 3, "short": 2}

    def inspect(names, method):
        args = ",".join("b_" + name for name in names)
        sample = c_parser.CParser().parse("void example(void){z_change(" + args + ");}").ext[0]
        if method == "runtime":
            call = ["call", "change", *names]
            compare_block(sample.body, [[list(dict.fromkeys(call[1:])), "do", call]], contracts, buffers)
        else:
            effects = BufferAccess(contracts, buffers)
            effects.visit(sample.body)
            return effects

    for method in ("runtime", "access"):
        result = inspect(("a", "b", "c", "b"), method)
        if method == "access":
            require(result.reads == {"a", "b", "c"} and result.writes == {"a", "c"},
                    "wrong raw buffer effects for multiple writers")
        for bad in (("a", "b", "a", "b"), ("a", "a", "c", "b"),
                    ("a", "b", "c", "c"), ("a", "b", "short", "b")):
            rejects(lambda: inspect(bad, method), "aliased or short raw update target")

    def forward(args, updates):
        fn = c_parser.CParser().parse(f"""
            static long long f_send(long long v0[3], const long long v1[3], long long v2[3]) {{
                return f_change({','.join('v' + str(i) for i in args)});
            }}
        """).ext[0]
        call = ["call", "change", *(inputs[i][0] for i in args)]
        sender = {"fn": "send", "inputs": inputs[:3], "uses": ["Change"], "updates": updates,
                  "body": [[list(dict.fromkeys(call[1:])), "return", call]]}
        translation.contracted(fn, sender, contracts)

    forward([0, 1, 2, 1], clauses)
    rejects(lambda: forward([0, 1, 2, 1], clauses[:2]), "missing projected write")
    rejects(lambda: forward([0, 1, 0, 1], clauses), "aliased checked writers")
    rejects(lambda: forward([0, 2, 1, 2], clauses), "second projected write to read-only input")
    rejects(lambda: forward([0, 1, 2, 2], clauses), "second checked writer aliased with a reader")


def check_scopes():
    def inspect(name="x", result="flag"):
        fn = c_parser.CParser().parse(f"""
            typedef long long V;
            V sample(V v_flag) {{
                if (v_flag) {{ V v_{name}=0LL; }} else {{ V v_x=1LL; }}
                return cl_leave(v_{result});
            }}
        """).ext[-1]
        body = [[["flag"], "if", "flag", [[[], "var", name, 0]], [[[], "var", "x", 1]]],
                [[result], "return", result]]
        compare_block(fn.body, body, {}, {"cells": 3}, ["flag"], {"sample"})

    inspect()  # Same name in disjoint scopes.
    for name in ("flag", "cells", "sample", "num"):
        rejects(lambda: inspect(name), f"shadowed name {name}")
    rejects(lambda: inspect(result="x"), "read from an expired branch")

    fn = c_parser.CParser().parse("""
        static long long f_local(void) { long long v0[3]={0}; return f_write(v0); }
    """).ext[0]
    write = {"intent": "Write", "inputs": [["dest", [0, 9], [3]]], "body": [],
             "updates": ["dest", 0, 1]}
    spec = {"fn": "local", "inputs": [], "uses": ["Write"],
            "body": [[[], "var", "data", [3, 0, 9], 0],
                     [["write", "data"], "return", ["call", "write", "data"]]]}
    translation.contracted(fn, spec, {"write": write})
    for action in ("seal", "release"):
        spec["body"].insert(1, [["data"], action, "data"])
        rejects(lambda: translation.contracted(fn, spec, {"write": write}), f"write after {action}")
        spec["body"].pop(1)


def check_array_precondition():
    # i == 3 is a valid input but must short-circuit before reading data[i].
    # Even the array unused by the predicate must be checked before requires.
    spec = {"fn": "guarded", "inputs": [["data", [0, 10], [3]], ["i", [0, 3]],
                                        ["other", [0, 10], [3]]],
            "requires": ["&&", ["<", "i", 3], [">", ["at", "data", "i"], 0]]}
    _, wrapper = c_parser.CParser().parse("""
        typedef long long V;
        static V z_guarded(const V v0[3], V v1, const V v2[3]) {
            for (int j=0; j<3; ++j) if (v0[j]<0LL || v0[j]>10LL) cl_stop("argument-range");
            if (v1<0LL || v1>3LL) cl_stop("argument-range");
            for (int j=0; j<3; ++j) if (v2[j]<0LL || v2[j]>10LL) cl_stop("argument-range");
            if (!(v1<3LL && v0[v1]>0LL)) cl_stop("precondition");
            return f_guarded(v0,v1,v2);
        }
    """).ext
    translation.boundary(wrapper, spec)
    items = wrapper.body.block_items
    for order, reason in (
        ([1, 2, 3, 4], "missing data range check"),
        ([0, 1, 2, 4], "missing precondition"),
        ([0, 1, 3, 2, 4], "precondition before the final array range check"),
        ([0, 1, 2, 4, 3], "call before precondition"),
    ):
        wrapper.body.block_items = [items[i] for i in order]
        rejects(lambda: translation.boundary(wrapper, spec), reason)
    wrapper.body.block_items = items
    predicate = items[3].cond.expr
    predicate.left, predicate.right = predicate.right, predicate.left
    rejects(lambda: translation.boundary(wrapper, spec), "array read before index guard")
    predicate.left, predicate.right = predicate.right, predicate.left
    predicate.op = "&"
    rejects(lambda: translation.boundary(wrapper, spec), "eager array precondition")
    predicate.op = "&&"
    read = predicate.right.left
    read.name.name = "v2"
    rejects(lambda: translation.boundary(wrapper, spec), "precondition on another array")
    read.name.name = "v0"
    read.subscript = c.Constant("long long int", "0LL")
    rejects(lambda: translation.boundary(wrapper, spec), "precondition on another element")


def check_borrowed_calls():
    src, dst = ["src", [0, 10], [3]], ["dst", [0, 10], [3]]
    copy = {"fn": "copy", "inputs": [["a", [0, 2]], src, dst, ["b", [0, 2]]],
            "updates": ["dst", "b", ["at", "src", "a"]],
            "requires": ["&&", ["<=", "a", "b"], [">", ["at", "dst", "b"], 0]],
            "body": [[["dst", "src", "a", "b"], "set", ["at", "dst", "b"], ["at", "src", "a"]],
                     [["a"], "return", "a"]]}
    contracts = {"copy": copy, "first": {"inputs": [src]}, "pair": {"inputs": [src, dst]},
                 "peek": {"inputs": copy["inputs"]}}
    buffers = {"source": 3, "target": 3, "out": 1}
    _, wrapper, sample = c_parser.CParser().parse("""
        typedef long long V;
        static V z_copy(V v0, const V v1[3], V v2[3], V v3) {
            if (v0<0LL || v0>2LL) cl_stop("argument-range");
            for (int j=0; j<3; ++j) if (v1[j]<0LL || v1[j]>10LL) cl_stop("argument-range");
            for (int j=0; j<3; ++j) if (v2[j]<0LL || v2[j]>10LL) cl_stop("argument-range");
            if (v3<0LL || v3>2LL) cl_stop("argument-range");
            if (!(v0<=v3 && v2[v3]>0LL)) cl_stop("precondition");
            return f_copy(v0,v1,v2,v3);
        }
        void sample(void) {
            (t[0]=0LL,t[1]=(z_first(b_source)),z_copy(t[0],b_source,b_target,t[1]));
            (z_pair(b_source,b_source));
            t[0]=CL_INDEX(b_out,0LL);
            b_out[t[0]]=(t[1]=0LL,t[2]=2LL,z_peek(t[1],b_source,b_target,t[2]));
        }
    """).ext
    translation.boundary(wrapper, copy)
    loop = wrapper.body.block_items[1]
    loop.cond.right.value = "2"
    rejects(lambda: translation.boundary(wrapper, copy), "missing final element check")
    loop.cond.right.value = "3"
    loop.next.op = "--"
    rejects(lambda: translation.boundary(wrapper, copy), "backwards range check")
    loop.next.op = "++"
    loop.stmt.cond.left.left.name.name = "v2"
    rejects(lambda: translation.boundary(wrapper, copy), "range check on the wrong buffer")

    # Array references take no temporaries. The indexed store reserves t[0]
    # while evaluating the RHS, including its two scalar arguments.
    call = ["call", "copy", 0, "source", "target", ["call", "first", "source"]]
    statements = [[["copy", "first", "source", "target"], "do", call],
                  [["pair", "source"], "do", ["call", "pair", "source", "source"]],
                  [["out", "peek", "source", "target"], "set", ["at", "out", 0],
                   ["call", "peek", 0, "source", "target", 2]]]
    compare_block(sample.body, statements, contracts, buffers)
    effects = BufferAccess(contracts, buffers)
    effects.visit(sample.body)
    require(effects.reads == {"source", "target"} and effects.writes == {"target", "out"},
            "incorrect buffer effects at a checked call")
    check_update_placement(contracts, buffers)
    short = dict(buffers, source=2)
    rejects(lambda: compare_block(sample.body, statements, contracts, short), "short graph buffer")
    rejects(lambda: BufferAccess(contracts, short).visit(sample.body), "short C buffer")
    args = sample.body.block_items[0].exprs[-1].args.exprs
    args[1], args[2] = args[2], args[1]
    rejects(lambda: compare_block(sample.body, statements, contracts, buffers), "swapped buffers")
    args[1] = args[2]
    call[4] = "source"
    rejects(lambda: compare_block(sample.body, statements, contracts, buffers), "aliased graph update")
    rejects(lambda: BufferAccess(contracts, buffers).visit(sample.body), "aliased C update")


def check_slice_calls():
    # Keep side effects in order, including a checked offset computed with
    # nested temporaries. A following indexed store reserves slot zero.
    src, dst = ["src", [0, 9], [2]], ["dst", [0, 9], [2]]
    contracts = {"copy": {"inputs": [src, ["x", [0, 9]], dst, ["y", [0, 9]]],
                          "updates": ["dst", 0, ["at", "src", 0]], "body": []},
                 "first": {"inputs": [src]}}
    buffers = {"source": 6, "target": 6, "out": 1}
    code = """
        void test(void) {
            (t[0]=cl_index(z_next(),sizeof(b_source)/sizeof(b_source[0])-2+1),
             t[1]=z_next(),
             t[2]=cl_index((t[2]=v_i,t[3]=1LL,cl_add(t[2],t[3])),sizeof(b_target)/sizeof(b_target[0])-2+1),
             t[3]=7LL,z_copy(b_source+t[0],t[1],b_target+t[2],t[3]));
            t[0]=CL_INDEX(b_out,0LL);
            b_out[t[0]]=(t[1]=cl_index(4LL,sizeof(b_source)/sizeof(b_source[0])-2+1),z_first(b_source+t[1]));
        }
    """
    call = ["call", "copy", ["slice", "source", ["call", "next"], 2], ["call", "next"],
            ["slice", "target", ["+", "i", 1], 2], 7]
    statements = [[["copy", "next", "source", "target", "i"], "do", call],
                  [["out", "first", "source"], "set", ["at", "out", 0],
                   ["call", "first", ["slice", "source", 4, 2]]]]

    def parse(text):
        return c_parser.CParser().parse(text).ext[0].body

    def compare(body):
        compare_block(body, statements, contracts, buffers, visible=["i"])

    def access(body):
        visitor = BufferAccess(contracts, buffers, {"next": 0})
        visitor.visit(body)
        return visitor

    body = parse(code)
    compare(body)
    effects = access(body)
    require(effects.reads == {"source", "target"} and effects.writes == {"target", "out"},
            "wrong backing array effects")
    temps = Temporaries(4)
    temps.visit(body)
    require(temps.peak == 4, "wrong slice temporary count")
    for before, after in (
        ("sizeof(b_source[0])", "sizeof(b_target[0])"),
        ("-2+1", "-2+2"),
        ("-2+1", "-1+1"),
        ("b_target+t[2]", "b_target+t[1]"),
        ("b_source+t[0]", "b_source-t[0]"),
        ("cl_index(z_next(),sizeof(b_source)/sizeof(b_source[0])-2+1)", "z_next()"),
        ("b_target", "b_source"),
    ):
        changed = parse(code.replace(before, after))
        rejects(lambda: compare(changed), f"changed slice lowering {after}")
        rejects(lambda: access(changed), f"unpaired or aliased slice {after}")
    rejects(lambda: compare(parse(code.replace("z_next()", "1LL", 1))), "lost offset side effect")
    rejects(lambda: compare(parse(code.replace("t[2]=v_i", "t[2]=t[0]"))), "lost offset dependency")
    # Read-only borrows may overlap. A whole array in the middle consumes
    # no temporary, so the following slice still uses the very next slot.
    contracts["inspect"] = {"inputs": [src, ["whole", [0, 9], [6]], dst]}
    shared = parse("""
        void read(void) {
            (t[0]=cl_index(0LL,sizeof(b_source)/sizeof(b_source[0])-2+1),
             t[1]=cl_index(1LL,sizeof(b_source)/sizeof(b_source[0])-2+1),
             z_inspect(b_source+t[0],b_source,b_source+t[1]));
        }
    """)
    read = ["call", "inspect", ["slice", "source", 0, 2], "source", ["slice", "source", 1, 2]]
    compare_block(shared, [[["inspect", "source"], "do", read]], contracts, buffers)
    effects = access(shared)
    require(effects.reads == {"source"} and not effects.writes, "overlapping read-only slices")
    for invalid in (
        ["slice", "source", 0, 2],
        ["at", "source", 0, 2],
        ["call", "first", ["slice", "out", 0, 2]],
        ["call", "first", ["slice", "source", 0, 3]],
        ["call", "first", ["slice", "source", 0, "i"]],
        ["call", "num", ["slice", "source", 0, 2]],
        ["call", "copy", ["slice", "source", 0, 2], 1, ["slice", "source", 1, 2], 2],
    ):
        rejects(lambda: translation.runtime(invalid, contracts=contracts, buffers=buffers),
                "invalid raw slice")


def check_slice_contract():
    def view(name, size):
        return [name, [0, 9, "Item"], [size, "Slot"]]

    copy = {"intent": "Copy", "inputs": [view("src", 2), view("dst", 2)],
            "body": [], "updates": ["dst", 0, ["at", "src", 0]]}
    call = ["call", "copy", ["slice", "data", "i", 2], ["slice", "out", 0, 2]]
    spec = {"fn": "send", "inputs": [view("data", 4), view("out", 4), ["i", [0, 2, "Slot"]]],
            "uses": ["Copy"], "body": [[["copy", "data", "out", "i"], "return", call]],
            "updates": ["out", 0, ["at", "data", "i"]]}
    source = """
        static long long f_send(const long long v0[4],long long v1[4],long long v2) {
            return f_copy(v0+v2,v1+0LL);
        }
    """
    fn = c_parser.CParser().parse(source).ext[0]
    contracts = {"copy": copy}
    translation.contracted(fn, spec, contracts)
    # A dataflow node may supply an inferred index unit. Sharing its
    # backing array across overlapping read-only arguments is legal.
    shared = {"fn": "read", "uses": ["Compare"],
              "inputs": [view("data", 4), ["step", [1, 1, "Slot/Tick"]], ["n", [0, 1, "Tick"]]],
              "nodes": [{"id": "start", "depends": ["step", "n"], "expr": ["*", "step", "n"]},
                        {"id": "result", "depends": ["compare", "data", "start"],
                         "expr": ["call", "compare", ["slice", "data", 0, 2], ["slice", "data", "start", 2]]}]}
    translation.ContractGraph(shared, {"compare": {"intent": "Compare", "inputs": copy["inputs"]}})
    shifted = c_parser.CParser().parse(source.replace("v0+v2", "v0+0LL")).ext[0]
    rejects(lambda: translation.contracted(shifted, spec, contracts), "changed verified offset")
    spec["inputs"][2][1][2] = "Item"
    rejects(lambda: translation.contracted(fn, spec, contracts), "incorrect offset unit")
    spec["inputs"][2][1][2] = "Slot"
    for expr, edges in (
        (call, ["copy", "data", "out"]),
        (["slice", "data", "i", 2], ["data", "i"]),
        (["call", "copy", ["slice", "out", 1, 2], call[3]], ["copy", "out"]),
        (["call", "copy", ["slice", "data", 3, 2], call[3]], ["copy", "data", "out"]),
        (["call", "copy", ["slice", "data", 0, 1], call[3]], ["copy", "data", "out"]),
        (["call", "copy", ["slice", "data", ["==", "i", 1], 2], call[3]], ["copy", "data", "out", "i"]),
    ):
        changed = dict(spec, body=[[edges, "return", expr]])
        rejects(lambda: translation.ContractGraph(changed, contracts), "invalid verified slice")

    # Adjacent windows can borrow the same base, in either order. A whole
    # array cannot be split implicitly, even if a writer touches one cell.
    for src, dst in ((2, 0), (0, 2)):
        actual = ["call", "copy", ["slice", "out", src, 2], ["slice", "out", dst, 2]]
        forward = dict(spec, body=[[["copy", "out"], "return", actual]], updates=["out", dst, ["at", "out", src]])
        translation.ContractGraph(forward, contracts)
        for position in (2, 3):
            mixed = dict(copy, inputs=copy["inputs"].copy())
            mixed["inputs"][position - 2] = view(copy["inputs"][position - 2][0], 4)
            args = actual.copy()
            args[position] = "out"
            invalid = dict(forward, body=[[["copy", "out"], "return", args]])
            rejects(lambda: translation.ContractGraph(invalid, {"copy": mixed}), "whole and sliced alias")
    # Two independent writes to one physical array project onto distinct
    # positions in a single public result.
    dual = {"intent": "Dual", "inputs": copy["inputs"], "body": [],
            "updates": [["src", 0, 1], ["dst", 0, 2]]}
    send = {"fn": "send", "inputs": [view("out", 4)], "uses": ["Dual"],
            "updates": [["out", 0, 1], ["out", 2, 2]],
            "body": [[["dual", "out"], "return", ["call", "dual", ["slice", "out", 0, 2],
                                                  ["slice", "out", 2, 2]]]]}
    fn = c_parser.CParser().parse("""
        static long long f_send(long long v0[4]) { return f_dual(v0+0LL,v0+2LL); }
    """).ext[0]
    translation.contracted(fn, send, {"dual": dual})


def check_segment_guards():
    # Four windows share an array. The first two write, so the last two
    # may overlap each other. The whole array consumes no temporary.
    arguments = [["a", 1], ["other", 8], ["n", 0], ["b", 3], ["c", 2], ["d", 1], ["last", 0]]
    inputs = [[name, [0, 9], [size]] if size else [name, [0, 9]] for name, size in arguments]
    spec = {"inputs": inputs, "body": [], "updates": [["a", 0, 0], ["b", 0, 0]]}
    contracts = {"work": spec}
    buffers = {"data": 8, "other": 8}
    call = ["call", "work", ["slice", "data", 0, 1], "other", 7, ["slice", "data", 1, 3],
            ["slice", "data", 4, 2], ["slice", "data", "i", 1], ["call", "next"]]
    statements = [[["work", "data", "other", "i", "next"], "do", call]]
    saves = [
        "t[0]=cl_index(0LL,sizeof(b_data)/sizeof(b_data[0])-1+1)",
        "t[1]=7LL",
        "t[2]=cl_index(1LL,sizeof(b_data)/sizeof(b_data[0])-3+1)",
        "t[3]=cl_index(4LL,sizeof(b_data)/sizeof(b_data[0])-2+1)",
        "t[4]=cl_index(v_i,sizeof(b_data)/sizeof(b_data[0])-1+1)",
        "t[5]=z_next()",
    ]
    guards = [
        '((t[0]+1<=t[2]||t[2]+3<=t[0])?0:cl_stop("update-alias"))',
        '((t[0]+1<=t[3]||t[3]+2<=t[0])?0:cl_stop("update-alias"))',
        '((t[2]+3<=t[3]||t[3]+2<=t[2])?0:cl_stop("update-alias"))',
        '((t[0]+1<=t[4]||t[4]+1<=t[0])?0:cl_stop("update-alias"))',
        '((t[2]+3<=t[4]||t[4]+1<=t[2])?0:cl_stop("update-alias"))',
    ]
    final = "z_work(b_data+t[0],b_other,t[1],b_data+t[2],b_data+t[3],b_data+t[4],t[5])"

    def parse(parts):
        return c_parser.CParser().parse("void test(void){(" + ",".join(parts) + ");}").ext[0].body

    def compare(body):
        compare_block(body, statements, contracts, buffers, visible=["i", "j", "k"])

    def access(body):
        visitor = BufferAccess(contracts, buffers, {"next": 0})
        visitor.visit(body)
        return visitor

    parts = [*saves, *guards[3:], final]
    valid = parse(parts)
    compare(valid)
    effects = access(valid)
    require(effects.reads == {"data", "other"} and effects.writes == {"data"}, "segment effects")
    # If the offset itself is invalid, cl_index must stop before endpoint
    # arithmetic. It is not an in-bounds literal overlap at bind time.
    bad_index = call.copy()
    bad_index[5] = ["slice", "data", 7, 3]
    bad_index[7] = ["slice", "data", 7, 1]
    out = [*saves, guards[0], guards[2], guards[4], final]
    out[2] = saves[2].replace("1LL", "7LL")
    out[4] = saves[4].replace("v_i", "7LL")
    checked = parse(out)
    compare_block(checked, [[["work", "data", "other", "next"], "do", bad_index]], contracts, buffers)
    access(checked)
    for altered in ([*saves, *guards, final], [*saves, guards[3], final]):
        rejects(lambda: compare(parse(altered)), "stale guard set after constant separation")
        rejects(lambda: access(parse(altered)), "stale C guards after constant separation")

    # For a common local base the displacement difference determines separation.
    shifted = call.copy()
    shifted[2] = ["slice", "data", "i", 1]
    shifted[5] = ["slice", "data", ["+", "i", 1], 3]
    shift_saves = saves.copy()
    shift_saves[0] = saves[0].replace("0LL", "v_i")
    shift_saves[2] = saves[2].replace("1LL", "(t[2]=v_i,t[3]=1LL,cl_add(t[2],t[3]))")
    shift_parts = [*shift_saves, *guards[1:4], final]
    shift_body = parse(shift_parts)
    compare_block(shift_body, [[statements[0][0], "do", shifted]], contracts, buffers, visible=["i"])
    access(shift_body)
    for old, new in [("v_i", "v_j"), ("1LL", "0LL"), ("cl_add", "cl_mul"), ("cl_add(t[2]", "cl_add(t[1]")]:
        changed = shift_parts.copy()
        changed[2] = changed[2].replace(old, new)
        rejects(lambda: access(parse(changed)), "unsound common local evidence")

    # Restore five genuinely dynamic pairs for the ordering and corruption cases.
    variable = call.copy()
    variable[5] = ["slice", "data", "j", 3]
    variable[6] = ["slice", "data", "k", 2]
    statements = [[["work", "data", "other", "i", "j", "k", "next"], "do", variable]]
    saves[2] = saves[2].replace("1LL", "v_j")
    saves[3] = saves[3].replace("4LL", "v_k")
    parts = [*saves, *guards, final]
    compare(parse(parts))
    access(parse(parts))
    for original, replacement in (
        (guards[0], []),
        (guards[0], [guards[0].replace("t[2]", "t[1]")]),
        (guards[1], [guards[1].replace("+2", "+3")]),
        (guards[1], [guards[1].replace("<=", "<")]),
        (guards[2], [guards[2].replace("||", "&&")]),
        (guards[2], [guards[2].replace("update-alias", "argument-range")]),
        (guards[3], [guards[3].replace("?0:", "?0LL:")]),
        (guards[4], [guards[4], '((t[3]+2<=t[4]||t[4]+1<=t[3])?0:cl_stop("update-alias"))']),
        (saves[2], [saves[2].replace("v_j", "0LL")]),
        (final, [final.replace("b_other", "b_data")]),
    ):
        pos = parts.index(original)
        changed = parse(parts[:pos] + replacement + parts[pos+1:])
        rejects(lambda: compare(changed), f"wrong segment lowering {replacement}")
        rejects(lambda: access(changed), f"wrong segment protection {replacement}")
    for left, right in ((saves[-1], guards[0]), (guards[2], guards[3]), (guards[-1], final)):
        changed = parts.copy()
        changed[parts.index(left)], changed[parts.index(right)] = right, left
        body = parse(changed)
        rejects(lambda: compare(body), "wrong segment evaluation order")
        rejects(lambda: access(body), "wrong segment guard order")
    for index, value in ((3, "data"), (5, ["slice", "data", 0, 3]), (6, ["slice", "data", 3, 2])):
        invalid = call.copy()
        invalid[index] = value
        rejects(lambda: translation.runtime(invalid, contracts=contracts, buffers=buffers),
                "statically overlapping raw windows")


def check_update_placement(contracts, buffers):
    def inspect(code):
        body = c_parser.CParser().parse("typedef long long V; V sample(void) {" + code + "}").ext[-1].body
        BufferAccess(contracts, buffers).visit(body)

    call = "(t[0]=0LL,t[1]=2LL,z_copy(t[0],b_source,b_target,t[1]))"
    inspect(f"V v_x={call}; v_x={call}; {call}; return cl_leave({call});")
    for invalid in (
        f"if ({call}) {{}}",
        f"while ({call}) {{}}",
        f"AT(b_out,{call});",
        f"t[0]=CL_INDEX(b_out,{call});",
        "t[0]=CL_INDEX(b_out,0LL); b_out[t[0]]=(t[1]=0LL,t[2]=2LL,z_copy(t[1],b_source,b_target,t[2]));",
        f"V v_x=(t[0]={call},t[1]=1LL,cl_add(t[0],t[1]));",
        f"v_x=(t[0]={call},z_num(t[0]));",
        f"return cl_leave(v_flag ? {call} : 0LL);",
    ):
        rejects(lambda: inspect(invalid), f"hidden update in {invalid}")


def check_expression_mutations(procedures, buffers, mutate_body):
    view = ["call", "traceOperand", ["slice", "child", ["*", "e", 8], 8], "e", "j", "operands"]
    for name, before, after in [
        ("traceExpr", ["call", "num", view],
         ["call", "num", [*view[:2], ["slice", "child", ["*", "e", 7], 8], *view[3:]]]),
        ("make", ["slice", "loc", "e", 1], ["slice", "loc", ["at", "eTop", 0], 1]),
        ("make", ["call", "markResult", "k", "v", ["text", "id"], ["text", "at"], ["text", "span"], ["text", "result"]],
         ["call", "markResult", "k", "v", ["text", "id"], ["text", "at"], ["text", "text"], ["text", "result"]]),
        ("readOperands", ["!", "attached"], 0),
        ("showExpr", ["at", "slot", "e"], ["at", "slot", 0]),
        ("showExpr", ["call", "showNumber", "v", "mode", ["text", SIGNED_PAIRS]],
         ["call", "showNumber", "v", 1, ["text", SIGNED_PAIRS]]),
        ("showExpr", ["||", ["==", "mode", 1], ["==", "k", ["text", "call"]]], ["==", "mode", 1]),
        ("showExpr", ["call", "callHead", "v", "native"], ["call", "callHead", "v", "mode"]),
        ("showExpr", ["?:", "j", ["text", ", "], ["text", ""]], ["text", ", "]),
        ("showExpr", ["call", "showExpr", ["at", "child", ["+", ["*", "e", 8], "j"]], ["?:", ["==", "mode", 3], 2, "mode"]],
         ["call", "showExpr", ["at", "child", ["*", "e", 8]], ["?:", ["==", "mode", 3], 2, "mode"]]),
        ("showExpr", ["call", "showExpr", ["at", "child", ["+", ["*", "e", 8], "j"]], ["?:", ["==", "mode", 3], 2, "mode"]],
         ["call", "showExpr", ["at", "child", ["+", ["*", "e", 8], "j"]], 1]),
        ("showExpr", [">=", ["call", "graphTag", "k"], 8], [">", ["call", "graphTag", "k"], 8]),
        ("showExpr", ["?:", "mode", ["call", "quote", "v"], ["call", "put", "v"]], ["call", "put", "v"]),
        ("showExpr", ["text", SIGNED_PAIRS], ["text", SIGNED_PAIRS[:-1] + "0"]),
        ("integer", ["call", "quoteInteger", "x"], ["call", "quoteInteger", 0]),
        ("integer", ["==", "mode", 3], ["==", "mode", 2]),
        ("integer", ["-", "end", "i"], "end"),
        ("integer", ["call", "decimalStep", "x", ["call", "byte", "raw", "i"], "neg"],
         ["call", "decimalStep", "x", ["call", "byte", "raw", 0], "neg"]),
        ("integer", ["call", "decimalValue", "x", "neg"], ["call", "decimalValue", "x", 1]),
        ("integer", [">", "x", 0], ["<", "x", 0]),
        ("integer", [">", "form", 2], [">", "form", 3]),
        ("readRange", ["call", "integer", 0], ["call", "integer", 2]),
        ("loadProgram", ["call", "integer", 3], ["call", "integer", 0]),
        ("readDeclaration", ["call", "readWord", -2], ["call", "readWord", -1]),
        ("field", ["call", "readWord", -1], ["call", "readWord", -2]),
        ("procExpr", [["showExpr", "e"], "return", ["call", "showExpr", "e", 2]],
         [["showExpr", "e"], "return", ["call", "showExpr", "e", 1]]),
        ("showRange", ["at", "varLo", "i"], ["at", "varLo", "p"]),
        ("showRange", ["at", "varHi", "i"], ["at", "varLo", "i"]),
        ("boundary", ["call", "showNumber", ["at", "lower", "p"], 2, ["text", SIGNED_PAIRS]],
         ["call", "showNumber", ["at", "lower", "p"], 0, ["text", SIGNED_PAIRS]]),
        ("readOperands", ["at", "height", "a"], ["at", "height", "e"]),
        ("readOperands", ["call", "childEdge", "e", "j"], ["call", "childEdge", "a", "j"]),
        ("readOperands", ["<", "nameOrFirst", 0], ["<=", "nameOrFirst", 0]),
        ("readOperands", ["slice", "pendingArgs", ["call", "pendingSlot", "level", 0], 3],
                         ["slice", "pendingArgs", ["call", "pendingSlot", "level", 1], 3]),
        ("readOperands", ["==", "form", -9], ["==", "form", 9]),
        ("readOperands", ["call", "error", ["text", "operator"]], ["text", "]"]),
        ("readOperands", ["==", ["at", "op", "width"], ["text", "num"]], 1),
        ("readOperands", ["at", "val", "width"], 1),
        ("readOperands", ["call", "pendingSlot", "level", "j"],
         ["call", "pendingSlot", "level", ["-", ["-", "n", 1], "j"]]),
        ("readOperands", ["slice", "child", "edgeId", 1], ["slice", "child", "e", 1]),
        ("readOperands", ["==", "form", -8], ["==", "form", 8]),
        ("primary", ["call", "peek", "currentToken", ["text", "$string"]], ["call", "tokenText", ["at", "currentToken", 0]]),
        ("primary", ["call", "byte", "prefix", 1], 0),
        ("primary", [">=", "family", 5], [">=", "family", 4]),
        ("primary", ["?:", ["==", "family", 6], ["text", "neg"], "prefix"], "prefix"),
        ("primary", ["call", "integer", 1], ["call", "integer", 0]),
        ("primary", ["call", "parseExpr", 1, ["+", "depth", 1], "level"],
         ["call", "parseExpr", 1, ["+", "depth", 1], ["+", "level", 1]]),
        ("parseExpr", ["==", "look", ["text", "?"]], ["==", "look", ["text", "?:"]]),
        ("parseExpr", ["call", "parseExpr", "right", ["+", "depth", 1], ["+", "level", 1]],
         ["call", "parseExpr", "p", ["+", "depth", 1], ["+", "level", 1]]),
        ("parseExpr", ["call", "readOperands", ["text", "?:"], ["-", "x"], "at", "y", "level", "z"],
                      ["call", "readOperands", ["text", "?:"], ["-", "x"], "at", "z", "level", "y"]),
        ("parseExpr", ["call", "readOperands", "k", ["-", "x"], "at", "y", "level", 0],
                      ["call", "readOperands", "k", "x", "at", "y", "level", 0]),
        ("procBlock", ["call", "storeRow", "stTop", 16383], ["call", "storeRow", "stTop", 16384]),
        ("graphBlock", ["at", "after", "tail"], ["at", "after", "i"]),
        ("graphExpr", ["-", "depth", 1], "depth"),
        ("graphExpr", ["call", "parseExpr", 1, 0, 0], ["call", "parseExpr", 1, 0, 1]),
        ("graphExpr", ["call", "graphTag", "k"], 1),
        ("graphExpr", ["==", "form", 11], ["==", "form", 10]),
        ("readFn", ["call", "graphExpr", "json"], ["call", "graphExpr", 1]),
        ("graphBlock", [["invExpr", "i", "json", "graphExpr"], "set", ["at", "invExpr", "i"], ["call", "graphExpr", "json"]],
                       [["invExpr", "i", "json", "graphExpr"], "set", ["at", "invExpr", "i"], ["call", "graphExpr", 0]]),
    ]:
        changed = mutate_body(name, before, after)
        rejects(lambda: check_expression_storage(changed, buffers), name + ": wrong expression operands")

    # A reader must not overwrite a row, lend its storage or attach a
    # child through a second call site, even when nested in a branch.
    reader = next(p for p in procedures if p["proc"] == "showExpr")
    for stmt in [
        [["op", "e"], "set", ["at", "op", "e"], 0],
        [["takeOperand", "eTop", "e"], "do", ["call", "takeOperand", "eTop", "e"]],
        [["takeOperand", "pendingArgs", "e"], "do", ["call", "takeOperand", ["slice", "pendingArgs", 0, 1], "e"]],
        [["readOperands", "e"], "do", ["call", "readOperands", ["text", "!"], ["-", "e"], 1, 0, 0, 0]],
    ]:
        extra = [["e"], "if", "e", [stmt], []]
        altered = dict(reader, body=[extra, *reader["body"]])
        changed = [altered if p is reader else p for p in procedures]
        rejects(lambda: check_expression_storage(changed, buffers), "extra expression writer")
    for name in ("pendingArgs", "child"):
        smaller = {**buffers, name: buffers[name] - 1}
        rejects(lambda: check_expression_storage(procedures, smaller), name + ": truncated expression table")


def check_builtin_calls(clc):
    """Resolve the entire runtime vocabulary without executing any builtins."""
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "calls.cl"

        def program(calls, error=None):
            source = ["unverified proc main() uses [" + ",".join(calls) + "] {"]
            for name, arity in calls.items():
                source.append(f"    [{name}] {name}(" + ",".join(["0"] * arity) + ");")
            path.write_text("\n".join([*source, "    [] return 0;", "}"]), encoding="ascii")
            result = subprocess.run([clc, "emit-c", path, "main"], capture_output=True, text=True)
            if error:
                require(result.returncode == 1 and not result.stdout and error in result.stderr,
                        f"expected {error}, got {result.stderr}")
            else:
                require(result.returncode == 0 and all("z_" + name + "(" in result.stdout for name in calls),
                        "missing builtin call: " + result.stderr)

        program(BUILTINS)
        for name, arity in BUILTINS.items():
            program({name: arity + 1}, "arity " + name)
        # A nonmember of a populated length group and two absent lengths.
        for name in ("cachePet", "xx", "cacheCommitX"):
            program({name: 0}, "unknown-function " + name)


def check_reserved_names(clc):
    """Each of the four declaration sites must reject each namespace before emission."""
    header = """intent Helper() -> 0..0 { uses []; ensures result == 0; }
fn helper implements Helper { return [] = 0; }
"""
    forms = [
        "unverified proc main() uses [] { [] var candidate = 0; [candidate] return candidate; }",
        "unverified proc main(candidate) uses [] { [candidate] return candidate; }",
        """intent Main(candidate: 0..1) -> 0..1 { uses []; ensures result == candidate; }
fn main implements Main { return [candidate] = candidate; }""",
        """intent Main() -> 0..0 { uses []; ensures result == 0; }
proc main implements Main { [] var candidate: 0..1 = 0; [candidate] return candidate; }""",
    ]
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "reserved.cl"
        for form in forms:
            for name in ("items", "helper", "cacheGet", "cachePet"):
                definition = form.replace("candidate", name) + "\n"
                buffer = "buffer items[1];\n"
                source = buffer + definition if form.startswith("unverified") else definition + buffer
                path.write_text(header + source + "unverified proc entry() uses [] { [] return 0; }\n",
                                encoding="ascii")
                result = subprocess.run([clc, "emit-c", path, "entry"], capture_output=True, text=True)
                if name == "cachePet":
                    require(result.returncode == 0 and result.stdout, "nonmember rejected: " + result.stderr)
                else:
                    require(result.returncode == 1 and not result.stdout and "reserved " + name in result.stderr,
                            f"missing collision for {name} in {form}: {result.stderr}")


def check_dispatch_mutations(graph):
    def reject_change(key, name, change):
        field = "fn" if key == "functions" else "proc"
        proc = next(p for p in graph[key] if p[field] == name)
        clone = json.loads(json.dumps(proc))
        change(clone)
        changed = {**graph, key: [clone if p is proc else p for p in graph[key]]}
        rejects(lambda: check_dispatch_tables(changed), "changed " + name + " dispatch")

    def alter(name, change):
        reject_change("functions", name, lambda p: change(p["body"]))

    for name in ("installNames", "builtin", "mathOp", "globalName", "rawOperation"):
        reject_change("functions", name, lambda f: f.update(unverified=True))
        reject_change("functions", name, lambda f: f.update(ensures=["==", "result", 0]))
        alter(name, lambda b: b.pop(0))
        alter(name, lambda b: b.insert(0, b[0]))
        alter(name, lambda b: b[-1].__setitem__(2, 1))
    alter("installNames", lambda b: b[0].__setitem__(3, "b"))
    alter("builtin", lambda b: b[0][2].__setitem__(2, 4))
    alter("builtin", lambda b: b[0][3][0][2][2].__setitem__(2, 1))
    alter("builtin", lambda b: b[0][3][0][3][0].__setitem__(2, 2))
    alter("builtin", lambda b: b[0][3][-1].__setitem__(2, 0))
    alter("globalName", lambda b: b[0][2][1][1][2].__setitem__(1, "bufferId"))
    alter("globalName", lambda b: b[0][2][1][2].__setitem__(0, ">"))
    reject_change("functions", "globalName", lambda f: f.update(uses=["Builtin"]))
    alter("mathOp", lambda b: b[0][2].__setitem__(0, "!="))
    alter("mathOp", lambda b: b[1][3][0].__setitem__(2, 2))

    def startup(change):
        reject_change("procedures", "main", lambda p: change(p["body"]))

    startup(lambda b: b[1][2][2].__setitem__(2, 6))
    startup(lambda b: b[0][2].__setitem__(3, b[0][2][4]))
    startup(lambda b: b[0][2].__setitem__(3, ["text", "argx"]))
    startup(lambda b: b.insert(3, b[0]))
    startup(lambda b: b.insert(3, [["builtinNames"], "set", ["at", "builtinNames", 0], 0]))
    startup(lambda b: b.insert(3, [["builtinNames"], "do", ["call", "other", "builtinNames"]]))
    rejects(lambda: check_dispatch_tables({**graph, "buffers": [
        [k, 20 if k == "builtinNames" else n] for k, n in graph["buffers"]]}), "short builtin table")

    def change_call(name, callee, index, value):
        def replace(p):
            stmt = next(s for s in graph_statements(p["body"]) if callee in s[0])
            expr = stmt[3]
            target = expr[3] if expr[0] == "?:" else expr
            require(target[:2] == ["call", callee] and target[index] != value, "stale dispatch mutation")
            target[index] = value
        reject_change("procedures", name, replace)

    change_call("checkProcExpr", "builtin", 3, ["call", "len", "k"])
    change_call("checkProcExpr", "builtin", 4, "other")
    def wrong_lookup(name, index, value, occurrence=0):
        def replace(p):
            stmt = [s for s in graph_statements(p["body"]) if "globalName" in s[0]][occurrence]
            lookup = stmt[2][2] if stmt[2][0] == "&&" else stmt[2]
            require(lookup[:2] == ["call", "globalName"], "missing global lookup")
            require(lookup[index] != value, "stale global lookup mutation")
            lookup[index] = value
        reject_change("procedures", name, replace)

    wrong_lookup("checkBlock", 4, ["call", "builtin", ["at", "variable", "i"], ["call", "len", "i"], "builtinNames"])
    wrong_lookup("checkProcs", 2, ["at", "bufIndex", "i"])
    wrong_lookup("checkProcs", 3, ["at", "bufIndex", "key"], 1)
    wrong_lookup("checkProcs", 4, ["call", "builtin", "i", ["call", "len", "key"], "builtinNames"], 1)
    alter("rawOperation", lambda b: b[-2][-1].__setitem__(2, "name"))
    alter("rawOperation", lambda b: b[-2][-1].__setitem__(1, "other"))
    alter("rawOperation", lambda b: b[-2][-1].__setitem__(2, ["text", "+"]))
    alter("rawOperation", lambda b: b[-1][2].__setitem__(2, ["text", "cl_sub("]))
    alter("rawOperation", lambda b: b[3][3][0].__setitem__(2, ["text", "("]))


def graph_writes(procedures, specs, buffers):
    # BufferAccess independently restricts updates in C to statement roots.
    for proc in procedures:
        for stmt in graph_statements(proc["body"]):
            _, kind, *args = stmt
            if kind == "set" and isinstance(args[0], list):
                yield proc["proc"], stmt, None, {args[0][1]}
            expr = args[-1] if kind in ("var", "set") else args[0]
            if isinstance(expr, list) and expr[0] == "call":
                views = translation.borrowed_arguments(specs.get(expr[1]), expr[2:], buffers)
                yield proc["proc"], stmt, expr[1], {v.name for v in views.values() if v.writable}


def check_symbolic_rows(procedures, specs, buffers):
    """A reset or transfer must cover exactly the fields owned by that step."""
    form = {"formRow", "formKind", "formA", "formB"}
    require(buffers.get("top") == 1 and buffers.get("delta") == 32768 * 16
            and all(buffers.get(k) == 32768 for k in form | {"lo", "hi", "identity", "opaque", "origin"}),
            "inconsistent symbolic row capacities")
    expected = {
        ("interval", "storeRow"): {"top"}, ("copyVal", "reserveCopy"): {"top"},
        ("interval", "startForm"): form | {"identity"}, ("copyVal", "resetForm"): form,
        ("compareReads", "resetForm"): form,
        ("arithmeticTerm", "recordOperands"): form, ("importBounds", "recordOperands"): form,
        ("importBounds", "storeChoices"): {"formKind", "formA", "formB", "choiceRows"},
        ("snapshotCell", "recordRead"): {"formA", "readValue", "readCount", "readHint"},
        ("interval", "clearTerms"): {"delta"}, ("interval", "arbitrary"): {"delta", "axes", "opaque"},
        ("copyVal", "copyTerms"): {"delta"}, ("add", "residualTerms"): {"delta"},
        ("multiply", "scaleTerms"): {"delta"}, ("symbolic", "guardBasis"): {"origin", "delta", "opaque", "orderCount"},
        ("checkPath", "resetPath"): {"top", "axes", "choiceGroups", "disjointCount", "orderCount",
                                     "readCount", "regionCount", "termCount"},
        ("checkPath", None): {"top"}, ("sameTermOperand", None): {"top"}, ("matchCell", None): {"top"},
    }
    for owner, _, kernel, writes in graph_writes(procedures, specs, buffers):
        if writes & (form | {"top", "delta"}):
            require(expected.pop((owner, kernel), None) == writes, owner + ": unexpected symbolic row writer")
    require(not expected, "incomplete symbolic row writes")
    tracked = {"readCount", "readOwner", "readIndex", "readValue", "readHead", "readHint"}
    writers = [(owner, kernel, writes & tracked)
               for owner, _, kernel, writes in graph_writes(procedures, specs, buffers) if writes & tracked]
    require(sorted(writers) == [
        ("checkPath", "resetPath", {"readCount"}),
        ("snapshotCell", "publishRead", {"readCount", "readOwner", "readIndex", "readHead"}),
        ("snapshotCell", "recordRead", {"readCount", "readValue", "readHint"})], "unexpected snapshot writer")
    sums = [(p, kernel) for p, _, kernel, writes in graph_writes(procedures, specs, buffers)
            if "sumLimits" in writes]
    require(buffers.get("sumLimits") == 5 and sums ==
            [("offsetEvidence", k) for k in ("beginSum", "mergeLower", "mergeUpper")] +
            [("add", "sumEnd")] * 2, "incorrect sum scratch writes")
    limits = [(p, kernel) for p, _, kernel, writes in graph_writes(procedures, specs, buffers)
              if "productLimits" in writes]
    require(buffers.get("productLimits") == 5 and limits == [("multiply", k) for k in
            ["beginProduct", "mergeLower", "mergeUpper", *(4 * ["productEnd"])]], "incorrect product scratch writes")
    corners = [(p, kernel) for p, _, kernel, writes in graph_writes(procedures, specs, buffers)
               if "cornerRange" in writes]
    require(buffers.get("cornerRange") == 2 and sorted(corners) == [
            ("multiply", "hull"), ("rejoinParts", "multipleRange")],
            "incorrect corner range writes")


def check_order_projection(procedures, specs, buffers):
    """Bind arithmetic row projections to the signs stored on this path."""
    bodies = {p["proc"]: p["body"] for p in procedures}
    body = bodies["compareValues"]
    rows = ["orderCount", "orderLeft", "orderRight", "orderDir"]
    count = ["at", "orderCount", 0]
    changed = ["||", ["!=", "a", "originalLeft"], ["!=", "b", "originalRight"]]
    sign = ["at", "direction", "j"]
    writes = [(p, stmt[1:]) for p, stmt, _, names in graph_writes(procedures, specs, buffers)
              if names.intersection(rows)]
    require(sorted(p for p, _ in writes) ==
            ["checkPath", "compareReads", "compareValues", "compareValues", "importBounds",
             "propagateEntry", "propagateEntry", "symbolic", "symbolic"],
            "unexpected writer of order rows")
    reset = [stmt for p, stmt in writes if p == "checkPath"]
    path = [s[1:] for s in bodies["checkPath"]]
    require(reset == [["do", ["call", "resetPath", "top", "termCount", "orderCount", "choiceGroups",
                              "readCount", "regionCount", "disjointCount", "axes"]]] and path[2:3] == reset,
            "order rows must reset at path entry")

    def call(name, *args):
        return ["call", name, *args]

    def strip(block):
        return [s[1:] for s in block]

    require(strip(body[:3]) == [["var", "originalLeft", "a"], ["var", "originalRight", "b"],
                               ["var", "looking", 1]] and body[3][1:3] == ["while", "looking"],
            "missing original operands")
    descent = body[3][3]
    require(strip(descent[:-1]) == [
        ["set", "looking", 0], ["var", "leftForm", ["at", "formRow", "a"]],
        ["var", "rightForm", ["at", "formRow", "b"]],
        ["var", "operation", ["at", "formKind", "leftForm"]]], "wrong order source rows")
    is_op = lambda op: ["==", "operation", ["text", op]]
    same_op = ["&&", ["||", ["||", is_op("+"), is_op("-")], is_op("*")],
               ["==", "operation", ["at", "formKind", "rightForm"]]]
    require(descent[-1][1:3] == ["if", same_op], "mixed arithmetic operators")
    candidate = descent[-1][3]
    names = ["p", "q", "u", "v"]
    shared = [("p", "u"), ("q", "v"), ("p", "v"), ("q", "u")]
    same = [call("sameTermOperand", a, b, -1) for a, b in shared]
    ordered = [["==", call("knownOrder", a, b, 0), 0] for a, b in shared]
    reads = [["var", x, ["at", table, root]] for x, table, root in zip(
        names, ["formA", "formB"] * 2, ["leftForm"] * 2 + ["rightForm"] * 2)]
    require(strip(candidate[-8:-2]) == [
        *reads, ["var", "headCode", call("byte", "operation", 0)],
        ["var", "match", call("sharedOperand", "headCode", *same)]],
        "wrong shared operand comparison")
    require(strip(candidate[-2][3]) ==
            [["set", "match", call("sharedOperand", "headCode", *ordered)]]
            and candidate[-1][1:3] == ["if", "match"], "shared operands must be equal")
    projection = candidate[-1][3]
    select = lambda index: call("operandRow", "match", index, 32768, *names)
    endpoint = lambda op, table: call(op, ["at", table, "common"], ["at", table, "otherCopy"])
    require(strip(projection[:-2]) == [["var", "common", select(0)], ["var", "otherCopy", select(2)],
            ["var", "slope", call("orderSlope", "headCode", "match", endpoint("max", "lo"),
                                  endpoint("min", "hi"))]], "wrong multiplier bounds")
    guard = projection[-2]
    require(guard[1:3] == ["if", ["&&", ["&&", ["!", "slope"], is_op("*")], count]]
            and guard[3][0][1:] == ["var", "certified", call("knownOrder", "common", call("interval", 0, 0, 2), 0)]
            and guard[3][1][1:3] == ["if", ["||", ["==", "certified", 1], ["==", "certified", -1]]]
            and strip(guard[3][1][3]) == [["set", "slope", "certified"]],
            "unproved multiplier sign")
    updates = [s[1:] for s in graph_statements(body) if s[1] == "set" and s[2] in ("a", "b")]
    require(projection[-1][1:3] == ["if", "slope"] and updates == strip(projection[-1][3][1:3])
            and updates == [["set", "a", select("slope")],
                            ["set", "b", select(["-", "slope"])]], "wrong orientation")
    publish = next(i for i, s in enumerate(body) if s[1] == "do" and s[2][1] == "addOrder")
    # The nonzero binary arm has no direction. It must return before
    # publication, leaving only its equality arm at this point.
    require(body[publish-4][1:] == choice_record("j", "first", "last", ["?:", "merged", 3, ["!", "diff"]])
            and body[publish-3][1:3] == ["if", ["&&", "merged", sign]]
            and body[publish-3][3][-1][1:] == ["return", call("relation", "k", 1)] and
            body[publish-2][1:] == ["var", "evidence", ["?:", sign, sign, "inclusive"]] and
            operations(body[publish-1:publish]) == [lex_exclusion()] and
            body[publish][1:] == ["do", call("addOrder", *rows, "originalLeft", "originalRight", "evidence", 0)]
            and body[publish+1][1:3] == ["if", changed] and not body[publish+1][4]
            and strip(body[publish+1][3]) == [["do", call("addOrder", *rows, "a", "b", "evidence", 0)]],
            "original and derived orders must share one path choice")
    promotion, text = [stmt for p, stmt in writes if p == "symbolic"]
    require(promotion == ["do", call("guardBasis", ["slice", "origin", "sourceRow", 1],
            ["slice", "delta", ["+", ["*", "sourceRow", 16], "axis"], 1],
            ["slice", "opaque", "sourceRow", 1], ["slice", "orderCount", 3, 1],
            ["at", "lo", "sourceRow"], ["at", "hi", "sourceRow"])],
            "promotion must preserve edge counts and equality evidence")
    require(text == ["do", call("addOrder", *rows, "lx", "ly", "derived", 1)],
            "string order must follow the checked equality consequence")
    imported = next(stmt for p, stmt in writes if p == "importBounds")
    require(imported == ["do", call("addOrder", *rows, "a", "b", "bound", 1)],
            "a contract order must refer to the original operands and use the imported quota")


def check_projection_mutations(procedures, specs, buffers):
    target = next(p for p in procedures if p["proc"] == "compareValues")
    for key, replacement in (("p", ["at", "formA", "rightForm"]),
                             ("otherCopy", ["call", "operandRow", "match", 0, 32768, "p", "q", "u", "v"]),
                             ("certified", ["call", "knownOrder", "p", "q", 0]),
                             ("a", ["call", "operandRow", "match", 1, 32768, "p", "q", "u", "v"]),
                             ("addOrder", ["at", "direction", 1])):
        copy = json.loads(json.dumps(target))
        stmt = next(s for s in graph_statements(copy["body"])
                    if (s[1] in ("var", "set") and s[2] == key)
                    or (s[1] == "do" and s[2][1] == key))
        if key == "addOrder":
            stmt[2][-2] = replacement
        else:
            stmt[3] = replacement
        changed = [copy if p is target else p for p in procedures]
        rejects(lambda: check_order_projection(changed, specs, buffers), "order operand " + key)


def check_order_borrows(procedures, specs, buffers):
    """The checked kernels see individual cells. Verify the caller's row selection."""
    queue = {"orderSeen", "orderQueue", "orderSide"}
    require(buffers.get("orderCount") == 4
            and all(buffers.get(name) == 97 for name in queue | {"orderLeft", "orderRight", "orderDir"})
            and buffers.get("lo") == buffers.get("hi") == 32768, "wrong order table capacity")
    require(specs["enqueue"]["inputs"][3][1] == [0, 95] and specs["enqueue"]["output"] == [1, 96],
            "enqueue: queue bounds disagree with the backing tables")
    sites = [("knownOrder", None, {"orderSeen"}), ("knownOrder", "enqueue", queue),
             ("knownOrder", "orderEndpoint", {"orderSide"}),
             ("refineOrder", "applyOrder", {"lo", "hi"}),
             ("refineOrder", "applyPresence", {"lo", "hi"})] + [
             ("propagateEntry", "applyOrder", {"lo", "hi"})] * 4
    for caller, stmt, callee, writes in graph_writes(procedures, specs, buffers):
        if writes & queue or callee in ("enqueue", "applyOrder", "applyPresence"):
            site = (caller, callee, writes)
            require(site in sites, f"{caller}: unexpected order writer")
            sites.remove(site)
    require(not sites, "missing order update")

    # Project onto the bindings that select rows and directions, keeping
    # their enclosing control flow. Ignore unrelated work and counters.
    def project(body, names):
        result = []
        for _, kind, *args in body:
            if kind in ("if", "while"):
                branches = [project(b, names) for b in args[1:]]
                if any(branches):
                    result.append([kind, args[0], *branches])
            elif kind in ("var", "set") and (args[0][1] if isinstance(args[0], list) else args[0]) in names:
                result.append([kind, *args])
            elif kind == "do" and args[0][1] in ("applyOrder", "applyPresence", "narrow"):
                result.append([kind, *args])
        return result

    bodies = {p["proc"]: p["body"] for p in procedures}
    count = ["at", "orderCount", 0]
    check_order_search(procedures)

    def bounds(kernel, dest, source, *args):
        return ["call", kernel, ["slice", "lo", dest, 1], ["slice", "hi", dest, 1],
                ["at", "lo", source], ["at", "hi", source], *args]

    route = ["call", "orderRoute", *(["at", "identity", k] for k in ("v", "x", "y"))]
    def lex(row):
        return ["==", ["at", "formKind", ["at", "formRow", row]], ["text", "lex"]]

    projection = ["call", "applyPresence", ["slice", "lo", "v", 1], ["slice", "hi", "v", 1],
                  ["?:", "textRoute", ["*", "textRoute", "side"], 3],
                  ["at", "lo", "opposite"], ["at", "hi", "opposite"]]
    presence = ["if", ["&&", lex("x"), lex("y")], [["do", projection]], []]
    live = [["var", "y", ["at", "orderRight", "j"]], ["var", "side", ["at", "orderDir", "j"]],
            ["var", "route", route],
            ["if", "route", [["var", "other", ["?:", ["<", "route", 0], "x", "y"]],
                             ["do", bounds("applyOrder", "v", "other", ["*", "route", "side"])]], []], presence]
    refine = [["var", "x", ["at", "orderLeft", "j"]], ["if", "x", live, []], ["set", "j", ["+", "j", 1]]]
    require(project(bodies["refineOrder"], {"v", "x", "y", "j", "side", "route", "other"}) ==
            [["var", "v", ["call", "abs", "request"]], ["var", "j", 1], ["while", ["<=", "j", count], refine]],
            "refineOrder: wrong target, peer or orientation")

    # Check the entire entry sweep, including every inverse projection,
    # with the same independent audit used by incremental native builds.
    check_propagation(procedures)


def check_order_mutations(procedures, specs, buffers):
    # Keep the original graph untouched. These cases have the correct
    # writable buffer names, but misalign one row or reverse the edge.
    cases = [
        ("knownOrder", "orderEndpoint", 2, 1),
        ("knownOrder", "enqueue", 2, ["+", "j", 1]),
        ("knownOrder", "enqueue", 4, "tail"),
        ("refineOrder", "applyOrder", 3, "y"),
        ("refineOrder", "applyOrder", 4, "v"),
        ("propagateEntry", "applyOrder", 5, "x"),
    ]
    for caller, callee, arg, wrong in cases:
        proc = next(p for p in procedures if p["proc"] == caller)
        copy = json.loads(json.dumps(proc))
        stmt = next(s for _, s, name, _ in graph_writes([copy], specs, buffers) if name == callee)
        stmt[-1][arg][2] = wrong
        changed = [copy if p is proc else p for p in procedures]
        rejects(lambda: check_order_borrows(changed, specs, buffers), f"{caller}: wrong {callee} row")
    proc = next(p for p in procedures if p["proc"] == "propagateEntry")
    copy = json.loads(json.dumps(proc))
    sign = next(s for s in graph_statements(copy["body"]) if s[1:3] == ["var", "side"])
    sign[3][2] = sign[3][3]
    changed = [copy if p is proc else p for p in procedures]
    rejects(lambda: check_order_borrows(changed, specs, buffers), "reverse edge with forward direction")
    for which, index, wrong in [("firstMove", 4, ["at", "lo", "left"]), ("secondMove", 6, "diff")]:
        copy = json.loads(json.dumps(proc))
        call = next(s[3] for s in graph_statements(copy["body"]) if s[1:3] == ["var", which])
        call[4][index] = wrong
        changed = [copy if p is proc else p for p in procedures]
        rejects(lambda: check_order_borrows(changed, specs, buffers), "wrong inverse operand or direction")
    copy = json.loads(json.dumps(proc))
    start = next(s for s in graph_statements(copy["body"]) if s[1:] == ["set", "i", ["at", "orderCount", 0]])
    start[3][1] = "facts"
    changed = [copy if p is proc else p for p in procedures]
    rejects(lambda: check_order_borrows(changed, specs, buffers), "using the fact count as the edge count")
    extra = {"proc": "other", "body": [[["orderSide"], "set", ["at", "orderSide", 1], 0]]}
    rejects(lambda: check_order_borrows([*procedures, extra], specs, buffers), "extra queue writer")
    proc = next(p for p in procedures if p["proc"] == "knownOrder")
    for kernel in ("enqueue", "mergeOrder"):
        copy = json.loads(json.dumps(proc))
        stmt = next(s for s in graph_statements(copy["body"]) if s[1] == "set" and isinstance(s[3], list) and s[3][:2] == ["call", kernel])
        args = stmt[3]
        args[args.index("side")] = "joined"
        rejects(lambda: check_order_search([copy]), f"{kernel}: prefix sign instead of strict edge")
    copy = json.loads(json.dumps(proc))
    stmt = next(s for s in graph_statements(copy["body"]) if s[1:3] == ["if", ["||", "head", "reverse"]])
    stmt[2] = "head"
    rejects(lambda: check_order_search([copy]), "order search: missing reverse charge")


def check_symbol_writes(procedures, specs, buffers):
    """A one-cell proof cannot tell which row of a global table the caller selected."""
    check_declarations(procedures)
    tables = {"fn": ("fnIndex", "fnName", "nf", "fnLine"),
              "intent": ("intentIndex", "intentName", "ns", "intentLine"),
              "buf": ("bufIndex", "bufName", "nb", "bufLine")}
    registrations = {"fn": "readDeclaration", "intent": "readDeclaration", "buf": "graphProcs"}
    symbol_rows = {name for group in tables.values() for name in group}
    writers = {"link": ("impl", "spec"), "has": ("seen",)}
    protected = {name for group in writers.values() for name in group}
    for index, names, count, lines in tables.values():
        capacity = 513 if count == "nb" else 1025
        require([buffers.get(b) for b in (index, names, count, lines)] == [65536, capacity, 1, capacity],
                f"{index}: wrong table sizes")
    require(buffers.get("impl") == buffers.get("spec") == 1025, "wrong definition table sizes")
    require(buffers.get("edge") == buffers.get("seen") == 65536, "wrong edge table sizes")
    edge_tables = {"edgeTop": 1, "edgeWindow": 4, "edgeIndex": 65536, "edge": 65536}
    require(all(buffers.get(k) == v for k, v in edge_tables.items()), "wrong dependency index sizes")

    # A fresh product clears only the row count. Starting a new operand
    # must preserve it. Only insertion may replace a name or its power.
    factors = {"factorState", "atoms", "exponent"}
    factor_writers = [(p, None, {"factorState"}) for p in ("unitPair", "dimension")]
    factor_writers.extend(("parseFactors", name, {"factorState"})
                          for name in ("beginFactor", "scanFactor", "beginFactor"))
    factor_writers.append(("parseFactors", "insertFactor", factors))

    exclusions = {"orderedUse": 1025, "disjointCount": 1, "disjointLeft": 32, "disjointRight": 32}
    require(all(buffers.get(k) == v for k, v in exclusions.items()), "wrong exclusion table sizes")
    pair = {"disjointCount", "disjointLeft", "disjointRight"}
    exclusions_by_site = {("checkPath", "resetPath"): {"disjointCount"},
                          ("compareReads", "recordDistinct"): pair, ("compareValues", "recordDistinct"): pair,
                          ("bindFlow", "beginBinding"): {"orderedUse"},
                          ("bindName", "beginExpression"): {"orderedUse"}, ("bindName", None): {"orderedUse"}}
    # Only publication may replace a local descriptor. Count all writers,
    # including both save/restore calls and both raw write-root updates.
    flow_tables = {"scopeAt": 16384, "flowScope": 1, "accessState": 64, "declSlot": 64,
                   "writeRoot": 1, "memOffset": 16384, "cellsUsed": 1025}
    require(all(buffers.get(k) == v for k, v in flow_tables.items()), "wrong local binding table sizes")
    publication = ("bindFlow", "placeLocal", {"accessState", "cellsUsed", "declSlot", "memOffset"})
    flow_writers = [publication, ("resolve", None, {"declSlot"}),
                    ("bindFlow", "beginBinding", {"orderedUse", "flowScope", "scopeAt"}),
                    ("bindFlow", "transition", {"slot", "target", "accessState"}),
                    ("bindFlow", "localGate", {"writeRoot"}), ("bindFlow", None, {"writeRoot"}),
                    ("bindBranches", "mergeAccess", {"accessState"}),
                    *[("bindBranches", "saveAccess", {"accessState", "entryState"})] * 2,
                    ("checkBlock", "writeGate", {"writeRoot"}), ("checkBlock", None, {"writeRoot"})]
    replay_tables = {"facts": 3, "choiceKind": 33, "direction": 33, "choiceInfo": 99, "activeCall": 1}
    require(all(buffers.get(k) == v for k, v in replay_tables.items()), "wrong replay table sizes")
    require(buffers.get("statementAfter") == 16384 and buffers.get("stepId") == 1025,
            "wrong statement table sizes")
    history = {"stores": 32768, "regionHistory": 8192, "regionCount": 3, "remainingWrites": 9,
               "loanCount": 1, "loopKind": 16384, "updateHead": 8}
    require(all(buffers.get(k) == v for k, v in history.items()), "wrong history table sizes")
    history_writers = {("checkStore", "recordWrite"): {"remainingWrites", "lastStore", "stores", "regionCount"},
                       ("havocBlock", "maskRegion"): {"regionCount", "lastStore", "regionHistory"}}
    cursors = {("checkStore", "recordWrite"), ("proveLoop", "storeRow"),
               ("checkPath", "resetPath"), ("havocBlock", "maskRegion")}
    loan_writers = {("bindFlow", "requireWrite"), ("bindWriteCall", "outputAccess"),
                    ("bindBranches", None)}
    link_writers = {("resolve", "markStatement"), ("bindFlow", "planFlow")}
    cursor_writers = {("nextRoot", "initBody"): {"stepId"},
                      ("nextRoot", "publishPure"): {"stepId", "env"}, ("stepFlow", None): {"stepId"}}
    replay_writers = {("compareValues", "recordChoice"), ("compareReads", "recordChoice"),
                      ("importBounds", "recordChoice"), ("checkBox", "advance")}
    domain_writers = {("verifyOne", "beginProof"): {"proofStart", "activeWidth", "witness"},
                      ("verifyOne", "loadDomain"): {"low", "high"}, ("verifyOne", "firstBox"): {"high"},
                      ("verifyOne", "secondBox"): {"low", "high"}, ("checkPath", None): {"witness"},
                      ("checkPath", "storeRow"): {"paths"}, ("reuseProof", "restoreProof"): {
                          "paths", "steps", "proofHits", "interfaceMatch"}}
    call_writers = {(owner, "traceCall"): {"traceBits", "traceCalls"} for owner in ("traceExpr", "summarize")}
    clears = {"traceBits", "traceCalls"}
    binding_writers = [
        ("localGraph", "startTrace", {"traceRows", "traceSite", "tracePrinted"}),
        ("traceBindings", "traceDeclare", {"traceRows", "traceVar"}),
        ("traceBindings", "traceDeclare", {"traceRows", "traceGlobal"}),
        ("traceBlock", "traceSlot", {"traceSlots"}),
        *[("traceBindings", "traceDeclare", {"traceRows", "traceSlots"})] * 2]
    reference_writers = {"traceExpr": 1}
    reference_clears = {("traceEmit", "traceRefs"), ("traceDictionary", "traceMode")}
    node_writers = {("readFn", "node"), ("graphFn", None)}
    parameter_writers = 0
    effect_writers = {("bindBuffers", "edgeMode"): ("mergeUse", "idx"),
                      ("checkProcExpr", "edgeMode"): ("mergeUse", "idx"),
                      ("checkProcExpr", "boundaryUse"): ("mergeUse", "g"),
                      ("effectRecord", "listedMode"): ("mergeUse", "b"),
                      ("summarize", "listedMode"): ("mergeUse", "b"),
                      ("showEffects", "listedMode"): ("reportMember", ["?:", ["<", "section", 2], "j", 0])}
    schedule = {"state", "visitParent", "scheduled", "schedule", "cellsUsed", "peakCells"}
    schedule_writers = [
        ("sortFn", "startVisit", {"state", "visitParent"}),
        ("sortFn", "startVisit", {"state", "visitParent"}),
        ("sortFn", "advanceVisit", {"state"}),
        ("sortFn", "finishVisit", schedule - {"cellsUsed"}),
        ("sortFn", None, {"peakCells"}),
        publication]
    # Count sites, since an additional write need not change a set of effects.
    sites = {}
    for caller, stmt, callee, writes in graph_writes(procedures, specs, buffers):
        if writes & factors:
            site = caller, callee, writes
            require(site in factor_writers, f"{caller}: unexpected unit factor writer")
            factor_writers.remove(site)
            if callee is None:
                require(stmt[1:] == ["set", ["at", "factorState", 0], 0], f"{caller}: wrong factor reset")
        if writes & flow_tables.keys():
            site = caller, callee, writes
            require(site in flow_writers, f"{caller}: unexpected local binding write")
            flow_writers.remove(site)
        if writes & schedule:
            site = caller, callee, writes
            require(site in schedule_writers, f"{caller}: unexpected schedule or frame peak write")
            schedule_writers.remove(site)
        if writes & {"traceRows", "traceVar", "traceGlobal", "traceSlots"}:
            site = caller, callee, writes
            require(site in binding_writers, f"{caller}: unexpected declaration writer")
            binding_writers.remove(site)
        if writes & {"traceMode", "traceRefs"}:
            if (caller, callee) in (("traceEmit", None), ("traceDictionary", "takeAccess")):
                resets = {(caller, name) for name in writes}
                require(len(writes) == 1 and resets <= reference_clears, "extra binding reset")
                reference_clears -= resets
            else:
                require(callee == "traceRef" and writes == {"traceMode", "traceRefs"}
                        and reference_writers.get(caller, 0) > 0, "unexpected binding writer")
                reference_writers[caller] -= 1
        if writes & {"traceBits", "traceCalls"}:
            if caller == "traceEmit" and callee is None:
                require(len(writes) == 1 and writes <= clears, "extra call list reset")
                clears -= writes
            else:
                require(call_writers.pop((caller, callee), None) == writes, "unexpected call list writer")
        # WriteTarget searches eight cells. A declaration is the only writer,
        # so the unused suffix stays zero and cannot match a positive name.
        if "parameter" in writes:
            require(caller == "readParams" and callee is None and
                    stmt[1:] == ["set", ["at", "parameter", "p"], ["call", "readWord", -2]], "wrong parameter writer")
            parameter_writers += 1
        if writes & {"nodeCount", "nodeLine"}:
            require((caller, callee) in node_writers, caller + ": unexpected node allocation")
            node_writers.remove((caller, callee))
            if callee is None:
                require(stmt[1:] == ["set", ["at", "nodeCount", "f"], 1], "wrong procedure node count")
            else:
                require(writes == {"nodeCount", "nodeLine"}, "incomplete node reservation")
        if writes & {"edgeMode", "listedMode", "boundaryUse"}:
            require(len(writes) == 1, f"{caller}: combined effect write")
            table, = writes
            expected = effect_writers.pop((caller, table), None)
            require(expected and callee == expected[0] and
                    stmt[-1][:2] == ["call", callee] and
                    stmt[-1][3 if callee == "reportMember" else 2] == ["slice", table, expected[1], 1],
                    f"{caller}: unexpected effect writer")
        if writes & {"stores", "regionHistory"} or callee in ("recordWrite", "maskRegion"):
            require(history_writers.pop((caller, callee), None) == writes,
                    f"{caller}: unexpected write history targets")
        if "regionCount" in writes:
            require((caller, callee) in cursors, f"{caller}: unexpected history reservation")
            cursors.remove((caller, callee))
        if writes & {"loanCount", "loopKind"}:
            expected = {"loanCount"} if callee else {"loopKind"}
            require((caller, callee) in loan_writers and writes == expected, f"{caller}: unexpected loop write")
            loan_writers.remove((caller, callee))
        if "statementAfter" in writes:
            require((caller, callee) in link_writers and writes == {"statementAfter"},
                    f"{caller}: unexpected flow link write")
            link_writers.remove((caller, callee))
        if "stepId" in writes:
            require(cursor_writers.pop((caller, callee), None) == writes,
                    f"{caller}: unexpected cursor update")
            if callee is None:
                require(stmt[2] == ["at", "stepId", "f"], f"{caller}: wrong active cursor")
        if writes & exclusions.keys():
            require(exclusions_by_site.pop((caller, callee), None) == writes & exclusions.keys(),
                    caller + ": unexpected exclusion target")
        if writes & replay_tables.keys():
            if callee is None:
                require(caller == "symbolicCall" and writes == {"activeCall"}, "unexpected direct replay write")
            else:
                expected = {"facts", "direction"}
                if callee == "recordChoice":
                    expected.update({"choiceKind", "choiceInfo"})
                require((caller, callee) in replay_writers and writes == expected,
                        f"{caller}: wrong replay write targets")
                replay_writers.remove((caller, callee))
        if writes & {"proofStart", "low", "high", "witness", "paths"}:
            require(domain_writers.pop((caller, callee), None) == writes, f"{caller}: unexpected proof domain write")
        if "steps" in writes:
            require(callee == "chargeSteps" or (caller, callee) == ("reuseProof", "restoreProof") or
                    ((caller, callee) == ("snapshotCell", "probeRead") and writes == {"steps"}) or
                    ((caller, callee) == ("storedCell", "walkStep") and writes == {"steps"}) or
                    ((caller, callee) == ("invoke", "enterNode") and writes == {"parentEdge", "steps"}) or
                    (caller == "runPure" and stmt[1:] == ["set", ["at", "steps", 0], 0]),
                    f"{caller}: unchecked step counter write")
        if "activeWidth" in writes and caller != "verifyOne":
            require(caller == "symbolicCall" and callee is None, f"{caller}: unexpected arithmetic width write")
        # check_edge_index checks the complete bodies of both writers.
        if writes & edge_tables.keys():
            require(caller in ("has", "edges"), f"{caller}: unexpected dependency index writer")
        if writes & symbol_rows or callee == "registerSymbol":
            namespace = next((key for key, columns in tables.items() if writes == set(columns)), None)
            require(callee == "registerSymbol" and registrations.pop(namespace, None) == caller,
                    f"{caller}: unexpected symbol table writer")
        if writes & protected or callee in ("linkDefinition", "recordDependency"):
            require(caller in writers and stmt[1] == "var" and caller not in sites
                    and writes == set(writers[caller]),
                    f"{caller}: unexpected symbol table writer")
            sites[caller] = stmt
    require(not exclusions_by_site, "missing exclusion target")
    require(not factor_writers, "missing unit factor write")
    require(not flow_writers, "missing local binding write")
    require(not cursors and not loan_writers, "missing cursor or loop summary update")
    require(not domain_writers, "missing proof domain write")
    require(not binding_writers, "missing binding declaration or slot")
    require(not any(reference_writers.values()) and not reference_clears, "missing binding update or cleanup")
    require(not call_writers and not clears, "missing call list publication or cleanup")
    require(parameter_writers == 1, "missing or repeated parameter writer")
    require(not node_writers, "missing node allocation")
    require(not effect_writers, "missing effect update")
    require(not schedule_writers, "missing schedule or peak update")
    require(not history_writers, "missing write history update")
    require(not replay_writers, "missing replay update")
    require(not link_writers and not cursor_writers, "missing flow update")
    require(not registrations and sites.keys() == writers.keys(), "missing or extra symbol table writer")

    definitions = {p["proc"]: p for p in procedures}
    for caller, stmt in sites.items():
        body = definitions[caller]["body"]
        _, _, success, call = stmt
        error_code = ["text", "duplicate"]
        if caller == "has":
            # The name checked against the declaration and the updated
            # marker must come from the same position in the same list.
            base, name, loc, target, owner = definitions[caller]["args"]
            require(len(call) == 8 and call[2][:2] == ["slice", "seen"]
                    and translation.identifier(call[2][2]), "wrong marker slice")
            slot = call[2][2]
            origins = {slot: ["call", "indexedEdge", ["at", "edgeIndex", name], owner, base, "edgeWindow", "d", "stop"]}
            expected = ["call", "recordDependency", ["slice", "seen", slot, 1],
                        ["at", "edge", slot], name, target, slot, base]
            error_code = ["call", "edgeFault", success]
        else:  # link
            require(len(body) >= 2 and len(call) == 8, "link must pair each function with its intent")
            fn, spec = call[4:6]
            require(translation.identifier(fn) and translation.identifier(spec) and fn != spec,
                    "link requires distinct function and intent indices")
            requested = ["at", "contract", fn]
            require(body[0][1:] == ["var", fn, 1]
                    and body[1][1:3] == ["while", ["<=", fn, ["at", "nf", 0]]], "wrong link range")
            body = body[1][3]
            require(body and body[-1][1:] == ["set", fn, ["+", fn, 1]]
                    and not any(s[1] == "return" or s[1:3] == ["set", fn] for s in graph_statements(body[:-1])),
                    "skipped function in link")
            expected = ["call", "linkDefinition", ["slice", "impl", spec, 1],
                        ["slice", "spec", fn, 1], fn, spec, requested, ["at", "intentName", spec]]
            origins = {spec: ["at", "intentIndex", requested]}
        require(call == expected and stmt in body, f"{caller}: wrong symbol table cells")
        pos = body.index(stmt)
        before = body[:pos]
        bindings = {s[2]: s[3] for s in before if s[1] == "var"}
        # The two scan cursors may advance before selecting the row.
        # check_edge_index pins their complete loops and both initial values.
        cursors = ("d", "stop") if caller == "has" else ()
        require(all(bindings.get(k) == v for k, v in origins.items())
                and not any(s[1] == "return" or (s[1] == "set" and isinstance(s[2], str) and s[2] not in cursors)
                            for s in graph_statements(before)), f"{caller}: wrong symbol row source")
        if caller == "has":
            diagnostic = ["call", "issue", loc, error_code, ["?:", name, name, ["at", "edge", slot]]]
            require(pos + 2 == len(body) and body[-1][1:] == [
                "return", ["?:", ["<", success, 0], diagnostic, success]],
                "has: unchecked dependency result")
            continue
        require(pos + 1 < len(body) and body[pos + 1][1:3] == ["if", ["!", success]]
                and any(s[1] == "do" and s[2][:2] == ["call", "issue"]
                        and s[2][3] == error_code for s in body[pos + 1][3]),
                f"{caller}: unchecked {error_code}")


def check(source, graph, effects):
    header, text = source.split('#include "cl_runtime.h"\n', 1)
    require(header.startswith("/*") and header.index("*/") == len(header.strip())-2, "unexpected seed preamble")
    text_macros = "#define cl_text_different strcmp\n#define cl_text_length strlen\n"
    text_macros += join_source(next(f for f in graph["functions"] if f["fn"] == "emitJoin"), False)
    text_macros += span_source(next(f for f in graph["functions"] if f["fn"] == "emitSpan"))
    require(text.startswith(text_macros), "unexpected string comparison, length or join helper")
    ast = c_parser.CParser().parse("typedef long long V;\n" + text[len(text_macros):], filename="seed.c")
    buffers = declarations(ast.ext[1:], graph["procedures"])
    require(len(buffers) == len(graph["buffers"]) and buffers == dict(graph["buffers"]),
            "C buffers differ from declarations")
    require(len(buffers) == len(effects["buffers"]) and buffers == dict(effects["buffers"]),
            "C buffers differ from effects")
    for name in ("op", "val", "loc", "count", "height", "slot", "target", "evalValue", "parentEdge", "writeSite"):
        require(buffers.get(name) == 131072, name + ": incomplete expression storage")
    require(buffers.get("child") == 8 * 131072, "incomplete operand storage")
    for name in ("termOp", "termA", "termB", "termValue"):
        require(buffers.get(name) == 96, name + ": wrong arithmetic table capacity")
    require(buffers.get("axisWidth") == buffers.get("axisOffset") == 16, "wrong coordinate table size")
    specs, access = tables(graph, effects)
    check_exemptions(graph)
    check_symbol_writes(graph["procedures"], specs, buffers)
    check_dispatch_tables(graph)
    check_exclusion_contracts(graph["functions"])
    check_literal_layout(graph["procedures"])
    check_cursor_contracts(graph["functions"])
    check_registration(graph["functions"])
    check_format_contracts(graph["functions"])
    check_format_output(graph["procedures"])
    check_unit_contracts(graph["functions"])
    check_unit_storage(graph["procedures"], buffers)
    check_token_storage(graph["procedures"], buffers)
    check_coefficient(graph["procedures"])
    check_definition_storage(buffers)
    check_frame_access(graph["procedures"])
    check_argument_layout(graph["procedures"], graph["functions"])
    check_choice_rules(graph["functions"])
    check_contract_import(graph["procedures"])
    check_trace_storage(graph["procedures"], graph["functions"])
    check_expression_storage(graph["procedures"], buffers)
    check_value_arguments(graph["procedures"])
    check_interval_rules(graph["functions"])
    check_reconstruction_rules(graph["functions"])
    check_interval_calls(graph["procedures"])
    check_shift_contract(graph["functions"])
    check_term_evidence(graph["procedures"])
    check_product_evidence(graph["procedures"], graph["functions"])
    check_edge_index(graph["procedures"])
    check_partition_rules(graph["functions"])
    check_range_flow(graph["procedures"])
    check_range_rules(graph["functions"])
    check_entry_contracts(graph["functions"])
    check_entry_witness(graph["procedures"])
    check_step_meter(graph["procedures"])
    check_lookup_rules(graph["functions"])
    check_peak_rules(graph["functions"])
    check_integer_rules(graph["functions"])
    check_definition_rules(graph["functions"])
    check_snapshot_lookup(graph["procedures"])
    check_equation_projection(graph["procedures"])
    check_write_rules(graph["functions"])
    check_write_history(graph["procedures"])
    check_windows(graph["procedures"])
    check_window_rules(graph["functions"])
    check_order_borrows(graph["procedures"], specs, buffers)
    check_symbolic_rows(graph["procedures"], specs, buffers)
    check_copy_sources(graph["procedures"])
    check_order_projection(graph["procedures"], specs, buffers)
    globals_ = [*specs, *buffers, *BUILTINS, *(p["proc"] for p in graph["procedures"])]
    reserved = set(globals_)
    require(len(reserved) == len(globals_), "duplicate global or builtin")
    arities = {**BUILTINS, **{p["proc"]: len(p["args"]) for p in graph["procedures"]}}
    functions = [n for n in ast.ext if isinstance(n, c.FuncDef)]
    definitions = {n.decl.name: n for n in functions}
    require(len(definitions) == len(functions), "duplicate C function")
    main = definitions.pop("main")
    entry(main)
    check_core(specs, access, definitions)
    bodies = {name: func.body for name, func in definitions.items()}
    peaks = {}
    total = 0
    # Callees must precede callers in C. Graph order is immaterial.
    # Determine both sets from the raw syntax, independently of the
    # compiler's slot and boundaryUse tables. Only the outer producer
    # writes directly. Any calls in its arguments still return a value.
    ordinary, writers = set(), set()

    def collect(expressions):
        for node in expressions:
            if isinstance(node, list):
                if node[0] == "call" and node[1] in specs:
                    ordinary.add(node[1])
                collect(node[1:])

    for proc in graph["procedures"]:
        for stmt in graph_statements(proc["body"]):
            if stmt[1] == "stream":
                producer = stmt[2][2]
                writers.add(producer[1])
                collect(producer[2:])
            else:
                collect(stmt[2:3] if stmt[1] in ("if", "while") else stmt[2:])
    for name in writers:
        wrapper = "w_" + name
        require(wrapper in bodies and name in specs, f"{name}: missing direct writer")
        translation.boundary(definitions[wrapper], specs[name], stream=True)
        bodies.pop(wrapper)
    for name in (symbol[2:] for symbol in definitions if symbol.startswith("f_")):
        f = specs[name]
        total += compare_checked(definitions["f_" + name], f, specs, access.pop(name), peaks, reserved)
        bodies.pop("f_" + name)
        require(("z_" + name in bodies) == (name in ordinary), f"{name}: wrong boundary presence")
        if name not in ordinary:
            continue
        translation.boundary(definitions["z_" + name], f)
        boundary = bodies.pop("z_" + name)
        require({x for x in refs(boundary) if x.startswith(("z_", "f_", "b_"))} == {"f_" + name},
                f"{name}: unexpected boundary call")
    for proc in graph["procedures"]:
        name = proc["proc"]
        require(len(set(proc["args"])) == len(proc["args"]) and reserved.isdisjoint(proc["args"]),
                f"{name}: duplicate or shadowed parameter")
        translation.signature(definitions["z_" + name], ["v_" + v for v in proc["args"]], "V")
        body = bodies.pop("z_" + name)
        require(proc["unverified"] is True, f"{name}: missing exemption")
        symbols = refs(body)
        used = raw_symbols(symbols, ("z_", "b_"))
        require(len(used) == len(proc["uses"]) and used == set(proc["uses"]),
                f"{name}: C reads or calls {used} vs {proc['uses']}")
        mapped = BufferAccess(specs, buffers, arities)
        mapped.visit(body)
        effect = access.pop(name)
        require(effect["unverified"] and effect["args"] == proc["args"], f"{name}: invalid exemption")
        calls = raw_symbols(symbols, ("z_",))
        for key, actual in (("reads", mapped.reads), ("writes", mapped.writes), ("calls", calls)):
            require(len(actual) == len(effect[key]) and actual == set(effect[key]),
                    f"{name}: C {key} differ from declaration")
        total += compare_raw(body, proc["body"], specs, buffers, proc["args"], reserved)
    require(not access, f"extra effects {list(access)}")
    require(not bodies, f"unexpected C functions {list(bodies)}")
    if len(sys.argv)==2:
        # Corrupt lowering without changing any source dependency. These
        # mutations must be rejected by the expression-level checks.
        check_storage()
        check_erasure()
        check_i64()
        check_dataflow_strings()
        check_operator_pairs()
        check_dispatch_mutations(graph)
        check_exemption_changes()
        # Keep the same aggregate count while moving a waiver or a statement.
        first, second, *others = graph["procedures"]
        for procs in ([dict(first, proc="anotherWaiver"), second, *others],
                      [dict(first, body=first["body"] + second["body"][:1]),
                       dict(second, body=second["body"][1:]), *others],
                      [second, *others], [dict(first, body=first["body"][1:]), second, *others]):
            rejects(lambda: check_exemptions(dict(graph, procedures=procs)), "changed exemption limits")
        # Statement count and waiver names are unchanged in both cases.
        changed = dict(first, uses=[*first["uses"], "anotherEdge"])
        rejects(lambda: check_exemptions(dict(graph, procedures=[changed, second, *others])), "extra dependency slot")
        changed = json.loads(json.dumps(first))
        value = next(s for s in graph_statements(changed["body"]) if s[1] == "return")
        value[2] = ["+", value[2], 0]
        rejects(lambda: check_exemptions(dict(graph, procedures=[changed, second, *others])), "extra expression")
        # Changing owners can leave both aggregate totals unchanged.
        left = dict(first, uses=first["uses"][1:])
        right = dict(second, uses=second["uses"] + first["uses"][:1])
        rejects(lambda: check_exemptions(dict(graph, procedures=[left, right, *others])), "moved dependency slot")
        left, right = json.loads(json.dumps([first, second]))
        a, b = (next(s for s in graph_statements(p["body"]) if s[1] == "return") for p in (left, right))
        a[2], b[2] = b[2], a[2]
        require(exemption_size(left) != exemption_size(first), "need different-sized return expressions")
        rejects(lambda: check_exemptions(dict(graph, procedures=[left, right, *others])), "moved expression")
        head, *rest = graph["functions"]
        for changed in (dict(head, unverified=True), dict(head, allows=[])):
            rejects(lambda: check_exemptions(dict(graph, functions=[changed, *rest])), "weakened strict definition")
        for name, field in (("nextToken", "ensures"), ("setToken", "updates"), ("setToken", "ensures"),
                            ("pop", "inputs"), ("pop", "updates"), ("pop", "ensures"), ("pop", "uses"),
                            ("typeToken", "ensures"), ("sourceSection", "ensures"), ("peek", "ensures"), ("row", "ensures"), ("node", "updates"), ("node", "ensures"),
                            ("alpha", "ensures"), ("digit", "ensures"), ("wordByte", "uses"),
                            ("nameStep", "ensures"), ("nameStep", "inputs"), ("nameStep", "uses"),
                            ("wordMode", "inputs"), ("wordMode", "ensures"), ("wordError", "ensures"),
                            ("sourceAction", "inputs"), ("sourceAction", "ensures"),
                            ("actionError", "inputs"), ("actionError", "ensures"),
                            ("documentMode", "ensures"), ("scanKind", "ensures"),
                            ("symbolWidth", "inputs"), ("symbolWidth", "ensures"),
                            ("literalWidth", "inputs"), ("literalWidth", "ensures"),
                            ("accessRow", "ensures"), ("saveAccess", "inputs"), ("saveAccess", "requires"),
                            ("saveAccess", "updates"), ("saveAccess", "ensures"), ("mergeAccess", "inputs"),
                            ("mergeAccess", "requires"), ("mergeAccess", "updates"),
                            ("mergeAccess", "ensures"), ("changeAccess", "inputs"), ("changeAccess", "updates"),
                            ("changeAccess", "ensures"), ("transition", "uses"), ("transition", "inputs"),
                            ("transition", "output"), ("transition", "updates"), ("transition", "ensures"),
                            ("bindingFault", "inputs"), ("bindingFault", "ensures"),
                            ("beginExpression", "inputs"), ("beginExpression", "requires"),
                            ("beginExpression", "updates"), ("beginExpression", "ensures"),
                            ("viewFault", "inputs"), ("viewFault", "ensures"),
                            ("loanFault", "inputs"), ("loanFault", "ensures"),
                            ("resolveExtent", "requires"), ("resolveExtent", "ensures"), ("resolveExtent", "updates"),
                            ("localGate", "updates"), ("localGate", "ensures"), ("localInitializer", "ensures"),
                            ("placeLocal", "requires"), ("placeLocal", "updates"), ("placeLocal", "ensures"),
                            ("mentionsResult", "requires"), ("mentionsResult", "ensures"),
                            ("beginBinding", "inputs"), ("beginBinding", "updates"), ("beginBinding", "ensures"),
                            ("writeContext", "inputs"), ("writeContext", "ensures"),
                            ("writeGate", "inputs"), ("writeGate", "updates"), ("writeGate", "ensures"),
                            ("publishLocal", "uses"), ("publishLocal", "inputs"), ("publishLocal", "updates"),
                            ("publishLocal", "ensures"), ("requireWrite", "inputs"), ("requireWrite", "requires"),
                            ("requireWrite", "updates"), ("requireWrite", "ensures"),
                            ("setExtent", "inputs"), ("setExtent", "updates"), ("setExtent", "ensures"),
                            ("prepareLocal", "inputs"), ("prepareLocal", "updates"), ("prepareLocal", "ensures"),
                            ("operatorClass", "uses"), ("operatorClass", "ensures"), ("prec", "ensures"),
                            ("operandFloor", "inputs"), ("operandFloor", "requires"), ("operandFloor", "ensures"),
                            ("graphTag", "inputs"), ("graphTag", "ensures"), ("graphTag", "uses"),
                            ("saveDirect", "requires"), ("saveDirect", "updates"), ("saveDirect", "ensures"),
                            ("readyTag", "requires"), ("readyTag", "uses"), ("readyTag", "ensures"),
                            ("attachOperand", "requires"), ("attachOperand", "updates"), ("attachOperand", "ensures"),
                            ("operandShape", "inputs"), ("operandShape", "ensures"), ("operatorType", "ensures"),
                            ("operatorType", "uses"), ("referenceScope", "ensures"), ("retSlot", "ensures"),
                            ("referenceMark", "ensures"), ("referenceView", "ensures"), ("markResult", "ensures"),
                            ("scanEdge", "requires"), ("scanEdge", "ensures"), ("edgeStart", "requires"),
                            ("edgeStart", "ensures"), ("finishEdges", "requires"),
                            ("finishEdges", "updates"), ("finishEdges", "ensures"), ("recordDependency", "requires"),
                            ("recordDependency", "updates"),
                            ("recordDependency", "ensures"), ("indexEdge", "inputs"), ("indexEdge", "ensures"),
                            ("indexEdge", "updates"), ("declareEdge", "updates"), ("declareEdge", "requires"),
                            ("indexedEdge", "ensures"), ("indexedEdge", "updates"), ("indexedEdge", "requires"),
                            ("edgeFault", "ensures"),
                            ("parameterRow", "output"), ("formalPosition", "requires"), ("formalPosition", "ensures"),
                            ("viewSlot", "uses"), ("traceSiteId", "requires"),
                            ("loanShift", "updates"), ("loanShift", "ensures"), ("loanGuard", "ensures"),
                            ("relativeGuard", "ensures"), ("appendGuard", "ensures"), ("knownAlias", "inputs"),
                            ("knownAlias", "ensures"), ("elementAt", "requires"), ("elementAt", "ensures"),
                            ("publishGuards", "updates"), ("publishGuards", "requires"), ("viewStarts", "uses"),
                            ("literalOffset", "inputs"), ("memberLength", "ensures"), ("memberLength", "inputs"),
                            ("memberStep", "ensures"), ("memberStep", "output")):
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_cursor_contracts(changed), name + ": missing cursor condition")
        for name, field in (("guardKind", "ensures"), ("guardKind", "uses"),
                            ("containsRow", "ensures"), ("containsRow", "inputs"),
                            ("commonExtreme", "ensures"), ("commonExtreme", "inputs"),
                            ("opposingBound", "ensures"), ("orderAnswer", "uses"),
                            ("demandLeft", "ensures"), ("demandLeft", "uses"),
                            ("demandEnd", "ensures"), ("demandEnd", "inputs"),
                            ("guardChild", "ensures"), ("guardChild", "requires"),
                            ("traceOperand", "ensures"), ("traceOperand", "requires"),
                            ("guardBranch", "ensures"), ("guardBranch", "uses"),
                            ("guardInput", "ensures"), ("guardInput", "inputs"),
                            ("squareSide", "ensures"), ("squareSide", "inputs"),
                            ("guardTruth", "ensures"), ("zeroPredicate", "ensures"),
                            ("guardExcludesZero", "ensures"), ("excludesZero", "ensures"),
                            ("relation", "ensures"), ("orderSign", "ensures"), ("comparisonCode", "requires"),
                            ("decideRelation", "requires"), ("decideRelation", "ensures"), ("orderAnswer", "ensures"),
                            ("cancellation", "ensures"), ("exchangeable", "ensures"),
                            ("mergeSigns", "ensures"), ("recordDistinct", "updates"),
                            ("nextPairProbe", "inputs"), ("nextPairProbe", "ensures"),
                            ("pairTarget", "requires"), ("pairTarget", "ensures"), ("pairTarget", "output"),
                            ("samePair", "ensures"), ("excludePoint", "updates"), ("excludePoint", "requires")):
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_exclusion_contracts(changed), name + ": missing exclusion condition")

        def mutate_body(name, needle, replacement):
            # Share unrelated definitions without changing the original graph.
            owner = next(p for p in graph["procedures"] if p["proc"] == name)
            encoded = json.dumps(owner["body"])
            require(encoded.count(json.dumps(needle)) == 1, name + ": stale mutation")
            altered = dict(owner, body=json.loads(encoded.replace(json.dumps(needle), json.dumps(replacement))))
            return [altered if p is owner else p for p in graph["procedures"]]

        for name, needle, replacement in [
            ("readCell", ["==", ["call", "len", "sourceId"], ["call", "textBytes", ["at", "lo", "text"]]], 1),
            ("readCell", ["call", "arithmeticTerm", 0, ["text", "#"], "tailRow", "tailRow"],
                         ["call", "arithmeticTerm", 0, ["text", "#"], "front", "front"]),
            ("readCell", ["call", "proveWindow", "e", "frame"], ["call", "proveWindow", "e", 0]),
            ("symbolic", ["call", "readCell", "e", "frame", 0, 0], ["call", "readCell", "e", 0, 0, 0]),
            ("readCell", ["at", "formA", ["at", "formB", "first"]], 0),
            ("readCell", ["at", "formB", ["at", "formB", "last"]], 0),
            ("readCell", ["at", "formA", "first"], ["at", "formA", "last"]),
            ("readCell", ["call", "sameTermOperand", "end", "cutRow", 0], 1),
            ("readCell", ["call", "sameTermOperand", "pos", "baseRow", 0], 1),
            ("readCell", ["call", "sameTermOperand", "end", "limitRow", 0], 1),
            ("readCell", ["call", "add", "baseRow", "cutRow", 0, "at"], "cutRow"),
            ("readCell", ["?:", ["<", "route", 0], "front", ["at", "formB", "source"]], "front"),
            ("readCell", ["==", "route", 1], [">=", "route", 1]),
            ("readCell", [["cutRow"], "set", "limitRow", "cutRow"], [["width"], "set", "limitRow", "width"]),
            ("readCell", ["at", "formRow", "partRow"], ["at", "formRow", "text"]),
            ("readCell", ["call", "rejoinParts", ["text", "-"], "pos", "joinCut", "at", 0], "pos"),
            ("readCell", ["call", "rejoinParts", ["text", "-"], "end", "joinCut", "at", 0], "end"),
            ("readCell", ["call", "knownOrder", "endAt", "tailSize", 0], -2),
            ("readCell", ["call", "knownOrder", "beginAt", "endAt", 0], 0),
            ("readCell", ["call", "knownOrder", "pos", "joinCut", 0], 0),
            ("readCell", [["joinCut"], "set", "width", "joinCut"], [["width"], "set", "width", "width"]),
            ("readCell", ["at", "formB", ["at", "formRow", "whole"]], ["at", "formA", ["at", "formRow", "whole"]]),
            ("readCell", ["call", "copyVal", "piece", 0], ["call", "copyVal", "whole", 0]),
            ("readCell", ["call", "arithmeticTerm", "outerRow", ["text", "span"], "whole", "outerPair"],
                         ["call", "arithmeticTerm", "outerRow", ["text", "span"], "whole", "ends"]),
            ("readCell", [["identity", "text"], "set", "text", ["at", "identity", "text"]], [["text"], "set", "text", "text"]),
            ("readCell", ["call", "copyVal", "partRow", 0], ["call", "copyVal", "owner", 0]),
            ("readCell", ["call", "viewOffset", "binding"], 0),
            ("readCell", [["inRange", "pos"], "var", "safe", ["call", "inRange", "pos", 0, 4096]],
                         [["inRange", "pos"], "var", "safe", ["call", "inRange", "pos", -1, 4096]]),
            ("readCell", ["!", ["call", "inRange", "pos", 0, 4096]], 0),
            ("readCell", ["call", "inRange", "end", 0, 4096], 1),
            ("readCell", ["call", "add", "end", "width", -1, "at"], ["call", "add", "width", "end", -1, "at"]),
            ("readCell", ["call", "add", ["at", "formA", ["at", "formB", ["at", "formRow", "text"]]],
                          "pos", 0, "at"], ["call", "add", "pos", "pos", -1, "at"]),
            ("readCell", ["at", "formA", ["at", "formB", ["at", "formRow", "text"]]], 0),
            ("readCell", ["call", "arithmeticTerm", "resultRow", ["text", "span"], "text", "ends"], "text"),
            ("readCell", ["call", "knownOrder", "pos", "splitAt", 0], ["call", "knownOrder", "splitAt", "pos", 0]),
            ("readCell", ["call", "add", "pos", "splitAt", -1, "at"], ["call", "add", "pos", "splitAt", 1, "at"]),
            ("readCell", ["call", "sameTermOperand", "pos", "width", 1],
                         ["call", "sameTermOperand", "pos", "width", 0]),
            ("readCell", ["<", ["at", "hi", "pos"], ["at", "lo", "width"]],
                         ["<=", ["at", "hi", "pos"], ["at", "lo", "width"]]),
            ("readCell", [">", ["at", "lo", ["at", "formB", "root"]], 0], 1),
            ("readCell", ["call", "viewOwner", "binding"], ["at", "target", "e"]),
            ("readCell", ["at", "lastStore", "d"], ["at", "lastStore", 0]),
            ("readCell", ["call", "add", ["call", "viewOffset", "binding"], "x", 0, "at"],
                         ["call", "add", ["call", "viewOffset", "binding"], "x", 1, "at"]),
            ("readCell", ["call", "narrow", ["slice", "lo", "x", 1], ["slice", "hi", "x", 1], 0, 1048575],
                         ["call", "narrow", ["slice", "lo", "x", 1], ["slice", "hi", "x", 1], 0, 1048576]),
            ("readCell", ["call", "literalByte", "handle", ["at", "lo", "pos"], ["at", "hi", "pos"],
                          ["call", "textBytes", ["at", "lo", "text"]]], ["call", "byte", "handle", 0]),
            ("readCell", ["call", "readAxis", ["at", "collecting", 0], "axis", "prior", ["at", "readCount", 0],
                          ["at", "lo", "v"], ["at", "hi", "v"]], 1),
            ("readCell", ["call", "entryAxis", "axisRow", "axisSource", "axisKey", "axis", "v", "e", "x"],
                         ["call", "entryAxis", "axisRow", "axisSource", "axisKey", "axis", "v", "e", "v"]),
            ("proveWindow", [["env", "frame", "lengthSlot", "d"], "var", "n",
                             ["at", "env", ["+", "frame", ["at", "lengthSlot", "d"]]]],
                            [["env", "lengthSlot", "d"], "var", "n", ["at", "env", ["at", "lengthSlot", "d"]]]),
            ("proveWindow", ["call", "copyVal", ["at", "env", ["+", "frame", ["at", "lengthSlot", "d"]]], 0],
                            ["call", "copyVal", ["at", "env", "frame"], 0]),
            ("proveWindow", ["call", "exactCapacity", ["at", "lo", "actual"], ["at", "hi", "actual"], ["at", "extent", "d"]], 1),
            ("proveLoans", ["call", "nextLoanPair", ["%", "pair", 8], ["/", "pair", 8]], ["+", "pair", 8]),
            ("proveLoans", ["<", "pair", ["*", ["at", "inputs", "s"], 8]], ["<", "pair", 62]),
            ("proveLoans", ["at", "env", ["+", "base", ["%", "pair", 8]]],
             ["at", "env", ["+", "base", ["/", "pair", 8]]]),
            ("proveLoans", ["at", "updateCount", "q"], ["at", "updateCount", "p"]),
            ("proveLoans", ["<", "offsets", 0], 0),
            ("proveLoans", ["%", "offsets", 32768], ["/", "offsets", 32768]),
            ("proveLoans", ["call", "add", "y", "x", -1, "at"], ["call", "add", "x", "y", -1, "at"]),
            ("proveLoans", ["call", "add", "x", ["call", "interval", "n", 0, 2], 0, "at"], "x"),
            ("proveLoans", ["!=", "apart", 1], ["==", "apart", 0]),
            ("proveWindow", ["call", "localLimit", ["at", "extent", "d"], "width"], 1023),
            ("proveLoans", ["call", "inRange", "gap", "n", 1048575], 1),
            ("proveWindow", ["call", "compareValues", "last", "n", 1, ["at", "loc", "e"], 0, 0],
                            ["call", "compareValues", "last", "n", 1, ["at", "loc", "e"], "e", 0]),
            ("proveWindow", ["call", "windowPrefix", ["at", "lo", "extra"], ["at", "hi", "extra"]], 0),
            ("proveWindow", ["call", "windowNeed", "width", "prefix"], "width"),
            ("proveWindow", ["call", "add", "n", "base", -1, ["at", "loc", "e"]],
                            ["call", "add", "base", "n", -1, ["at", "loc", "e"]]),
            ("proveWindow", ["call", "windowRoom", ["at", "lo", "room"], ["at", "hi", "room"], "needed"], 1),
            ("proveWindow", ["slice", "hi", "start", 1], ["slice", "hi", "base", 1]),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_windows(changed), name + ": incorrect window proof")
        for needle, replacement in [
            (["slice", "readCount", 1, 1], ["slice", "readCount", 0, 1]),
            (["at", "readHint", ["%", "bucket", 64]], ["at", "readHint", 0]),
            (["&&", "j", ["<", "j", ["at", "readCount", 0]]], "j"),
            (["call", "readCandidate", ["at", "readHint", ["%", "bucket", 64]], "bucket", "head", "readCount"],
             ["call", "readCandidate", 0, "bucket", 131056, "readCount"]),
            (["call", "probeRead", "steps", "j", "readCount"], ["call", "chargeSteps", "steps", 1]),
            (["!", "nextRead"], ["<", "nextRead", 0]),
            (["call", "sameSnapshot", ["at", "readOwner", "j"], ["at", "readHead", "j"], "d", "head"], 1),
            (["at", "hi", ["at", "readIndex", "j"]], ["at", "hi", "x"]),
            (["slice", "readHead", "j", 1], ["slice", "readIndex", "j", 1]),
            (["slice", "readHint", ["%", "bucket", 64], 1], ["slice", "readHint", 0, 1]),
            (["call", "matchCell", "x", ["at", "readIndex", "j"], "at"], 1),
        ]:
            changed = mutate_body("snapshotCell", needle, replacement)
            rejects(lambda: check_snapshot_lookup(changed), "snapshotCell: invalid read evidence")
        for name, needle, replacement in [
            ("resolveRead", ["call", "readSlot", ["at", "formA", ["at", "identity", "source"]], "j"],
             ["call", "readSlot", ["at", "formA", ["at", "identity", "source"]], ["at", "readCount", 0]]),
            ("resolveRead", ["call", "liveHistory", ["at", "readHead", "j"]], 1),
            ("resolveRead", ["at", "readOwner", "j"], ["at", "readOwner", 0]),
            ("resolveRead", ["call", "copyVal", "source", 0], "source"),
            ("resolveRead", ["slice", "lo", "source", 1], ["slice", "lo", "v", 1]),
            ("resolveRead", ["call", "checked", "source", "at"], "source"),
            ("symbolic", ["slice", "orderCount", 3, 1], ["slice", "orderCount", 2, 1]),
            ("symbolic", ["call", "refineOrder", ["-", "sourceRow"]], ["call", "refineOrder", "sourceRow"]),
            ("symbolic", ["+", ["*", "sourceRow", 16], "axis"], ["*", "sourceRow", 16]),
            ("readCell", ["call", "resolveRead", "v", "at", 1], ["call", "resolveRead", "v", "at", 0]),
            ("proveUnique", ["call", "resolveRead", "actual", "at", 0],
             ["call", "resolveRead", "actual", "at", 1]),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_snapshot_lookup(changed), name + ": invalid read replay")
        def order_match(start, peer):
            return ["call", "sameTermOperand", start, peer, "matchMode"]
        for needle, replacement in [
            (["!", "fromB"], 0),
            (["?:", "b", 0, 4], 0),
            (["slice", "lo", "a", 1], ["slice", "lo", "b", 1]),
            (["call", "narrow", ["slice", "lo", "a", 1], ["slice", "hi", "a", 1], "leftLo", "leftHi"], 0),
            (["%", "probe", 2], 0),
            (["call", "followAffine", 0, ["at", "origin", "a"], ["at", "origin", "b"], "equalityOnly"], 0),
            (["call", "followAffine", "joined", ["at", "origin", "dest"], ["at", "origin", "goal"], "equalityOnly"],
             ["call", "followAffine", "side", ["at", "origin", "goal"], ["at", "origin", "dest"], "equalityOnly"]),
            (["slice", "delta", ["*", "dest", 16], 16], ["slice", "delta", ["*", "goal", 16], 16]),
            (order_match("from", "x"), ["call", "sameTermOperand", "from", "x", 0]),
            (value_comparison("dest", "goal"), value_comparison("from", "goal")),
            (["call", "sameTermOperand", "stepLeft", "base", -3], ["call", "sameTermOperand", "base", "base", -3]),
            (["call", "sameTermOperand", "stepRight", "base", -3], ["call", "sameTermOperand", "stepRight", "base", 0]),
            (["||", ["!", "b"], ["at", "opaque", "a"]], 1),
            (["==", "matchMode", -4], 1),
            (["call", "matchBases", ["at", "opaque", "a"], ["at", "opaque", "b"], 0, 0], 1),
            (order_match("from", "y"), order_match("from", "x")),
            (["at", "formA", "source"], ["at", "formB", "source"]),
            (["?:", "flip", "a", "b"], ["?:", "flip", "b", "a"]),
            (["||", ["==", ["at", "formKind", "source"], ["text", "+"]],
                    ["==", ["at", "formKind", "source"], ["text", "-"]]], 1),
            (["?:", ["<", "probe", 2], ["at", "formRow", "value"], ["at", "identity", "value"]],
             ["at", "identity", "value"]),
            (["call", "nextWalk", "reverse", "fromB", "equalityOnly", "tail"],
             ["call", "nextWalk", "reverse", "equalityOnly", "fromB", "tail"]),
            (["?:", "reverse", "leftLo", ["at", "lo", "b"]], "leftHi"),
            (["?:", "reverse", "leftHi", ["at", "hi", "b"]], "leftLo"),
            (["at", "orderSide", 0], ["at", "orderSide", "head"]),
            (order_match("b", "x"), order_match("a", "x")),
            (order_match("b", "y"), ["call", "sameTermOperand", "b", "y", 0]),
            (["||", order_match("b", "x"), order_match("b", "y")],
             ["==", ["at", "lo", "b"], ["at", "hi", "b"]]),
        ]:
            changed = mutate_body("knownOrder", needle, replacement)
            rejects(lambda: check_order_search(changed), "knownOrder: incorrect search evidence")
        for name, field in [("quoteInteger", "ensures"), ("showNumber", "uses"),
                            ("showNumber", "inputs"), ("showNumber", "ensures"), ("showNumber", "requires"),
                            ("integerToken", "ensures"), ("integerHead", "inputs"), ("integerHead", "ensures"),
                            ("decimalStep", "inputs"), ("decimalStep", "ensures"),
                            ("decimalValue", "requires"), ("decimalValue", "ensures")]:
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_integer_rules(changed), name + ": altered spelling rule")
        for name, field in [("sameNode", "inputs"), ("sameNode", "ensures"),
                            ("childEdge", "inputs"), ("childEdge", "ensures"),
                            ("extendMatch", "inputs"), ("extendMatch", "output"), ("extendMatch", "ensures"),
                            ("matchOperands", "inputs"), ("matchOperands", "output"), ("matchOperands", "ensures"),
                            ("returnExpression", "inputs"), ("returnExpression", "ensures"),
                            ("directPost", "inputs"), ("directPost", "ensures"),
                            ("initBody", "updates"), ("finishNode", "requires"), ("finishNode", "updates"),
                            ("dataSlot", "ensures"), ("dataSlot", "requires"), ("publishPure", "inputs"),
                            ("publishPure", "updates"), ("publishPure", "requires"), ("publishPure", "ensures"),
                            ("saveOperands", "ensures"), ("saveOperands", "inputs"),
                            ("advanceTemp", "inputs"), ("advanceTemp", "requires"), ("tempUse", "requires")]:
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_definition_rules(changed), name + ": altered definition rule")
        for name, field in [("max", "ensures"), ("reserveCells", "inputs"), ("includePeak", "ensures"),
                            ("startVisit", "updates"), ("advanceVisit", "requires"),
                            ("advanceVisit", "ensures"), ("advanceVisit", "updates"),
                            ("finishVisit", "requires"), ("finishVisit", "updates"), ("finishVisit", "uses")]:
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_peak_rules(changed), name + ": altered schedule rule")
        for name, field in [("resetExtreme", "inputs"), ("resetExtreme", "updates"),
                            ("projectSides", "inputs"), ("projectSides", "updates"),
                            ("expandChoice", "requires"), ("expandChoice", "updates"), ("expandChoice", "ensures"),
                            ("choiceInput", "inputs"), ("choiceInput", "ensures"),
                            ("choicePeer", "inputs"), ("choicePeer", "updates"), ("choicePeer", "ensures"),
                            ("selectPeers", "ensures"), ("selectPeers", "updates")]:
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_choice_rules(changed), name + ": altered choice rule")
        selection = next(f for f in graph["functions"] if f["fn"] == "selectPeers")
        for index in range(9):
            writes = json.loads(json.dumps(selection["updates"]))
            writes[index][2] = 1
            changed = [dict(f, updates=writes) if f is selection else f for f in graph["functions"]]
            rejects(lambda: check_choice_rules(changed), f"selectPeers: altered write {index}")
        for name, field in [("nextIndex", "ensures"), ("writeBorrow", "ensures"), ("writePosition", "requires"),
                            ("recordWrite", "updates"), ("recordWrite", "requires"), ("recordWrite", "ensures"),
                            ("beginWrites", "updates"), ("writeDebt", "ensures"), ("writeDebt", "inputs"),
                            ("finishWrites", "inputs"), ("finishWrites", "uses"), ("finishWrites", "ensures"),
                            ("finishWrites", "updates"),
                            ("historyPrevious", "ensures"), ("historyFirst", "ensures"), ("historySecond", "ensures"),
                            ("storeStep", "requires"), ("storeStep", "ensures"), ("storeStep", "inputs"),
                            ("storeStep", "uses"),
                            ("storeStart", "inputs"), ("storeStart", "output"), ("storeStart", "ensures"),
                            ("storeIndex", "requires"), ("storeIndex", "ensures"), ("storeIndex", "inputs"),
                            ("storeStep", "output"),
                            ("updatePosition", "requires"), ("updatePosition", "ensures"),
                            ("updatePosition", "inputs"), ("updateRow", "output"), ("updateRow", "ensures"),
                            ("updateSlot", "requires"), ("updateSlot", "ensures"), ("updateSlot", "uses"),
                            ("stageWrite", "updates"), ("stageWrite", "requires"), ("stageWrite", "ensures"),
                            ("updateCheck", "requires"), ("updateCheck", "ensures"), ("updateCheck", "uses"),
                            ("nextUpdateCheck", "requires"), ("nextUpdateCheck", "ensures"),
                            ("writeBound", "ensures"), ("writeBound", "inputs"), ("writeBound", "uses"),
                            ("projectRegion", "ensures"), ("projectRegion", "inputs"),
                            ("maskRegion", "requires"), ("maskRegion", "updates"), ("maskRegion", "uses"),
                            ("encodeRegion", "requires"), ("encodeRegion", "ensures"), ("regionParent", "ensures"),
                            ("localProof", "inputs"), ("localProof", "ensures"),
                            ("loopPredicate", "inputs"), ("loopPredicate", "output"), ("loopPredicate", "ensures"),
                            ("loopOperands", "inputs"), ("loopOperands", "ensures"),
                            ("loopTurn", "inputs"), ("loopTurn", "ensures"),
                            ("sameName", "ensures"), ("writeTarget", "inputs"), ("writeTarget", "ensures"),
                            ("outputAccess", "requires"), ("outputAccess", "updates"), ("outputAccess", "ensures"),
                            ("wholeConflict", "inputs"), ("wholeConflict", "ensures"),
                            ("maskMatch", "requires"), ("maskMatch", "ensures"),
                            ("historyWindow", "ensures"), ("historyParent", "requires"), ("historyParent", "ensures"),
                            ("takeHistory", "inputs"), ("takeHistory", "uses"), ("takeHistory", "updates"),
                            ("takeHistory", "ensures"), ("walkStep", "requires"), ("walkStep", "updates"),
                            ("walkStep", "uses"), ("walkStep", "ensures")]:
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_write_rules(changed), name + ": altered write history rule")
        for name, field in [("symbolicView", "requires"), ("symbolicView", "ensures"), ("viewOffset", "ensures"),
                            ("viewOwner", "output"), ("fullWindow", "inputs"), ("sliceGap", "ensures"),
                            ("nextLoanPair", "requires"), ("nextLoanPair", "ensures"),
                            ("loanOffsets", "inputs"), ("loanOffsets", "output"), ("loanOffsets", "ensures"),
                            ("exactCapacity", "ensures"), ("localLimit", "ensures"), ("localLimit", "uses"),
                            ("sliceLimit", "ensures"), ("windowPrefix", "inputs"), ("windowNeed", "ensures"),
                            ("windowSource", "ensures"), ("windowRoom", "ensures"), ("windowRoom", "output")]:
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_window_rules(changed), name + ": altered window rule")
        for name, field in [("initialOrder", "uses"), ("orderEndpoint", "updates"), ("nextWalk", "ensures"),
                            ("operandRow", "inputs"), ("operandRow", "ensures"), ("initialOrder", "ensures"),
                            ("sameTerms", "inputs"), ("sameTerms", "ensures"),
                            ("matchBases", "inputs"), ("matchBases", "ensures"), ("orderRoute", "output"),
                            ("fixedEnd", "inputs"), ("fixedEnd", "ensures"),
                            ("followAffine", "uses"), ("followAffine", "ensures"), ("followAffine", "inputs"),
                            ("sharedOperand", "ensures"), ("sharedOperand", "inputs"),
                            ("operandProbe", "ensures"), ("operandProbe", "requires"), ("operandProbe", "uses"),
                            ("stepOrder", "output"), ("stepOrder", "inputs"), ("stepOrder", "ensures"), ("unitStep", "ensures"),
                            ("adjacentRow", "ensures"), ("adjacentOrder", "ensures"),
                            ("composeOrder", "ensures"), ("mergeOrder", "requires"), ("mergeRange", "ensures"),
                            ("followRange", "output"), ("orderRoute", "ensures"), ("equalValue", "ensures"),
                            ("rootMatch", "ensures"), ("rootMatch", "uses"),
                            ("indexBounds", "ensures"), ("indexOrder", "ensures"),
                            ("readPair", "inputs"), ("readPair", "ensures"), ("readPair", "uses"),
                            ("readExclusion", "ensures"), ("readExclusion", "uses"),
                            ("readAxis", "inputs"), ("readAxis", "ensures"),
                            ("literalByte", "inputs"), ("literalByte", "ensures"),
                            ("readBucket", "ensures"),
                            ("readCandidate", "inputs"), ("readCandidate", "ensures"),
                            ("readStart", "ensures"), ("sameSnapshot", "ensures"),
                            ("probeRead", "requires"), ("probeRead", "ensures"), ("probeRead", "updates"),
                            ("resetPath", "updates"), ("recordRead", "requires"), ("publishRead", "updates")]:
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_lookup_rules(changed), name + ": altered lookup rule")
        for field in ("updates", "uses"):
            changed = [dict(f, **{field: None}) if f["fn"] == "advanceShift" else f for f in graph["functions"]]
            rejects(lambda: check_shift_contract(changed), "wrong shift probe debit")
        for name in ("shiftPair", "shiftBase", "differentShifts", "shiftTotal", "advanceShift"):
            for field, value in [("output", [0, 0]), ("arithmetic", "i32"), ("ensures", None)]:
                changed = [dict(f, **{field: value}) if f["fn"] == name else f for f in graph["functions"]]
                rejects(lambda: check_shift_contract(changed), name + ": wrong shift contract")
        for name, field in (("groupHead", "ensures"), ("groupHead", "inputs"), ("indent", "ensures"),
                            ("statementHead", "requires"), ("statementHead", "ensures"), ("proofHead", "ensures"),
                            ("argType", "ensures"), ("argType", "requires"),
                            ("literalCode", "inputs"), ("literalCode", "output"), ("literalCode", "ensures"),
                            ("literalEnd", "inputs"), ("literalEnd", "requires"), ("literalEnd", "ensures"),
                            ("literalRun", "inputs"), ("literalRun", "requires"), ("literalRun", "ensures"),
                            ("operatorText", "requires"), ("operatorText", "ensures"),
                            ("callHead", "requires"), ("callHead", "ensures"),
                            ("streamTarget", "ensures"), ("cname", "ensures"),
                            ("cname", "requires"), ("showUnit", "requires"), ("showUnit", "ensures"),
                            ("tmp", "requires"), ("tmp", "ensures"), ("widthText", "requires"), ("widthText", "ensures"),
                            ("commandMode", "ensures"), ("contextMode", "ensures"), ("optionMode", "ensures"),
                            ("optionMode", "inputs"), ("reportOpening", "ensures"), ("reportSeparator", "ensures"),
                            ("reportIndex", "requires"), ("reportIndex", "ensures"),
                            ("reportHead", "requires"), ("reportHead", "ensures"),
                            ("effectHead", "requires"), ("effectHead", "ensures"),
                            ("reportPaths", "ensures"), ("rawSummary", "ensures"), ("bufferLabel", "ensures"),
                            ("traceHeader", "requires"), ("traceHeader", "ensures"),
                            ("contractHead", "requires"), ("contractHead", "ensures"),
                            ("rawHead", "requires"), ("rawHead", "ensures"),
                            ("argumentLabel", "requires"), ("argumentLabel", "ensures"),
                            ("requiresHead", "ensures"), ("updateHeader", "requires"), ("updateHeader", "ensures"),
                            ("outcomeHead", "ensures"), ("rangeHead", "requires"), ("rangeHead", "ensures"),
                            ("rangeTail", "uses"), ("rangeTail", "ensures"),
                            ("implementationHead", "requires"), ("implementationHead", "ensures"),
                            ("nodeHead", "requires"), ("nodeHead", "uses"), ("nodeHead", "ensures"),
                            ("splitHead", "requires"), ("splitHead", "ensures"),
                            ("signatureHead", "requires"), ("signatureHead", "ensures"),
                            ("functionHead", "requires"), ("functionHead", "ensures"),
                            ("runtimeEntry", "ensures"), ("runtimeEntry", "requires"), ("bindingText", "uses"),
                            ("resultDeclaration", "ensures"), ("resultDeclaration", "requires"),
                            ("moduleArgument", "inputs"),
                            ("bindingText", "requires"), ("bindingText", "ensures"),
                            ("tempDeclaration", "uses"), ("tempDeclaration", "requires"),
                            ("tempDeclaration", "ensures"), ("literalDeclaration", "inputs"),
                            ("literalDeclaration", "ensures"),
                            ("moduleArgument", "uses"), ("moduleArgument", "requires"), ("moduleArgument", "ensures"),
                            ("textInput", "requires"), ("textInput", "ensures"),
                            ("numberInput", "uses"), ("numberInput", "inputs"), ("numberInput", "ensures"),
                            ("boundOperator", "inputs"), ("boundOperator", "requires"), ("boundOperator", "ensures"),
                            ("entryCall", "inputs"), ("entryCall", "requires"), ("entryCall", "ensures"),
                            ("traceFields", "requires"), ("traceFields", "ensures"),
                            ("showView", "inputs"), ("showView", "requires"), ("showView", "ensures"),
                            ("showView", "uses"), ("layoutKey", "inputs"), ("layoutKey", "requires"),
                            ("layoutKey", "ensures"), ("layoutKey", "uses"), ("updateOutput", "inputs"),
                            ("updateOutput", "requires"), ("updateOutput", "uses"), ("updateOutput", "ensures"),
                            ("emitBefore", "uses"), ("emitBefore", "requires"),
                            ("emitBefore", "ensures"), ("sliceBoundText", "uses"),
                            ("sliceBoundText", "requires"), ("sliceBoundText", "ensures")):
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_format_contracts(changed), name + ": missing formatter condition")
        for name, needle, replacement in [
            ("main", ["<", "argc", 3], ["<", "argc", 2]),
            ("main", ["call", "cacheOpen", ["at", "cliFlags", 1]], ["call", "cacheOpen", ["at", "cliFlags", 2]]),
            ("main", ["at", "cliFlags", ["-", "option", 1]], ["at", "cliFlags", "option"]),
            ("main", ["-", "argc", "links"], "argc"),
            ("main", ["<", "mode", 0], ["<=", "mode", 0]),
            ("main", ["-", "mode", 9], ["-", "mode", 8]),
            ("main", ["&&", ["==", "mode", 8], [">", "f", ["at", "pureCount", 0]]], ["==", "mode", 8]),
            ("main", ["==", "option", -2], ["==", "option", -1]),
            ("main", ["-", ["-", "argc", [">", "option", 1]], ["!=", "option", 0]], ["-", "argc", 1]),
            ("main", ["call", "showEffects", -1], ["call", "showEffects", 0]),
            ("main", ["call", "reportProcs", "mode"], ["call", "reportProcs", 1]),
            ("main", [">=", "mode", 3], [">", "mode", 3]),
            ("main", ["&&", ["!", "status"], ["at", "incremental", 0]], ["at", "incremental", 0]),
            ("main", ["call", "cacheCommit"], 2),
            ("main", ["-", ["at", "emitted", 0], ["at", "codeHits", 0]], ["at", "emitted", 0]),
            ("reportProcs", ["at", "split", "f"], 0),
            ("reportProcs", ["-", ["at", "nf", 0], "n"], ["at", "nf", 0]),
            ("reportProcs", ["?:", ["==", "mode", 2], "n", ["at", "nf", 0]], ["at", "nf", 0]),
            ("reportProcs", ["?:", ["==", "mode", 3], 0, "n"], "n"),
            ("reportProcs", ["%", "mode", 2], 1),
            ("reportProcs", ["call", "reportSeparator", "mode", "i", "n", "raw"],
                            ["call", "reportSeparator", "mode", "i", "raw", "n"]),
            ("reportProcs", ["call", "showSource", "f", "mode"], ["call", "showSource", "i", "mode"]),
            ("effectRecord", ["<", "mode", 2], ["<=", "mode", 2]),
            ("effectRecord", ["!=", "mode", 0], ["==", "mode", 1]),
            ("effectRecord", [[], "set", "found", 1], [[], "set", "found", 0]),
            ("checkBlock", ["at", "multiResult", ["at", "spec", "g"]], 0),
            ("checkBlock", ["at", "exempt", "g"], 0),
            ("checkBlock", ["at", "slot", "root"], ["at", "slot", "i"]),
            ("emitBlock", ["at", "child", ["*", ["at", "rhs", "i"], 8]], ["at", "rhs", "i"]),
            ("emitBlock", ["text", "=CL_INDEX(b_"], ["text", "=CL_INDEX(v_"]),
            ("moduleSignature", ["text", "V v_"], ["text", "V b_"]),
            ("bodyKey", ["call", "showBlock", "i", 2, 0], ["call", "showBlock", "i", 1, 0]),
            ("bodyKey", ["call", "showExpr", ["at", "nodeExpr", "n"], 0], ["call", "showExpr", ["at", "nodeExpr", "j"], 0]),
            ("bodyKey", ["call", "showExpr", ["at", "nodeExpr", "n"], 0], ["call", "showExpr", ["at", "nodeExpr", "n"], 2]),
            ("bodyKey", ["-", "n", ["*", "f", 32]], "n"),
            ("bodyKey", ["call", "moduleSignature", "f", 0], ["call", "moduleSignature", 1, 0]),
            ("bodyKey", ["at", "paramUnit", "p"], ["at", "paramUnit", 0]),
            ("bodyKey", ["at", "updateCount", "p"], ["at", "updateCount", 0]),
            ("showC", [">", "f", ["at", "pureCount", 0]], [">=", "f", ["at", "pureCount", 0]]),
            ("emitUnit", ["+", 3, [">", "f", ["at", "pureCount", 0]]], 3),
            ("emitUnit", ["call", "cachePut", "group", "name", 0, 0], ["call", "cachePut", 3, "name", 0, 0]),
            ("emitUnit", ["call", "bodyKey", "f"], ["call", "bodyKey", 1]),
            ("emitProcs", ["call", "emitUnit", "i"], ["call", "emitUnit", "g"]),
            ("showC", ["call", "moduleSignature", "f", 0], ["call", "moduleSignature", 1, 0]),
            ("emitProcs", ["call", "moduleSignature", "i", 0], ["call", "moduleSignature", 1, 0]),
            ("emitModule", ["call", "moduleSignature", "f", 0], ["call", "moduleSignature", 1, 0]),
            ("moduleHeader", ["call", "moduleSignature", "f", 0], ["call", "moduleSignature", 1, 0]),
            ("emitProcs", ["call", "emitModule", "g", 4], ["call", "emitModule", "g", 3]),
            ("emitProcs", ["%", ["at", "boundaryUse", "g"], 2], 1),
            ("emitProcs", ["/", ["at", "boundaryUse", "g"], 2], 0),
            ("emitProcs", ["at", "fnName", "entry"], ["at", "fnName", 1]),
            ("showContract", ["call", "parameterRow", ["+", ["*", "s", 8], "j"]], ["+", ["*", "s", 8], "j"]),
            ("showContract", ["!=", "s", 0], 1),
            ("showContract", ["at", "wide", "s"], ["at", "wide", "f"]),
            ("showContract", ["at", "local", ["+", ["*", "f", 64], "j"]], ["at", "local", "j"]),
            ("bodyKey", ["at", "extent", ["call", "parameterRow", "p"]], 0),
            ("moduleHeader", ["at", "extent", ["call", "parameterRow", "p"]], 0),
            ("moduleHeader", ["at", "paramUnit", "p"], ["at", "paramUnit", 0]),
            ("moduleHeader", ["call", "updateOutput", ["text", "0123456789"], 0, "writes", 0, 0],
                             ["call", "updateOutput", ["text", "0123456789"], 0, 1, 0, 0]),
            ("moduleHeader", ["call", "updateOutput", ["text", "0123456789"], "j", "writes", 0, 1],
                             ["call", "updateOutput", ["text", "0123456789"], 0, "writes", 0, 1]),
            ("moduleHeader", ["call", "num", "j"], ["call", "num", 0]),
            ("showRange", ["call", "formalPosition", "i"], "i"),
            ("showRange", ["&&", ["!", "p"], ["!", ["at", "typed", "i"]]], ["&&", ["!", ["at", "typed", "i"]], ["!", "p"]]),
            ("showRange", ["at", "varUnit", "i"], ["at", "varUnit", "p"]),
            ("diagnosticError", ["at", "spec", "f"], ["at", "spec", 0]),
            ("diagnosticError", ["at", "low", "j"], ["at", "low", 0]),
            ("showRange", ["call", "showUnit", "u", "json"], ["call", "showUnit", ["at", "indexUnit", "i"], "json"]),
            ("showRange", ["at", "lengthName", "i"], ["text", ""]),
            ("showRange", ["call", "rangeHead", ["text", "0123456789"], ["at", "extent", "i"],
                           ["at", "indexUnit", "i"], ["at", "lengthName", "i"], "json", ["!=", "p", 0]],
                          ["call", "rangeHead", ["text", "0123456789"], ["at", "extent", "i"],
                           ["at", "indexUnit", "p"], ["at", "lengthName", "i"], "json", ["!=", "p", 0]]),
            ("showRange", ["==", "u", 0], ["!=", "u", 0]),
            ("showContract", ["call", "showUnit", ["at", "outUnit", "s"], "json"], ["call", "showUnit", ["at", "outUnit", "s"], 0]),
            ("showSource", ["&&", "s", ["==", "mode", 4]], 0),
            ("showSource", ["call", "implementationHead", ["at", "fnName", "f"], ["at", "intentName", "s"],
                            ["at", "exempt", "f"], ["!=", ["at", "body", "f"], 0], "json", "s"], 0),
            ("showSource", ["!=", ["at", "pre", "s"], 0], 1),
            ("showSource", ["at", "updateSize", "s"], ["at", "writeCount", "s"]),
            ("showSource", ["*", "s", 16], ["*", "s", 8]),
            ("showSource", ["at", "updateParam", "u"], "u"),
            ("showSource", ["at", "updateIndex", "u"], ["at", "updateValue", "u"]),
            ("showSource", ["at", "updateValue", "u"], ["at", "updateValue", "j"]),
            ("showSource", ["call", "outcomeHead", "json", "n", ["at", "multiResult", "s"]], 0),
            ("showSource", ["at", "declaredUnit", "n"], ["at", "declaredUnit", "f"]),
            ("showSource", ["at", "order", ["+", ["*", "f", 32], "j"]], ["at", "order", "j"]),
            ("showSource", ["call", "showNumber", ["at", "cut", "f"], "json", ["text", SIGNED_PAIRS]], 0),
            ("showSource", ["!=", "mode", 3], ["!=", "mode", 2]),
            ("showSource", ["==", "mode", 4], ["==", "mode", 3]),
            ("showSource", ["call", "effectRecord", ["at", "uses", "s"], 1], ["call", "effectRecord", ["at", "uses", "f"], 1]),
            ("showSource", [">=", "mode", 2], [">", "mode", 2]),
            ("contracts", ["!", ["at", "byName", 1]], 0),
            ("contracts", ["-", "right", "i"], "right"),
            ("contracts", ["<", "left", "width"], ["<=", "left", "width"]),
            ("contracts", ["==", "right", "stop"], ["!=", "right", "stop"]),
            ("contracts", ["call", "showSource", ["at", "byName", "i"], 2], ["call", "showSource", "i", 2]),
            ("contracts", ["call", "showSource", ["at", "byName", "i"], 2], ["call", "showSource", ["at", "byName", "i"], 3]),
            ("describe", ["call", "showSource", "f", 3], ["call", "showSource", "f", 2]),
            ("reuseProof", ["call", "showSource", "f", 3], ["call", "showSource", "f", 2]),
            ("context", ["call", "showSource", "f", 1], ["call", "showSource", "f", 0]),
            ("reuseProof", ["call", "showSource", "f", 4], ["call", "showSource", "f", 1]),
            ("showBlock", ["text", " " * 73], ["text", " " * 72]),
            ("showBlock", ["call", "showExpr", ["at", "lhs", "i"], ["==", "json", 1]],
                          ["call", "showExpr", ["at", "lhs", "i"], ["!=", "json", 0]]),
            ("showBlock", ["call", "showExpr", ["at", "rhs", "i"], ["==", "json", 1]],
                          ["call", "showExpr", ["at", "rhs", "i"], "json"]),
            ("showBlock", ["?:", ["==", "k", ["text", "do"]], ["at", "rhs", "i"], ["at", "lhs", "i"]],
                          ["at", "rhs", "i"]),
            ("showBlock", ["?:", "json", ["==", "k", ["text", "if"]], ["at", "no", "i"]], ["at", "no", "i"]),
            ("procBlock", ["at", "lhs", "i"], ["at", "lhs", "first"]),
            ("procBlock", ["==", "k", ["text", "set"]], ["==", "k", ["text", "var"]]),
            ("showBlock", ["call", "proofHead", "json", "j"], ["call", "proofHead", "json", 0]),
            ("showBlock", ["&&", ["!=", "json", 2], ["at", "invExpr", "i"]], ["at", "invExpr", "i"]),
            ("showBlock", ["?:", "j", ["at", "rankDeps", "i"], ["at", "invDeps", "i"]],
                          ["?:", "j", ["at", "invDeps", "i"], ["at", "rankDeps", "i"]]),
            ("showBlock", ["?:", "j", ["at", "rankExpr", "i"], ["at", "invExpr", "i"]],
                          ["?:", "j", ["at", "invExpr", "i"], ["at", "rankExpr", "i"]]),
            ("showBlock", ["call", "indent", ["+", "d", 1]], ["call", "indent", "d"]),
            ("showBlock", ["call", "part", "lead", 0, ["call", "indent", "d"]],
                          ["call", "part", "lead", 1, ["call", "indent", "d"]]),
            ("graphBlock", [">", "depth", 48], [">", "depth", 49]),
            ("moduleHeader", ["text", " { long long data["], ["text", " { long long data[1+"]),
            ("moduleSignature", ["!=", "s", 0], ["==", "s", 0]),
            ("moduleSignature", ["?:", "j", ["text", ",V v_"], ["text", "V v_"]], ["text", "V v_"]),
            ("moduleSignature", ["call", "signatureHead", ["at", "fnName", "f"], ["at", "arity", "f"], ["!=", "s", 0]],
                                ["call", "signatureHead", ["at", "fnName", "f"], ["at", "arity", 1], ["!=", "s", 0]]),
            ("moduleSignature", ["at", "updateCount", "p"], 0),
            ("moduleSignature", ["call", "parameterRow", "p"], ["call", "parameterRow", 0]),
            ("moduleSignature", ["at", "paramUnit", "p"], ["at", "paramUnit", 0]),
            ("moduleSignature", ["at", "local", ["+", ["*", "f", 64], "j"]], ["at", "local", "j"]),
            ("showExpr", ["!", "mode"], "mode"),
            ("showExpr", ["<=", "i", ["call", "len", "v"]], ["<", "i", ["call", "len", "v"]]),
            ("showExpr", ["call", "literalCode", ["call", "byte", "v", "i"]], ["call", "byte", "v", "i"]),
            ("showExpr", [">=", "code", 0], [">", "code", 0]),
            ("showExpr", ["<", "start", "i"], ["<=", "start", "i"]),
            ("showExpr", ["call", "literalRun", "v", "start", "i"], ["call", "literalRun", "v", 0, "i"]),
            ("showExpr", ["call", "literalEnd", "code", ["text", "01234567"]],
                         ["call", "literalEnd", "code", ["text", "01234576"]]),
            ("showExpr", [["i"], "set", "start", ["+", "i", 1]], [["i"], "set", "start", "i"]),
            ("showExpr", ["call", "operatorText", "k", 0], ["call", "operatorText", "k", 1]),
            ("showExpr", ["at", "child", ["+", ["*", "e", 8], 2]], ["at", "child", ["+", ["*", "e", 8], 1]]),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_format_output(changed), name + ": incorrect formatting")
        # Preserve the helper calls and their arguments, but move the escape
        # ahead of the preceding printable bytes or intern the escaped text.
        printer = next(p["body"] for p in graph["procedures"] if p["proc"] == "showExpr")
        run, escape, advance = next(s[3] for s in graph_statements(printer) if s[1:3] == ["if", [">=", "code", 0]])
        for wrong in ([escape, run, advance], [run, [escape[0], "do", escape[2]], advance]):
            changed = mutate_body("showExpr", [run, escape, advance], wrong)
            rejects(lambda: check_format_output(changed), "showExpr: altered literal stream")
        usage = next(p["body"][4][3] for p in graph["procedures"] if p["proc"] == "main")
        changed = mutate_body("main", usage, [usage[0], *usage])
        rejects(lambda: check_format_output(changed), "main: extra operation before usage exit")
        key = next(p["body"] for p in graph["procedures"] if p["proc"] == "bodyKey")
        guard = next(s for s in graph_statements(key) if s[1:3] == ["if", "s"])
        altered = list(guard)
        altered[2] = 1
        changed = mutate_body("bodyKey", guard, altered)
        rejects(lambda: check_format_output(changed), "bodyKey: missing signature guard")
        for name, field in [("textPresence", "ensures"), ("textConsequence", "requires"),
                            ("textConsequence", "ensures"), ("choosePrefix", "ensures"), ("precedes", "ensures"), ("strictSide", "requires"),
                            ("literalId", "ensures"), ("literalId", "inputs"), ("textRank", "uses"),
                            ("textBytes", "ensures"), ("textRank", "requires"),
                            ("textEndpoint", "ensures"), ("printableOffset", "ensures"),
                            ("spanPosition", "ensures"), ("spanPosition", "inputs"),
                            ("joinText", "requires"), ("joinText", "ensures"), ("assembleText", "requires"),
                            ("assembleText", "ensures"), ("emitJoin", "ensures"),
                            ("spanText", "requires"), ("spanText", "ensures"), ("spanFits", "ensures"), ("emitSpan", "ensures"),
                            ("spanOrdered", "ensures"), ("relativeSpan", "ensures"), ("acrossJoin", "ensures"),
                            ("relativeSpan", "inputs"), ("acrossJoin", "inputs"), ("spanOrdered", "inputs"),
                            ("widthBase", "inputs"), ("widthBase", "ensures"),
                            ("joinedPart", "ensures"), ("joinedPart", "inputs"), ("joinedSide", "ensures"), ("joinedSize", "ensures"),
                            ("stringRule", "ensures"), ("stringRule", "inputs"), ("concreteUnit", "ensures"),
                            ("unitRule", "ensures"), ("unitRule", "inputs"), ("addPower", "updates"),
                            ("beginParameter", "updates"), ("beginParameter", "ensures"), ("cellOwner", "ensures"),
                            ("declareWidth", "updates"), ("declareWidth", "ensures"), ("declareWidth", "uses"),
                            ("storeBounds", "ensures"), ("storeBounds", "updates"), ("storeBounds", "arithmetic"),
                            ("factorSign", "requires"), ("factorSign", "ensures"),
                            ("beginFactor", "requires"), ("beginFactor", "updates"), ("beginFactor", "ensures"),
                            ("scanFactor", "requires"), ("scanFactor", "updates"), ("scanFactor", "ensures"),
                            ("insertFactor", "uses"), ("insertFactor", "requires"), ("insertFactor", "inputs"),
                            ("insertFactor", "updates"), ("insertFactor", "ensures"),
                            ("factorCopies", "requires"), ("countFactors", "ensures"),
                            ("factorPiece", "requires"), ("factorPiece", "ensures")]:
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_unit_contracts(changed), name + ": missing unit condition")
        changed = json.loads(json.dumps(graph["functions"]))
        decision = next(f for f in changed if f["fn"] == "unitRule")["ensures"]
        guard = decision[2]
        decision[2] = 1
        rejects(lambda: check_unit_contracts(changed), "lost literal guard")
        decision[2] = guard
        plan = decision[1]
        original = plan[2]
        plan[2] = original[3]
        rejects(lambda: check_unit_contracts(changed), "text adapted as a literal")
        # A numeric special case outside the representative IDs must fail.
        plan[2] = ["?:", ["==", "left", 51], 0, original]
        rejects(lambda: check_unit_contracts(changed), "special-cased unit handle")
        changed = [dict(f, body=[s for s in f["body"] if s[1] != "assert"])
                   if f["fn"] == "textRank" else f for f in graph["functions"]]
        rejects(lambda: check_unit_contracts(changed), "missing literal round trip")
        for name, needle, replacement in [
            ("unitPair", ["call", "unitRule", "a", "b", "mode", ["text", "$string"]],
                         ["call", "unitRule", "a", "b", "mode", ["text", "string"]]),
            ("unitPair", ["==", "tag", -3], ["==", "tag", -1]),
            ("unitPair", ["==", "tag", -1], ["==", "tag", -2]),
            ("unitPair", ["call", "parseFactors", "b", "mode", "at"], ["call", "parseFactors", "b", 1, "at"]),
            ("measure", ["?:", ["==", "k", ["text", "id"]], 0, ["call", "measure", ["at", "child", ["*", "e", 8]], "f"]], 0),
            ("bounds", ["slice", "paramUnit", "p", 1], ["slice", "paramUnit", "s", 1]),
            ("bounds", ["slice", "outHi", "s", 1], ["slice", "outLo", "s", 1]),
            ("bounds", ["!", "valid"], "valid"),
            ("bounds", ["call", "dimension", 1], ["call", "dimension", 0]),
            ("readParams", ["call", "beginParameter", "s", ["slice", "inputs", "s", 1]],
             ["call", "beginParameter", "s", ["slice", "inputs", 0, 1]]),
            ("readParams", ["call", "parameterRow", "p"], "p"),
            ("readParams", ["&&", ["==", ["at", "paramUnit", "p"], ["text", "$string"]], ["at", "extent", "d"]], 0),
            ("readRange", ["call", "cellOwner", "i"], 0),
            ("readRange", ["slice", "viewCells", "owner", 1], ["slice", "viewCells", 0, 1]),
            ("readRange", ["slice", "extent", "i", 1], ["slice", "extent", 0, 1]),
            ("readRange", ["!", "valid"], "valid"),
            ("readRange", ["||", ["!", "owner"], ["call", "readWord", ["text", ","]]], 1),
            ("readRange", ["call", "typeToken", "currentToken", "json", 0], 1),
            ("readRange", ["call", "typeToken", "currentToken", "json", ["text", "string"]], 0),
            ("readRange", ["?:", ["call", "readWord", ["text", "null"]], 0, ["call", "dimension", 0]], 0),
            ("readRange", ["slice", "varHi", "i", 1], ["slice", "varLo", "i", 1]),
            ("readFn", ["call", "dimension", 0], ["call", "dimension", 1]),
            ("dimension", ["call", "readWord", ["text", "*"]], ["call", "readWord", ["text", "/"]]),
            ("dimension", [">", "n", 16], [">=", "n", 16]),
            ("measure", ["?:", "d", "d", 65536], 65536),
            ("measure", ["?:", "d", "d", 65536], 0),
            ("measure", ["==", "b", ["text", "$string"]], ["==", "a", ["text", "$string"]]),
            ("measure", [["slot", "e", "textOp"], "set", ["at", "slot", "e"], "textOp"],
                        [["slot", "e"], "set", ["at", "slot", "e"], 1]),
            ("applyValue", ["call", "mathOp", "k"], 0),
            ("applyValue", ["slice", "evalValue", "e", 1], ["slice", "evalValue", 0, 1]),
            ("applyValue", ["?:", ["==", "k", ["text", "neg"]], 0, "x"], "x"),
            ("applyValue", ["call", "arithmeticError", "code"], ["call", "arithmeticError", 1]),
            ("applyValue", ["!", "valid"], "valid"),
            ("applyValue", ["call", "precedes", "x", "y"], ["call", "precedes", "y", "x"]),
            ("measure", ["==", "textOp", 3], ["==", "textOp", 1]),
            ("applyValue", ["call", "joinText", "x", "y"], ["call", "joinText", "y", "x"]),
            ("showExpr", ["text", "cl_text_span(v"], ["text", "cl_text_join(v"]),
            ("showExpr", ["at", "child", ["+", ["*", "e", 8], 1]], ["at", "child", ["*", "e", 8]]),
            ("showExpr", ["call", "operatorText", "k", 1], ["call", "operatorText", "k", 0]),
            ("showExpr", ["call", "showExpr", "y", 2], ["call", "showExpr", "x", 2]),
            ("showExpr", ["==", "mode", 2], ["!=", "mode", 0]),
            ("showExpr", ["call", "operatorClass", ["call", "byte", "k", 0], ["call", "byte", "k", 1]], 3),
            ("showExpr", ["&&", ["==", "k", ["text", "at"]], ["!", ["at", "extent", ["at", "target", "e"]]]], 0),
            ("showExpr", ["text", "((long long)(unsigned char)v"], ["text", "((long long)(char)v"]),
            ("showExpr", ["text", "+("], ["text", "-("]),
            ("showExpr", ["?:", ["==", "k", ["text", "span"]], ["text", ":"], ["text", ", "]], ["text", ":"]),
            ("emitModule", ["call", "emitJoin", ["at", "ownedText", 0], ["!", "cmd"]],
                           ["call", "emitJoin", ["at", "ownedText", 0], 0]),
            ("emitProcs", ["call", "emitSpan", ["at", "strings", 2]], ["call", "emitSpan", 0]),
            ("applyValue", ["call", "spanText", ["at", "env", ["call", "frameSlot", "frame", ["at", "slot", "e"]]], "begin", "end"], 0),
            ("emitProcs", ["call", "emitJoin", ["at", "ownedText", 0], 0],
                          ["call", "emitJoin", ["at", "ownedText", 0], 1]),
            ("showExpr", ["text", "(cl_text_different("], ["text", "(strcmp("]),
            ("emitModule", ["text", "".join(TEXT_HELPERS)],
                           ["text", "".join(TEXT_HELPERS).replace("(unsigned char)", "")]),
            ("measure", ["<", "textOp", 0], ["<", "textOp", -1]),
            ("measure", ["?:", ["==", "k", ["text", "*"]], 1, -1], ["?:", ["==", "k", ["text", "*"]], -1, 1]),
            ("measureBlock", ["at", "lhs", "i"], ["at", "rhs", "i"]),
            ("checkUnits", ["call", "concreteUnit", "u"], "u"),
            ("bindUpdate", ["at", "indexUnit", ["call", "parameterRow", "p"]], ["at", "paramUnit", "p"]),
            ("resolve", ["call", "checkUnits", "f", "s"], ["call", "checkUnits", "f", "f"]),
            ("bindFlow", ["at", "indexUnit", "i"], ["at", "indexUnit", 0]),
            ("bindFlow", ["slice", "extent", "i", 1], ["slice", "extent", 0, 1]),
            ("bindFlow", ["slice", "paramUnit", "base", 8], ["slice", "paramUnit", 0, 8]),
            ("bindFlow", ["slice", "declSlot", 0, 8], ["slice", "declSlot", 1, 8]),
            ("bindName", ["at", "indexUnit", "expected"], ["at", "indexUnit", "d"]),
            ("unitPair", ["at", "factorState", 0], ["at", "factorState", 4]),
            ("dimension", ["call", "parseFactors", ["call", "readWord", -2], "k", "at"],
                          ["call", "parseFactors", ["call", "readWord", -2], 1, "at"]),
            ("parseFactors", ["call", "factorSign", "text", 0, "scaleBy"], "scaleBy"),
            ("parseFactors", ["call", "factorSign", "text", ["at", "factorState", 3], "scaleBy"],
                             ["call", "factorSign", "text", ["at", "factorState", 1], "scaleBy"]),
            ("parseFactors", ["==", "k", 2], 0),
            ("parseFactors", ["call", "nameStep", ["at", "factorState", 2],
                              ["call", "byte", "text", ["at", "factorState", 3]], 0], -1),
            ("parseFactors", ["?:", ["==", "status", -2], ["text", "unit"], ["text", "unit-limit"]],
                             ["text", "unit-limit"]),
            ("parseFactors", ["call", "part", "text", ["at", "factorState", 1], ["at", "factorState", 2]],
                             ["call", "part", "text", ["at", "factorState", 1], ["at", "factorState", 3]]),
            ("parseFactors", ["slice", "exponent", "j", 1], ["slice", "exponent", 0, 1]),
            ("parseFactors", ["slice", "atoms", "j", 1], ["slice", "atoms", 0, 1]),
            ("parseFactors", ["call", "precedes", ["at", "atoms", "j"], "carry"],
                             ["call", "precedes", "carry", ["at", "atoms", "j"]]),
            ("parseFactors", ["+", "j", 1], ["+", "j", 2]),
            ("dimension", ["call", "parseFactors", ["call", "readWord", -1], 1, "at"],
             ["call", "parseFactors", ["call", "readWord", -1], -1, "at"]),
            ("canonicalUnit", ["<", "total", 0], ["<=", "total", 0]),
            ("canonicalUnit", ["call", "factorPiece", ["at", "atoms", "j"], "side", "written"],
             ["call", "factorPiece", ["at", "atoms", "j"], "side", 1]),
            ("canonicalUnit", ["call", "factorCopies", ["at", "exponent", "j"], "side"],
             ["call", "factorCopies", ["at", "exponent", "j"], 1]),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_unit_storage(changed, buffers), name + ": incorrect unit processing")
        # Each rearrangement keeps the dependency set and all call arguments.
        # Reject malformed names before slicing, and finish insertion before
        # advancing the scanner to the next signed factor.
        parser = next(p for p in graph["procedures"] if p["proc"] == "parseFactors")
        scan = next(s[3] for s in parser["body"] if s[1:3] == ["while", "k"])
        finish = scan[-1][3]
        for block in (scan, finish):
            changed = mutate_body("parseFactors", block, [*block[:-2], block[-1], block[-2]])
            rejects(lambda: check_unit_storage(changed, buffers), "reordered unit factor steps")
        # A writer outside the unit pipeline must not acquire access to a row.
        extra = [["exponent"], "set", ["at", "exponent", 0], 0]
        changed = [dict(p, uses=[*p["uses"], "exponent"], body=[extra, *p["body"]])
                   if p["proc"] == "main" else p for p in graph["procedures"]]
        rejects(lambda: check_unit_storage(changed, buffers), "extra unit factor writer")
        rejects(lambda: check_symbol_writes(changed, specs, buffers), "untracked exponent reset")
        # Concatenation and span extraction share a single ownership choice.
        body = next(p["body"] for p in graph["procedures"] if p["proc"] == "showExpr")
        selector = json.dumps(["?:", ["==", "mode", 3], ["text", ")"], ["text", ").data"]])
        branches = [step for step in body if selector in json.dumps(step)]
        require(len(branches) == 1, "missing shared string ownership choice")
        for branch in branches:
            wrong = json.loads(json.dumps(branch).replace(selector, json.dumps(["text", ")"])))
            changed = mutate_body("showExpr", branch, wrong)
            rejects(lambda: check_unit_storage(changed, buffers), "borrowed string escaped")
        check_expression_mutations(graph["procedures"], buffers, mutate_body)
        for name in ("cliFlags", "byName", "mergedNames", "fnName", "extent", "nodeName", "local", "traceCalls", "traceBits", "traceRefs", "traceMode", "edgeMode",
                     "action", "varSlot", "statementAfter", "traceRows", "traceSlots", "traceVar", "lastStore", "guardPairs",
                     "env", "flowMemory", "entryMemory", "listedMode", "termValue", "termBase", "termOffset", "termTrial", "termChain"):
            changed = dict(buffers, **{name: buffers[name] - 1})
            rejects(lambda: check_definition_storage(changed), name + ": missing last cell")
        for name in ("applyValue", "stepFlow"):
            for needle, replacement in [
                (["<", "address", 1048576], ["<=", "address", 1048576]),
                (["call", "entrySlot", "address"], "address"),
                (["at", "entryMemory", ["call", "entrySlot", "address"]],
                 ["at", "flowMemory", ["call", "entrySlot", "address"]]),
            ]:
                changed = mutate_body(name, needle, replacement)
                rejects(lambda: check_frame_access(changed), name + ": redirected array access")
        for name, before, after in [
            ("identical", ["at", "slot", "b"], ["at", "slot", "a"]),
            ("identical", ["slice", "child", ["*", "a", 8], 3], ["slice", "child", ["*", "b", 8], 3]),
            ("identical", ["slice", "child", ["*", "b", 8], 3], ["slice", "child", ["*", "b", 7], 3]),
            ("identical", ["slice", "child", ["*", "b", 8], 3], ["slice", "child", ["*", "b", 8], 2]),
            ("identical", ["at", "target", "b"], ["at", "target", "a"]),
            ("identical", ["text", "each"], ["text", "index"]),
            ("identical", ["at", "op", "a"], ["at", "op", "b"]),
            ("identical", ["at", "count", "b"], ["at", "count", "a"]),
            ("checkBox", ["at", "rhs", "head"], ["at", "rhs", 1]),
            ("checkBox", ["at", "op", "e"], ["text", "=="]),
            ("checkBox", ["at", "op", "a"], ["text", "id"]),
            ("checkBox", ["at", "slot", "b"], ["at", "slot", "a"]),
            ("checkBox", ["at", "after", "head"], 0),
            ("checkBox", ["at", "writeCount", ["at", "spec", "f"]], 0),
            ("checkBox", ["call", "identical", "eq", "returned"], ["call", "identical", "eq", "eq"]),
            ("proveBlock", ["call", "symbolic", ["at", "rhs", "i"], 0, 0], "i"),
            ("checkPath", ["call", "proveUpdate", "s"], 0),
            ("checkPath", ["call", "inRange", "out", ["at", "outLo", "s"], ["at", "outHi", "s"]], 1),
            ("identical", [">", "remaining", 0], [">=", "remaining", 0]),
            ("identical", ["-", "a", 1], ["-", "a", 2]),
            ("identical", ["-", "b", 1], ["-", "a", 1]),
            ("identical", ["==", "remaining", 0], ["<=", "remaining", 0]),
            ("checkBox", ["at", "solution", "f"], ["at", "solution", 1]),
            ("checkBox", ["call", "retSlot", ["at", "arity", "f"], ["at", "nodeCount", "f"]], 0),
            ("reducedFormula", ["at", "height", "b"], ["at", "height", "a"]),
            ("isolate", ["at", "height", "common"], ["at", "height", "next"]),
            ("isolate", ["!", ["at", "val", "b"]], 1),
            ("isolate", ["at", "op", "term"], ["at", "op", "a"]),
            ("isolate", ["at", "val", "term"], ["at", "val", "b"]),
            ("isolate", ["==", "side", 1], ["!=", "side", 0]),
            ("resolve", ["at", "height", ["at", "post", "s"]], ["at", "height", "s"]),
            ("resolve", ["call", "bindName", ["at", "pre", "s"], "f", 0, 0],
                        ["call", "bindName", ["at", "pre", "s"], "f", -1, 0]),
            ("bindUpdate", ["at", "height", ["at", "updateValue", "u"]],
             ["at", "height", ["at", "updateIndex", "u"]]),
        ]:
            changed = mutate_body(name, before, after)
            rejects(lambda: check_contract_import(changed), name + ": wrong expression identity")
        # A late transfer error must not allocate its diagnostic string
        # before the mandatory dependency check, even near capacity.
        flow = next(p for p in graph["procedures"] if p["proc"] == "bindFlow")
        named = next(s[3] for s in graph_statements(flow["body"])
                     if s[1:3] == ["if", ["==", ["at", "op", "l"], ["text", "id"]]])
        changed = mutate_body("bindFlow", named, [*named[:-2], named[-1], named[-2]])
        rejects(lambda: check_edge_index(changed), "bindFlow: diagnostic before dependency")
        # Restoring access directly preserves the set of written buffers.
        bypass = [["accessState"], "set", ["at", "accessState", 0], 1]
        changed = mutate_body("bindFlow", named, [*named, bypass])
        rejects(lambda: check_symbol_writes(changed, specs, buffers), "bindFlow: untracked access reset")
        for name, before, after in [
            ("resolve", ["at", "statementAfter", ["at", "after", "point"]], ["at", "statementAfter", "point"]),
            ("bindFlow", ["slice", "statementAfter", "i", 1], ["slice", "statementAfter", 1, 1]),
            ("bindFlow", ["slice", "orderedUse", "f", 1], ["slice", "orderedUse", 0, 1]),
            ("bindFlow", ["slice", "scopeAt", "i", 1], ["slice", "scopeAt", 0, 1]),
            ("bindFlow", ["slice", "slot", "l", 1], ["slice", "slot", 0, 1]),
            ("bindBranches", ["at", "entryState", ["call", "accessRow", "depth", "j"]], ["at", "entryState", "j"]),
            ("bindBranches", ["call", "saveAccess", ["slice", "entryState", ["call", "accessRow", "depth", "j"], 1],
                              ["slice", "accessState", "j", 1], 1, "j", "first", "n"], 0),
            ("bindBranches", [["first"], "var", "j", "first"], [["first"], "var", "j", 0]),
            ("bindBranches", ["at", "local", ["-", "j"]], ["at", "local", "j"]),
            ("bindBranches", ["<", "j", 0], ["==", "j", -1]),
            ("bindBranches", ["call", "mergeAccess", ["at", "entryState", ["call", "accessRow", "depth", "j"]],
                              ["slice", "accessState", "j", 1], "left", "right", "j", "first", "n", "f"], 0),
            ("bindBranches", ["call", "bindFlow", "f", ["at", "no", "i"], "n", ["+", "depth", 1], "used", "resume"],
             ["call", "bindFlow", "f", ["at", "no", "i"], "n", ["+", "depth", 1], "used", 0]),
            ("nextRoot", ["at", "rhs", "head"], ["at", "rhs", 1]),
            ("nextRoot", ["&&", ["!", "e"], "guard"], "guard"),
            ("nextRoot", ["call", "stepFlow", "f", "i", "frame", "l"], ["call", "stepFlow", "f", "i", "frame", 0]),
            ("nextRoot", ["call", "initBody", ["slice", "stepId", "f", 1], ["at", "body", "f"], "head",
                          ["at", "rhs", "head"], ["at", "nodeExpr", ["at", "order", ["*", "f", 32]]]],
             ["call", "initBody", ["slice", "stepId", 1, 1], ["at", "body", "f"], "head",
              ["at", "rhs", "head"], ["at", "nodeExpr", ["at", "order", ["*", "f", 32]]]]),
            ("nextRoot", ["slice", "order", ["*", "f", 32], 32], ["slice", "order", 32, 32]),
            ("nextRoot", ["at", "order", ["+", ["*", "f", 32], "i"]], ["at", "order", ["*", "f", 32]]),
            ("nextRoot", ["at", "nodeExpr", "next"], ["at", "nodeExpr", "n"]),
            ("nextRoot", ["call", "dataSlot", "frame", ["at", "arity", "f"], "f", "n", ["at", "nodeCount", "f"]],
             ["call", "dataSlot", 0, ["at", "arity", "f"], "f", "n", ["at", "nodeCount", "f"]]),
            ("stepFlow", ["?:", "x", ["at", "yes", "i"], ["at", "no", "i"]],
             ["?:", "x", ["at", "no", "i"], ["at", "yes", "i"]]),
            ("emitFlow", ["call", "bindingText", ["text", "0123456789"], ["at", "varSlot", "i"], 1, 5],
                         ["call", "bindingText", ["text", "0123456789"], ["at", "varSlot", "i"], 1, 3]),
            ("emitFlow", ["at", "statementAfter", ["at", "no", "i"]], ["at", "statementAfter", "i"]),
            ("showBlock", ["call", "executable", "i", ["at", "statementAfter", "i"]], "i"),
            ("showBlock", ["&&", "json", "i"], ["&&", "json", ["at", "after", "i"]]),
        ]:
            changed = mutate_body(name, before, after)
            rejects(lambda: check_edge_index(changed), name + ": wrong flow link")
        for name, needle, replacement in [
            ("checkProcExpr", ["slice", "literalCount", "f", 1], ["slice", "literalCount", 0, 1]),
            ("showC", ["at", "literalCount", "f"], ["at", "literalCount", 0]),
            ("procExpr", ["call", "num", ["at", "slot", "e"]], ["call", "num", ["at", "slot", 0]]),
            ("procExpr", [["showExpr", "e"], "do", ["call", "showExpr", "e", 2]],
                         [["showExpr", "e"], "do", ["call", "showExpr", "e", 1]]),
            ("procExpr", ["call", "rawOperation", "k", ["at", "val", "e"], ["at", "slot", "e"]],
                         ["call", "rawOperation", "k", ["at", "val", "e"], 0]),
            ("checkProcExpr", ["at", "target", "argNode"], ["at", "target", "e"]),
            ("checkProcExpr", ["call", "saveOperands", "k", ["at", "count", "e"]], 1),
            ("checkProcExpr", ["slice", "boundaryUse", "g", 1], ["slice", "boundaryUse", "e", 1]),
            ("checkProcExpr", ["+", ["at", "slot", "e"], 1], 1),
            ("procExpr", ["call", "saveOperands", "k", ["at", "count", "e"]], 0),
            ("procExpr", ["!=", ["call", "operatorClass", ["call", "byte", "k", 0], ["call", "byte", "k", 1]], 3], 1),
            ("procExpr", ["||", "pass", "mask"], "pass"),
            ("procExpr", ["%", "mask", 2], 0),
            ("procExpr", ["?:", "apply", ["text", ","], "k"], ["text", ","]),
            ("procExpr", ["call", "procExpr", "b", "next"], ["call", "procExpr", "b", "t"]),
            ("procExpr", ["call", "procExpr", "y", "t"], ["call", "procExpr", "x", "t"]),
            ("procExpr", [["t"], "var", "next", "t"], [[], "var", "next", 0]),
            ("procExpr", ["at", "target", "a"], ["at", "target", "b"]),
            ("procExpr", ["at", "target", "b"], ["at", "target", "a"]),
            ("procExpr", ["at", "child", ["+", "base", "i"]], ["at", "child", ["+", "base", "j"]]),
            ("showC", ["at", "scratch", "f"], ["at", "scratch", 0]),
            ("procExpr", ["at", "child", ["+", ["*", "a", 8], 1]], ["at", "child", ["+", ["*", "b", 8], 1]]),
            ("procExpr", ["at", "child", ["+", ["*", "b", 8], 1]], ["at", "child", ["+", ["*", "b", 8], 0]]),
            ("procExpr", ["call", "sliceBoundText", ["at", "val", "e"], ["at", "val", "y"], ["text", "0123456789"]],
                         ["call", "sliceBoundText", ["at", "val", "e"], ["at", "val", "x"], ["text", "0123456789"]]),
            ("bindBuffers", ["at", "rhs", ["at", "writeRoot", 0]], "e"),
            ("bindBuffers", ["<", "site", 0], 0),
            ("bindBuffers", ["slice", "loanTerms", "j", 1], ["slice", "loanTerms", 0, 1]),
            ("bindBuffers", ["?:", ["==", ["at", "op", "lhsId"], ["text", "id"]], ["at", "val", "lhsId"], 0],
             ["at", "val", "rhsId"]),
            ("planGuards", ["at", "loanTerms", ["+", 8, "j"]], ["at", "loanTerms", ["+", 8, "i"]]),
            ("planGuards", ["==", "guard", 1], ["==", "guard", 0]),
            ("planGuards", ["slice", "guardPairs", "site", 1], ["slice", "guardPairs", "e", 1]),
            ("bodyKey", ["at", "ownedText", "f"], ["at", "strings", 0]),
            ("bodyKey", ["at", "outUnit", "s"], ["at", "outUnit", "f"]),
            ("bodyKey", ["at", "outUnit", ["at", "seen", "d"]], ["at", "outUnit", "d"]),
            ("bodyKey", ["+", "d", 1], ["at", "edge", "d"]),
            ("bodyKey", ["!", "s"], "s"),
            ("bodyKey", ["at", "lastGuard", "f"], ["at", "lastGuard", 0]),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_literal_layout(changed), name + ": invalid literal or temporary storage")
        for name, needle, replacement in [
            ("lex", [">=", "n", 1048575], [">", "n", 1048575]),
            ("lex", ["call", "encodeToken", "lineNo", "category", "spelling"],
             ["call", "encodeToken", "lineNo", 0, "spelling"]),
            ("lex", ["call", "encodeToken", "lineNo", 0, 0], ["call", "encodeToken", "lineNo", 3, 0]),
            ("readWord", ["<", "value", 0], ["<=", "value", 0]),
            ("readWord", ["call", "pop", "cursor", "currentToken", ["at", "tokens", ["call", "nextToken", "cursor", "currentToken"]], "request", "used"],
                         ["call", "pop", "cursor", "currentToken", ["at", "tokens", ["call", "nextToken", "cursor", "currentToken"]], 0, "used"]),
            ("readWord", ["at", "tokens", ["call", "nextToken", "cursor", "currentToken"]], ["at", "tokens", ["at", "cursor", 0]]),
            ("readWord", ["call", "nextToken", "cursor", "currentToken"], ["+", ["at", "cursor", 0], 1]),
            ("need", ["call", "row", "currentToken"], ["call", "row", "cursor"]),
            ("need", ["call", "readWord", "s"], ["call", "readWord", 0]),
            ("need", ["call", "readWord", "s"], ["!", ["call", "readWord", "s"]]),
            ("readParams", ["call", "readWord", "end"], ["call", "readWord", ["text", ""]]),
            ("readParams", ["?:", "json", ["text", "]"], ["text", ")"]], ["?:", "json", 0, ["text", ")"]]),
            ("readRange", ["call", "readWord", 0], ["call", "readWord", ["text", "string"]]),
            ("dimension", ["text", "@"], ["text", ""]),
            ("field", ["call", "need", "lead"], ["call", "need", ["text", ","]]),
            ("field", ["==", ["call", "readWord", -1], "key"], 1),
            ("graphFn", ["call", "field", ["text", "intent"], ["text", ","]], ["call", "field", ["text", "intent"], 0]),
            ("graphProcs", ["call", "field", ["text", "unverified"], ["text", "{"]], ["call", "field", ["text", "unverified"], 0]),
            ("readPure", ["call", "nextToken", "cursor", "currentToken"], ["+", ["at", "cursor", 0], 1]),
            ("readPure", ["call", "graphFn", 0], ["call", "graphFn", 1]),
            ("readPure", [["readWord"], "while", ["call", "readWord", ["text", ","]], [[["graphFn"], "do", ["call", "graphFn", 1]]]],
             [["readWord"], "while", ["call", "readWord", ["text", ","]], [[["graphFn"], "do", ["call", "graphFn", 0]]]]),
            ("readPure", ["text", "unverified"], ["text", "intent"]),
            ("graphFn", ["call", "typeToken", "currentToken", "json", ["text", "allows"]], 0),
            ("graphFn", ["text", "i32"], ["text", "i64"]),
            ("graphFn", ["call", "readIntent", "s", "json"], ["call", "readIntent", "s", 1]),
            ("readIntent", ["call", "readWord", ["text", "null"]], 1),
            ("readIntent", ["call", "readWord", ["text", "requires"]], 0),
            ("readIntent", ["call", "bounds", "s", 0], ["call", "bounds", "s", 1]),
            ("procBlock", ["call", "tokenKind", "ahead"], ["call", "tokenKind", ["at", "currentToken", 0]]),
            ("procBlock", ["==", ["call", "tokenText", "ahead"], ["text", "["]], 0),
            ("procBlock", ["==", ["call", "tokenKind", ["at", "currentToken", 0]], 1], 1),
            ("procBlock", ["&&", ["!", "json"], ["==", "k", ["text", "do"]]], ["!", "json"]),
            ("procBlock", ["==", ["at", "op", ["at", "rhs", "i"]], ["text", "call"]], 1),
            ("graphFn", ["||", "skip", ["!", ["call", "readWord", ["text", "proc"]]]], "skip"),
            ("readFn", ["slice", "nodeCount", "f", 1], ["slice", "nodeCount", 0, 1]),
            ("readFn", ["slice", "nodeLine", ["*", "f", 32], 32], ["slice", "nodeLine", "f", 32]),
            ("readFn", ["!", "i"], ["<", "i", 0]),
            ("readFn", ["call", "error", ["text", "limit"]], ["call", "put", ["text", "limit"]]),
            ("readFn", ["at", "nodeLine", "i"], ["at", "nodeLine", 0]),
            ("graphFn", ["call", "readFn", "f", "json"], ["call", "readFn", "f", 1]),
            ("graphFn", ["==", ["at", "updateSize", "s"], 1], 0),
            ("graphFn", [["readClause", "s"], "while", ["call", "readClause", "s"], []], [["readClause", "s"], "while", 0, []]),
            ("graphFn", ["call", "typeToken", "currentToken", 1, ["text", "updates"]], 0),
            ("readWord", ["call", "tokenKind", ["at", "currentToken", 0]],
             ["call", "tokenKind", ["at", "tokens", ["at", "cursor", 0]]]),
            ("readWord", ["call", "nameStep", "used", ["call", "byte", ["call", "tokenText", ["at", "currentToken", 0]], "used"], 1],
                         ["call", "nameStep", "used", ["call", "byte", ["call", "tokenText", ["at", "currentToken", 0]], "used"], 0]),
            ("readWord", [">=", "used", 0], [">", "used", 0]),
            ("readWord", ["call", "wordError", "value"], ["text", "unexpected-eof"]),
            ("readWord", ["at", "wire", 0], 0),
            ("need", ["call", "readWord", "s"], ["call", "readWord", -2]),
            ("field", ["call", "need", "lead"], ["call", "need", -1]),
            ("lex", ["call", "nameStep", "used", ["call", "byte", "src", "i"], 0],
                    ["call", "nameStep", "used", ["call", "byte", "src", "a"], 0]),
            ("lex", ["+", "a", "used"], ["+", "a", 1]),
            ("lex", ["call", "scanKind", "c"], 4),
            ("lex", ["call", "documentMode", "mode", "c"], ["call", "documentMode", 0, "c"]),
            ("lex", ["call", "symbolWidth", "c", ["call", "byte", "src", "i"], "mode"],
             ["call", "symbolWidth", "c", ["call", "byte", "src", "i"], 1]),
            ("lex", ["+", "i", "step"], ["+", "i", 1]),
            ("lex", ["+", "decoded", 1], "decoded"),
            ("lex", ["+", "a", "width"], ["+", "a", 1]),
            ("memberPath", ["call", "memberLength", "name", "baseline"], ["call", "memberLength", "name", 0]),
            ("memberPath", ["call", "byte", "name", "i"], ["call", "byte", "directory", "i"]),
            ("memberPath", ["call", "memberStep", "first", ["call", "byte", "name", "i"]],
                           ["call", "memberStep", 0, ["call", "byte", "name", "i"]]),
            ("memberPath", [">=", "first", 0], [">", "first", 0]),
            ("memberPath", ["call", "put", "directory"], ["call", "put", "name"]),
            ("manifest", ["call", "part", "root", 0, "prefix"], ["call", "part", "root", 0, 0]),
            ("manifest", ["call", "memberPath", "directory", ["call", "readWord", -1], 1],
                         ["call", "memberPath", "directory", ["call", "readWord", -1], 0]),
            ("loadProgram", ["at", "tokens", 0], ["at", "tokens", 1]),
            ("loadProgram", ["at", "tokens", "next"], ["at", "tokens", "end"]),
            ("loadProgram", ["at", "tokens", ["at", "tails", "j"]], ["at", "tokens", "j"]),
            ("loadProgram", ["+", "end", 1], "end"),
            ("loadProgram", ["call", "graphProcs", ["at", "wire", 0]], ["call", "graphProcs", 0]),
            ("graphProcs", ["call", "readProcs", 0], ["call", "readProcs", 1]),
            ("graphProcs", ["call", "readProcs", 1], ["call", "readProcs", 0]),
            ("graphProcs", [">", ["at", "size", "b"], 1048576], 0),
            ("graphProcs", ["call", "need", ["text", "unverified"]], ["call", "need", ["text", "fn"]]),
            ("readProcs", ["call", "graphBlock", 0, 0], ["call", "graphBlock", 0, 1]),
            ("graphFn", ["call", "graphBlock", 0, 1], ["call", "graphBlock", 0, 0]),
            ("graphBlock", ["&&", "safe", ["!", "depth"]], "safe"),
            ("graphBlock", ["call", "readWord", ["text", "invariant"]], 1),
            ("graphBlock", ["||", "json", ["call", "readWord", ["text", "else"]]], "json"),
            ("graphBlock", ["at", "rankDeps", "i"], ["at", "invDeps", "i"]),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_token_storage(changed, buffers), name + ": incorrect packed token access")
        for needle, replacement in [
            (["+", "signs", 1], ["+", "signs", 2]),
            (["at", "val", "atom"], ["at", "val", "common"]),
            (["==", "m", "coefficient"], ["!=", "m", "coefficient"]),
        ]:
            changed = mutate_body("isolate", needle, replacement)
            rejects(lambda: check_coefficient(changed), "incorrect literal coefficient")
        for name, needle, replacement in [
            ("edges", ["slice", "edgeIndex", "name", 1], ["slice", "edgeIndex", "i", 1]),
            ("edges", ["at", "edgeWindow", 0], ["at", "edgeWindow", 1]),
            ("has", ["at", "edgeWindow", "owner"], ["at", "edgeWindow", 0]),
            ("has", ["slice", "edgeIndex", ["at", "edge", "stop"], 1], ["slice", "edgeIndex", "name", 1]),
            ("has", ["call", "indexedEdge", ["at", "edgeIndex", "name"], "owner", "list", "edgeWindow", "d", "stop"],
                    ["call", "indexedEdge", ["at", "edgeIndex", "name"], 1, "list", "edgeWindow", "d", "stop"]),
            ("edges", ["at", "seen", "i"], ["at", "seen", "base"]),
            ("has", ["call", "scanEdge", "list", "d", ["at", "edge", "d"], "name", ["at", "seen", "d"], ["at", "edgeWindow", "owner"]],
                    ["call", "scanEdge", "list", "d", ["at", "edge", "d"], 0, ["at", "seen", "d"], ["at", "edgeWindow", "owner"]]),
            ("has", ["at", "seen", "d"], ["at", "seen", 0]),
            ("has", ["call", "edgeStart", "d", "list"], ["call", "edgeStart", "d", 1]),
            ("has", ["<", "hit", 0], ["<=", "hit", 0]),
            ("has", ["call", "edgeFault", "hit"], ["text", "missing-dependency"]),
            ("has", ["?:", "name", "name", ["at", "edge", "k"]], "name"),
            ("context", ["call", "has", ["at", "uses", "i"], "name", 1, -1, 1],
                        ["call", "has", ["at", "uses", "i"], "name", 1, 1, 1]),
            ("bindFlow", ["call", "has", "list", "subject", "at", 1, 0],
                         ["call", "has", "list", "subject", "at", -1, 0]),
            ("resolve", ["call", "has", ["at", "uses", "s"], 0, ["at", "intentLine", "s"], 0, 1],
             ["call", "has", ["at", "uses", "f"], 0, ["at", "intentLine", "s"], 0, 1]),
            ("checkProcs", ["call", "has", ["at", "uses", "f"], 0, ["at", "fnLine", "f"], 0, 1],
             ["call", "has", 0, 0, ["at", "fnLine", "f"], 0, 1]),
            ("checkBlock", ["call", "has", ["at", "deps", "i"], 0, ["at", "stLine", "i"], 0, 0],
             ["call", "has", ["at", "deps", "f"], 0, ["at", "stLine", "i"], 0, 0]),
            ("bindFlow", ["call", "has", "list", 0, "at", 0, 0],
             ["call", "has", 0, 0, "at", 0, 0]),
            ("bindFlow", ["at", "deps", "i"], ["at", "deps", "f"]),
            ("bindFlow", ["-", -1, ["at", "rankDeps", "i"]], ["-", -1, ["at", "invDeps", "i"]]),
            ("bindFlow", ["?:", ["==", "width", -1048577], "i", 0], 0),
            ("checkProcExpr", ["?:", "writing", 2, 1], ["?:", "writing", 1, 2]),
            ("bindBuffers", ["?:", ["at", "updateCount", "p"], 3, 1],
             ["?:", ["at", "updateCount", "p"], 2, 1]),
            ("bindBuffers", ["call", "has", ["at", "uses", "f"], "name", ["at", "loc", "a"], 1, 1],
             ["call", "has", "d", "name", ["at", "loc", "a"], 1, 0]),
            ("summarize", ["at", "edgeMode", "d"], ["at", "edgeMode", "b"]),
            ("effectRecord", ["?:", "s", "s", "f"], "f"),
            ("effectRecord", ["at", "exempt", "f"], ["at", "exempt", "s"]),
            ("effectRecord", ["||", "plain", "s"], "s"),
            ("effectRecord", ["at", "updateCount", ["+", ["*", "s", 8], "j"]], ["at", "updateCount", "j"]),
            ("effectRecord", ["call", "argumentLabel", ["at", "local", ["+", ["*", "f", 64], "j"]], "listed", 0, 1], 0),
            ("effectRecord", ["at", "local", ["+", ["*", "f", 64], "j"]], ["at", "local", "j"]),
            ("effectRecord", ["at", "edgeMode", "dep"], ["at", "edgeMode", "b"]),
            ("effectRecord", ["call", "showEffects", 0], ["call", "showEffects", "f"]),
            ("effectRecord", ["?:", ["==", "mode", 3], ["call", "showEffects", "f"], 0], 0),
            ("effectRecord", ["at", "seen", "d"], ["at", "seen", "f"]),
            ("sortFn", ["at", "intentIndex", ["at", "edge", "d"]], ["at", "intentIndex", "d"]),
            ("sortFn", ["at", "intentName", ["at", "seen", "d"]], ["at", "intentName", "f"]),
            ("sortFn", ["at", "impl", ["at", "seen", "d"]], ["at", "impl", "f"]),
            ("sortFn", ["at", "peakCells", "g"], ["at", "cellsUsed", "g"]),
            ("sortFn", ["slice", "peakCells", ["at", "visitParent", "f"], 1], ["slice", "peakCells", 0, 1]),
            ("sortFn", ["slice", "schedule", ["at", "scheduled", 0], 1], ["slice", "schedule", "f", 1]),
            ("sortFn", ["at", "cellsUsed", "f"], ["at", "cellsUsed", 0]),
            ("effectRecord", ["at", "peakCells", "f"], ["at", "cellsUsed", "f"]),
            ("bindFlow", ["slice", "cellsUsed", "f", 1], ["slice", "cellsUsed", 0, 1]),
            ("bindFlow", ["slice", "memOffset", "i", 1], ["slice", "memOffset", "f", 1]),
            ("visit", ["at", "seen", "d"], ["at", "seen", "i"]),
            ("visit", ["call", "visit", "f", "parent", "placed"], ["call", "visit", "f", "parent", 0]),
            ("visit", ["at", "wave", "parent"], ["at", "wave", "i"]),
            ("visit", ["slice", "order", ["+", ["*", "f", 32], "placed"], 1],
             ["slice", "order", "placed", 1]),
            ("resolve", ["slice", "nameSlots", ["/", "key", 2], 1], ["slice", "nameSlots", "key", 1]),
            ("resolve", ["at", "splitSlot", "f"], ["at", "splitSlot", 0]),
            ("resolve", ["at", "wave", "n"], ["at", "wave", "i"]),
            ("resolve", ["at", "declSlot", "j"], ["at", "declSlot", 0]),
            ("verifyOne", ["at", "splitSlot", "f"], ["at", "splitSlot", 0]),
            ("traceBlock", ["at", "splitSlot", "f"], ["at", "splitSlot", 0]),
            ("link", ["slice", "varHi", "d", 1], ["slice", "varHi", "p", 1]),
            ("link", ["at", "paramUnit", "p"], ["at", "paramUnit", "d"]),
            ("link", ["at", "upper", "p"], ["at", "lower", "p"]),
            ("link", ["slice", "local", ["*", "f", 64], 64], ["slice", "local", 0, 64]),
            ("bindName", ["call", "operatorType", ["?:", ["==", "k", ["text", "neg"]], 6, ["call", "graphTag", "k"]], "j", "bits"],
                         ["call", "operatorType", ["?:", ["==", "k", ["text", "neg"]], 6, ["call", "graphTag", "k"]], "bits", "j"]),
            ("bindName", ["slice", "orderedUse", "f", 1], ["slice", "orderedUse", 0, 1]),
            ("bindName", ["slice", "strings", 1, 1], ["slice", "strings", 2, 1]),
            ("bindName", ["?:", ["==", "form", -1], ["text", "i32"], "name"], "name"),
            ("bindName", ["*", "bits", 2], ["*", "bits", 1]),
            ("bindName", ["<", "category", 0], [">", "category", 0]),
            ("bindName", ["-", ["at", "count", "e"], ["==", "k", ["text", "slice"]]], ["at", "count", "e"]),
            ("bindName", ["&&", "bits", ["==", "form", 1]], 0),
            ("bindName", ["call", "viewSlot", ["at", "spec", "g"], "j",
                          ["at", "extent", ["call", "parameterRow", ["+", ["*", ["at", "spec", "g"], 8], "j"]]]], 0),
            ("bindName", ["call", "retSlot", ["at", "arity", "f"], ["at", "nodeCount", "f"]], 0),
            ("bindName", ["&&", ["==", "ctx", -1], ["==", "name", ["text", "result"]]], ["==", "name", ["text", "result"]]),
            ("bindName", ["at", "flowScope", 0], ["at", "arity", "f"]),
            ("bindName", ["!", "expected"], "expected"),
            ("bindName", ["call", "referenceMark", "ctx", ["!=", "g", 0], ["at", "slot", "e"]], 1),
            ("bindName", ["?:", ["<", "ctx", 0], ["-", -1, "ctx"], ["at", "nodeDeps", "ctx"]], ["at", "nodeDeps", "ctx"]),
            ("bindName", ["at", "intentName", ["at", "spec", "g"]], ["at", "intentName", ["at", "spec", "f"]]),
            ("bindName", ["==", ["at", "lengthName", "d"], ["at", "lengthName", "expected"]], 1),
            ("bindName", ["?:", "g", ["call", "viewSlot", ["at", "spec", "g"], "j",
                          ["at", "extent", ["call", "parameterRow", ["+", ["*", ["at", "spec", "g"], 8], "j"]]]], 0], 0),
            ("bindName", ["at", "extent", "expected"], ["at", "extent", "d"]),
            ("bindName", ["at", "varHi", "expected"], ["at", "varHi", "d"]),
            ("bindName", ["call", "bindWriteCall", "e", ["at", "spec", "g"]], 0),
            ("bindName", ["at", "declSlot", ["at", "slot", "e"]], ["at", "declSlot", 0]),
            ("bindName", ["at", "accessState", ["at", "slot", "e"]], 0),
            ("readProcs", ["slice", "nameSlots", ["/", "key", 2], 1], ["slice", "nameSlots", 0, 1]),
            ("readProcs", ["slice", "arity", "f", 1], ["slice", "arity", 0, 1]),
            ("readProcs", ["!", "p"], 0),
            ("readProcs", ["at", "argLine", "p"], ["at", "argLine", ["%", "p", 8]]),
            ("readProcs", ["%", "p", 8], ["%", "p", 7]),
            ("checkProcs", ["slice", "nameSlots", ["/", "key", 2], 1], ["slice", "nameSlots", 0, 1]),
            ("checkProcs", ["at", "local", ["+", ["*", "f", 64], "j"]], ["at", "local", "j"]),
            ("checkProcs", ["at", "varLine", "i"], ["at", "stLine", "i"]),
            ("checkProcs", ["<", "i", "stop"], ["<=", "i", "stop"]),
            ("checkProcs", ["<", ["-", "stop"], ["at", "nf", 0]], 1),
            ("checkProcs", ["?:", "contracted", ["at", "spec", "f"], "f"], "f"),
            ("checkProcs", ["call", "checkBlock", "f", "i", ["at", "arity", "f"]],
                           ["call", "checkBlock", "f", 0, ["at", "arity", "f"]]),
            ("checkProcs", ["-", ["+", ["at", "arity", "f"], ["at", "nodeCount", "f"]], "contracted"], ["at", "arity", "f"]),
            ("checkBlock", ["&&", ["call", "checkBlock", "f", ["at", "no", "i"], "n"], "left"],
                           ["&&", "left", ["call", "checkBlock", "f", ["at", "no", "i"], "n"]]),
            ("checkBlock", ["text", "reserved"], ["text", "duplicate"]),
            ("bindFlow", ["slice", "varSlot", "i", 1], ["slice", "varSlot", 0, 1]),
            ("bindFlow", ["slice", "varHi", "i", 1], ["slice", "varLo", "i", 1]),
            ("bindFlow", ["!=", "invalid", ["text", ""]], 0),
            ("bindFlow", ["?:", "transfer", "value", ["at", "lhs", "i"]], "value"),
            ("bindFlow", ["slice", "target", "l", 1], ["slice", "target", "value", 1]),
            ("bindFlow", ["&&", "transfer", ["at", "target", "l"]], "transfer"),
            ("bindFlow", ["call", "bindingFault", "fault"], ["call", "bindingFault", 1]),
            ("bindFlow", ["?:", "n", ["text", "zero-initializer"], ["text", "duplicate"]],
                         ["?:", "n", ["text", "duplicate"], ["text", "zero-initializer"]]),
            ("bindFlow", ["==", "k", ["text", "seal"]], 1),
            ("bindFlow", ["call", "localGate", "writeRoot", "i", "k", "width", ["at", "op", "l"]],
                         ["call", "localGate", "writeRoot", "i", "k", "width", ["text", "id"]]),
            ("checkBlock", ["call", "writeGate", "writeRoot", "i", "k", 0, ["==", ["at", "op", "l"], ["text", "id"]], 1],
                           ["call", "writeGate", "writeRoot", "i", "k", 0, ["==", ["at", "op", "l"], ["text", "id"]], 0]),
            ("bindFlow", ["?:", ["==", "width", -1048577], ["at", "slot", "value"], "i"], "i"),
            ("bindFlow", ["slice", "cellsUsed", "f", 1], ["slice", "cellsUsed", 0, 1]),
            ("checkBlock", [">=", "n", 64], [">", "n", 64]),
            ("bindFlow", ["at", "nameSlots", ["/", "subject", 2]], ["at", "nameSlots", 1]),
            ("checkProcExpr", ["at", "nameSlots", ["/", "name", 2]], ["at", "nameSlots", 1]),
            ("bindFlow", ["at", "nameSlots", ["/", "key", 2]], ["at", "nameSlots", 1]),
            ("bindFlow", ["at", "arity", "f"], "n"),
            ("bindFlow", ["call", "has", "list", "key", "at", 1, 0],
                         ["call", "has", "list", "key", "at", 0, 0]),
            ("context", ["call", "emitWaves", "f", 0], ["call", "emitWaves", "f", 1]),
            ("showC", ["call", "emitWaves", "f", 1], ["call", "emitWaves", "f", 0]),
            ("showC", ["at", "exempt", "f"], 0),
            ("showC", ["call", "moduleSignature", "f", 1], ["call", "moduleSignature", "f", 2]),
            ("showC", ["?:", "concurrent", ["+", ["*", "f", 32], "j"],
                       ["at", "order", ["+", ["*", "f", 32], "j"]]], ["+", ["*", "f", 32], "j"]),
            ("showC", ["call", "bindingText", ["text", "0123456789"], "idx", "text", "concurrent"],
                      ["call", "bindingText", ["text", "0123456789"], "idx", "text", 1]),
            ("showC", ["call", "retSlot", "args", "nodes"], "nodes"),
            ("showC", ["%", "n", 32], ["%", "n", 31]),
            ("showC", ["<", ["+", "j", 1], "nodes"], ["<=", ["+", "j", 1], "nodes"]),
            ("emitWaves", [[], "var", "level", 1], [[], "var", "level", 0]),
            ("emitWaves", ["+", "width", 1], ["+", "width", 2]),
            ("emitWaves", ["at", "nodeName", "i"], ["at", "nodeName", "first"]),
            ("emitWaves", ["at", "nodeExpr", "i"], ["at", "nodeExpr", "first"]),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_edge_index(changed), name + ": incorrect dependency list")
        for name, needle, replacement in [
            ("runPure", ["+", "offset", "idx"], "offset"),
            ("runPure", [">", ["call", "len", "inputText"], 4096], 0),
            ("emitModule", ["-", "mode", 1], "mode"),
            ("emitModule", ["call", "boundary", "f", "abi"], ["call", "boundary", "f", "cmd"]),
            ("runPure", ["at", "updateCount", "p"], ["at", "updateCount", 0]),
            ("emitModule", ["at", "writeCount", "s"], ["at", "writeCount", "f"]),
            ("emitModule", ["||", "cmd", ["at", "reached", "g"]], ["at", "reached", "g"]),
            ("emitModule", ["&&", ["==", "mode", 2], ["==", "g", "f"]], ["==", "mode", 2]),
            ("emitModule", ["text", "v0,v1,v2,v3,v4,v5,v6,v7"], ["text", "v1,v0,v2,v3,v4,v5,v6,v7"]),
            ("emitModule", ["&&", "cmd", ["!", "writes"]], ["!", "writes"]),
            ("emitModule", ["+", "cmd", 2], ["+", "cmd", 1]),
            ("emitModule", ["at", "extent", ["call", "parameterRow", "p"]], ["at", "extent", "p"]),
            ("emitModule", ["at", "updateCount", "p"], ["at", "updateCount", "i"]),
            ("boundary", ["call", "textInput", ["text", "0123456789"], "j", 4],
                          ["call", "textInput", ["text", "0123456789"], "j", 5]),
            ("boundary", ["call", "numberInput", ["text", "0123456789"], "j", "width", ["at", "updateCount", "p"], "mode"],
                         ["call", "numberInput", ["text", "0123456789"], "j", "width", ["at", "updateCount", "j"], "mode"]),
            ("boundary", ["call", "moduleSignature", "f", 2], ["call", "moduleSignature", "f", 1]),
            ("emitModule", ["text", ", {{0}}" * 8], ["text", ", {{0}}" * 7]),
            ("boundary", ["!", "raw"], 0),
            ("boundary", ["text", "+j"], ["text", ""]),
            ("boundary", ["call", "boundOperator", ["text", "0123456789"], "j", "width", "mode", 1],
                         ["call", "boundOperator", ["text", "0123456789"], "j", "width", "mode", 0]),
            ("boundary", ["call", "showNumber", ["at", "lower", "p"], 2, ["text", SIGNED_PAIRS]],
                         ["call", "showNumber", ["at", "upper", "p"], 2, ["text", SIGNED_PAIRS]]),
            ("boundary", ["call", "rangeGuard", ["at", "lower", "p"], ["at", "upper", "p"]], 0),
            ("emitModule", ["call", "showExpr", ["at", "pre", "s"], 2], ["call", "put", 0]),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_argument_layout(changed, graph["functions"]), name + ": invalid argument selection")
        for name, needle, replacement in [
            ("readClause", ["slice", "updateCount", "p", 1], ["slice", "updateCount", 0, 1]),
            ("readClause", ["slice", "parameter", ["*", "s", 8], 8], ["slice", "parameter", "s", 8]),
            ("readClause", ["<", ["at", "updateSize", "s"], 16], 1),
            ("checkPath", ["slice", "remainingWrites", "j", 1], ["slice", "remainingWrites", 0, 1]),
            ("proveBlock", ["call", "checkStore", "i", "v", 0, 0, 0, 0], ["call", "checkStore", "i", "v", "i", 0, 0, 0]),
            ("checkStore", ["call", "writeBorrow", "i", "d", "x", "binding"], 1),
            ("checkStore", ["call", "nextIndex", ["at", "regionCount", 1], 32768], ["at", "regionCount", 1]),
            ("checkStore", ["slice", "regionCount", 1, 1], ["slice", "regionCount", 0, 1]),
            ("checkStore", ["slice", "lastStore", "d", 1], ["slice", "lastStore", "i", 1]),
            ("checkStore", ["==", "ok", 1], ["!=", "ok", 0]),
            ("checkStore", ["?:", "ok", ["text", "proof-budget"], ["text", "update-multiple"]], ["text", "proof-budget"]),
            ("applyUpdate", ["call", "viewOffset", ["at", "env", ["+", "base", ["%", "d", 8]]]], 0),
            ("applyUpdate", ["<", "pass", ["*", 2, "total"]], ["<", "pass", "total"]),
            ("applyUpdate", ["<", "pass", "total"], ["<", "pass", ["-", "total", 1]]),
            ("applyUpdate", ["call", "updateSlot", "s", "pass", "total"], ["call", "updateSlot", "s", 0, "total"]),
            ("applyUpdate", ["call", "parameterRow", ["at", "updateParam", "u"]], ["at", "updateParam", "u"]),
            ("proveUpdate", ["call", "applyUpdate", 0, "s", 0], ["call", "applyUpdate", 0, "s", 1]),
            ("applyUpdate", ["at", "target", ["at", "child", ["call", "childEdge", "e", ["%", "d", 8]]]], ["at", "target", "e"]),
            ("havocBlock", ["at", "target", "ref"], ["at", "target", "e"]),
            ("havocBlock", ["at", "slot", "idx"], ["-", "p", ["*", "s", 8]]),
            ("havocBlock", ["-", "p", ["*", "s", 8]], ["at", "slot", "idx"]),
            ("bindWriteCall", ["at", "writeSite", "e"], ["at", "writeSite", "i"]),
            ("bindFlow", ["at", "accessState", ["at", "slot", "l"]], ["at", "accessState", 0]),
            ("bindFlow", ["?:", ["at", "extent", ["at", "target", "l"]], ["at", "target", "l"], 0], ["at", "target", "l"]),
            ("bindFlow", ["?:", "d", ["at", "loc", "l"], "at"], "at"),
            ("bindWriteCall", ["at", "rhs", ["at", "writeRoot", 0]], "e"),
            ("bindWriteCall", ["at", "updateCount", ["call", "formalPosition", "d"]], ["at", "updateCount", "p"]),
            ("bindWriteCall", ["at", "varHi", ["call", "parameterRow", "p"]], ["at", "varHi", "d"]),
            ("bindWriteCall", ["?:", "allowed", ["text", "array-range"], ["text", "read-only"]], ["text", "array-range"]),
            ("bindWriteCall", ["!=", "allowed", 1], ["!", "allowed"]),
            ("bindWriteCall", ["<", "p", ["+", ["*", "s", 8], ["at", "inputs", "s"]]], ["<", "p", ["*", "s", 8]]),
            ("bindWriteCall", ["at", "op", "argNode"], ["text", "slice"]),
            ("bindWriteCall", ["+", ["*", "e", 8], ["%", "p", 8]], ["+", ["*", "e", 8], 0]),
            ("bindBranches", ["call", "loopPlan", "prior", ["at", "loanCount", 0], "left"],
                             ["call", "loopPlan", "prior", "prior", "left"]),
            ("symbolic", ["==", ["at", "slot", "e"], 2], ["==", ["at", "slot", "e"], 1]),
            ("symbolic", ["==", "demand", 2], ["==", "demand", 1]),
            ("symbolic", ["==", "k", ["text", "call"]], ["==", "k", ["text", "=="]]),
            ("symbolic", ["<", "probe", 0], [">", "probe", 0]),
            ("symbolic", ["call", "symbolic", "e", 0, 0], ["call", "symbolic", "e", 0, 2]),
            ("symbolic", ["at", "op", ["at", "child", ["+", ["*", "e", 8], 1]]],
                         ["at", "op", ["at", "child", ["*", "e", 8]]]),
            ("symbolic", ["&&", "demand", ["!", "probe"]], "demand"),
            ("symbolic", ["==", "truth", 2], ["!=", "truth", 2]),
            ("symbolic", ["call", "knownOrder", "x", "y", 0], ["call", "knownOrder", "y", "x", 0]),
            ("proveLoop", ["call", "symbolic", ["at", "rhs", "i"], 0, 2], 1),
            ("proveLoop", ["slice", "regionCount", 2, 1], ["slice", "regionCount", 1, 1]),
            ("proveLoop", ["at", "loopKind", "i"], ["at", "loopKind", 0]),
            ("proveLoop", ["-", "remaining", 1], ["+", "remaining", 1]),
            ("proveLoop", ["==", "turn", 1], ["==", "turn", 2]),
            ("proveLoop", ["<", "turn", 0], ["<", "turn", -1]),
            ("proveLoop", ["call", "compareValues", "next", "before", 1, "at", 0, 0],
                          ["call", "compareValues", "before", "next", 1, "at", 0, 0]),
            ("proveLoop", ["call", "proveBlock", ["at", "yes", "i"]], ["call", "proveBlock", ["at", "no", "i"]]),
            ("havocBlock", ["at", "updateIndex", "u"], ["at", "updateIndex", "k"]),
            ("havocBlock", ["at", "lower", "formal"], ["at", "lower", "p"]),
            ("havocBlock", ["at", "upper", "formal"], ["at", "upper", "argIndex"]),
            ("havocBlock", ["&&", "offset", ["==", ["at", "op", "idx"], ["text", "id"]]], "offset"),
            ("havocBlock", [">=", "argIndex", 0], [">", "argIndex", 0]),
            ("havocBlock", ["+", ["*", "s", 8], "argIndex"], "argIndex"),
            ("havocBlock", ["!=", "u", 0], 1),
            ("havocBlock", ["at", "varHi", "src"], ["at", "varLo", "src"]),
            ("havocBlock", ["at", "high", ["at", "slot", "key"]], ["at", "low", ["at", "slot", "key"]]),
            ("havocBlock", ["slice", "regionHistory", ["at", "regionCount", 0], 1], ["slice", "regionHistory", 0, 1]),
            ("havocBlock", [">=", "offset", 0], [">", "offset", 0]),
            ("havocBlock", ["-", "offset", 1], 0),
            ("havocBlock", ["?:", "offset", 1, "width"], "width"),
            ("havocBlock", ["at", "target", "key"], ["at", "target", "ref"]),
            ("havocBlock", ["/", "span", 2097152], ["%", "span", 2097152]),
            ("havocBlock", ["%", "span", 2097152], ["/", "span", 2097152]),
            ("storedCell", ["call", "historyParent", "i", "entry"], ["call", "historyPrevious", "entry"]),
            ("storedCell", ["at", "regionHistory", ["/", "window", 32768]], ["at", "regionHistory", 0]),
            ("storedCell", ["at", "stores", "i"], ["at", "stores", 1]),
            ("storedCell", ["call", "walkStep", "steps", "window", "regionCount", "i"],
                           ["call", "walkStep", "steps", -1, "regionCount", "i"]),
            ("storedCell", ["call", "maskMatch", ["at", "lo", "x"], ["at", "hi", "x"], "entry"], 0),
            ("storedCell", ["call", "historyFirst", "entry"], ["call", "historySecond", "entry"]),
            ("storedCell", ["<", "match", 0], [">", "match", 0]),
            ("sameTermOperand", ["==", "request", -2], ["==", "request", -1]),
            ("sameTermOperand", ["*", 4, ["at", "disjointCount", 0]], ["*", 2, ["at", "disjointCount", 0]]),
            ("sameTermOperand", ["?:", ["%", "remaining", 2], "b", "a"], ["?:", ["%", "remaining", 2], "a", "b"]),
            ("sameTermOperand", ["call", "pairTarget", "disjointLeft", "disjointRight", "remaining"],
                                ["call", "pairTarget", "disjointRight", "disjointLeft", "remaining"]),
            ("sameTermOperand", ["<", "remaining", 0], ["<=", "remaining", 0]),
            ("applyUpdate", ["at", "plannedValue", "k"], ["at", "plannedValue", 0]),
            ("applyUpdate", ["at", "plannedKey", "k"], ["at", "plannedKey", 0]),
            ("applyUpdate", ["%", "u", 16], ["%", "u", 8]),
            ("applyUpdate", ["+", "pass", 1], ["+", "pass", 2]),
            ("applyUpdate", ["at", "writeSite", "e"], 0),
            ("proveUpdate", ["at", "stores", ["call", "storeIndex", "id"]], ["at", "stores", "id"]),
            ("proveUpdate", ["/", "id", 32768], ["%", "id", 32768]),
            ("proveUpdate", ["%", "p", 8], 0),
            ("proveUpdate", [["updateHead", "p"], "var", "id", ["at", "updateHead", ["%", "p", 8]]],
                            [[], "var", "id", 1]),
            ("proveUpdate", [">", "id", 32768], 0),
            ("proveUpdate", ["<", ["/", "pass", 16], "total"], 0),
            ("proveUpdate", ["<=", ["/", "pass", 16], "total"], ["<", ["/", "pass", 16], "total"]),
            ("proveUpdate", ["call", "updateCheck", "s", ["/", "pass", 16], "h", "total"], "pass"),
            ("proveUpdate", ["call", "nextUpdateCheck", ["/", "pass", 16], "h"], ["+", "pass", 16]),
            ("proveUpdate", [[], "var", "pass", 16], [[], "var", "pass", 32]),
            ("proveUpdate", ["slice", "remainingWrites", 0, 8], ["slice", "remainingWrites", 1, 8]),
            ("proveUpdate", ["slice", "updateCount", "start", 8], ["slice", "updateCount", 0, 8]),
            ("proveUpdate", ["call", "parameterRow", "start"], "start"),
            ("proveUpdate", ["at", "parameter", "missing"], ["at", "parameter", "start"]),
            ("proveUpdate", ["call", "updateRow", "s", "h"], "u"),
            ("proveUpdate", ["-", "id"], "id"),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_write_history(changed), name + ": invalid update proof")
        pre = ["at", "pre", "s"]
        evaluated = ["call", "evaluateGuard", pre]
        accepted = ["at", "evalValue", pre]
        for name, needle, replacement in [
            ("evaluateGuard", ["at", "evalValue", "earlier"], ["at", "evalValue", "e"]),
            ("evaluateGuard", ["==", "k", ["text", "&&"]], ["==", "k", ["text", "||"]]),
            ("evaluateGuard", ["+", "resumeAt", 1], "resumeAt"),
            ("entryWitness", ["call", "equationFact", ["at", "choiceKind", "b"], ["at", "direction", "b"]], 1),
            ("entryWitness", ["call", "projectEquations", "a", "b", 0, "n"], ["call", "projectEquations", "a", "b", 2, "n"]),
            ("separateIndices", ["call", "equationFact", ["at", "choiceKind", "linked"], ["at", "direction", "linked"]], 0),
            ("evaluateGuard", ["call", "firstSample", "axisSource", "e"], 0),
            ("evaluateGuard", ["slice", "chosenCell", "address", 1], ["slice", "chosenCell", 0, 1]),
            ("evaluateGuard", ["at", "extent", "d"], 0),
            ("evaluateGuard", ["call", "mathOp", "k"], 0),
            ("evaluateGuard", ["!=", "k", ["text", "neg"]], 1),
            ("evaluateGuard", ["?:", "code", ["at", "evalValue", "e"], ["call", "applyValue", "e", 64]],
             ["at", "evalValue", "e"]),
            ("evaluateGuard", ["!", "valid"], 0),
            ("evaluateGuard", [["evalValue", "e", "prior"], "set", ["at", "evalValue", "e"], "prior"],
             [["evalValue", "e"], "set", ["at", "evalValue", "e"], 0]),
            ("evaluateGuard", ["call", "applyValue", "e", 64], ["call", "applyValue", "e", 0]),
            ("confirmEntry", ["&&", evaluated, accepted], ["||", evaluated, accepted]),
            ("confirmEntry", ["==", ["at", "formKind", "indexRow"], ["text", "ends"]], 1),
            ("confirmEntry", ["at", "formA", "indexRow"], ["at", "formB", "indexRow"]),
            ("confirmEntry", ["at", "hi", "endRow"], ["at", "hi", "beginRow"]),
            ("confirmEntry", ["+", "index", ["call", "len", "patch"]], ["+", "index", 1]),
            ("confirmEntry", [">=", "index", 0], 1),
            ("confirmEntry", ["call", "literalId", "sample", "sample", ["at", "strings", 1]], 0),
            ("confirmEntry", ["call", "textBytes", "sample"], "sample"),
            ("confirmEntry", ["call", "knownOrder", "orderRow", ["at", "termValue", "q"], 0],
                             ["call", "knownOrder", ["at", "termValue", "q"], "orderRow", 0]),
            ("confirmEntry", ["+", ["call", "len", "best"], "strict"], ["call", "len", "best"]),
            ("entryWitness", ["&&", "changed", ["call", "confirmEntry", "n", "s", 0]], "changed"),
            ("entryWitness", ["call", "trialProduct", "endpoint", "d"], ["*", "endpoint", "d"]),
            ("entryWitness", ["call", "trialPart", "floorValue", "divisor", 1], 0),
            ("entryWitness", ["at", "identity", ["at", "termA", "childPos"]], ["at", "termA", "childPos"]),
            ("entryWitness", ["at", "termB", "digitHead"], ["at", "termB", "childPos"]),
            ("entryWitness", ["slice", "termChain", "childPos", 1], ["slice", "termChain", "digitHead", 1]),
            ("entryWitness", ["slice", "termChain", "digitHead", 1], ["slice", "termTrial", "digitHead", 1]),
            ("entryWitness", ["<", "d", 0], [">", "d", 0]),
            ("entryWitness", ["call", "orientTrial", ["at", "termTrial", "childPos"], "reverse"], 0),
            ("entryWitness", ["call", "max", "firstDigit", "endpoint"], "endpoint"),
            ("entryWitness", [">=", "digitHead", 0], [">", "digitHead", 0]),
            ("entryWitness", ["at", "termTrial", ["-", "parent", 1]], ["at", "termTrial", "i"]),
            ("entryWitness", ["slice", "axisMin", "single", 1], ["slice", "axisMax", "single", 1]),
            ("entryWitness", ["?:", ["<", "single", 0], "j", 16], "j"),
            ("entryWitness", ["!=", ["call", "sign", "v"], "side"], 1),
            ("entryWitness", ["call", "trialMove", "v", "side", "span", "width"],
                             ["call", "trialMove", "v", "side", "width", "span"]),
            ("entryWitness", ["call", "trialResidual", "v", "prior", "moved", "span", "width"],
                             ["call", "trialResidual", "v", "moved", "prior", "span", "width"]),
            ("entryWitness", ["&&", "peerEdge", ["<", "i", "terms"]], ["<", "i", ["-", "terms", 1]]),
            ("entryWitness", ["slice", "axisOffset", "trialPos", 1], ["slice", "axisMin", "trialPos", 1]),
            ("entryWitness", ["!", ["at", "orderDir", "peerEdge"]], 1),
            ("entryWitness", ["&&", "adjusted", ["call", "confirmEntry", "n", "s", 0]], "adjusted"),
            ("entryWitness", ["call", "alignTrial", ["slice", "axisBase", "j", 1], ["at", "axisCeil", "j"], "point", "adjusted"],
             ["call", "alignTrial", ["slice", "axisCeil", "j", 1], ["at", "axisCeil", "j"], "point", "adjusted"]),
            ("entryWitness", ["?:", "first", "right", "left"], ["?:", "first", "left", "right"]),
            ("entryWitness", ["call", "separateIndices", "n"], ["call", "separateIndices", 0]),
            ("entryWitness", ["slice", "axisMax", "j", 1], ["slice", "axisMax", 0, 1]),
            ("entryWitness", ["<", "j", 16], ["<", "j", 15]),
            ("entryWitness", ["slice", "delta", ["*", "i", 16], 16], ["slice", "delta", 0, 16]),
            ("separateIndices", ["slice", "delta", ["*", "indexRow", 16], 16], ["slice", "delta", 0, 16]),
            ("separateIndices", ["call", "excludeOffset", "span", "width", "gap", ["at", "axisOffset", "j"],
                                 ["at", "axisMin", "j"]], 0),
            ("checkPath", ["call", "interval", ["at", "low", "j"], ["at", "high", "j"], 1],
                          ["call", "interval", ["at", "low", "j"], ["at", "high", "j"], 0]),
            ("checkPath", ["call", "propagateEntry", ["at", "axes", 0], ["at", "intentLine", "s"]], 1),
            ("checkPath", ["!=", ["at", "witness", 0], 1], ["==", ["at", "witness", 0], 1]),
            ("verifyOne", ["!=", ["at", "witness", 0], 1], ["==", ["at", "witness", 0], 1]),
            ("verifyOne", ["at", "steps", 0], 0),
            ("verifyOne", ["slice", "lower", ["*", "s", 8], 8], ["slice", "upper", ["*", "s", 8], 8]),
            ("verifyOne", [">=", "idx", 0], [">", "idx", 0]),
            ("verifyOne", ["at", "extent", ["call", "parameterRow", "p"]], 0),
            ("verifyOne", ["at", "cut", "f"], ["at", "upper", "p"]),
            ("verifyOne", ["at", "upper", "p"], ["at", "high", "idx"]),
            ("verifyOne", ["slice", "low", "idx", 1], ["slice", "high", "idx", 1]),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_entry_witness(changed), name + ": unconfirmed entry witness")
        changed = mutate_body("propagateEntry", ["call", "textEndpoint", ["at", "lo", "x"], 0],
                              ["call", "textEndpoint", ["at", "lo", "x"], 1])
        rejects(lambda: check_propagation(changed), "propagateEntry: wrong string length bound")
        changed = mutate_body("propagateEntry", ["call", "inverseMode", ["at", "formKind", "root"]], 2)
        rejects(lambda: check_propagation(changed), "propagateEntry: assumed a product")
        changed = mutate_body("propagateEntry", ["<", "diff", 3], ["<=", "diff", 3])
        rejects(lambda: check_propagation(changed), "propagateEntry: inverted a length as a product")
        changed = mutate_body("propagateEntry", ["||", ["!", "descend"], "diff"], "diff")
        rejects(lambda: check_propagation(changed), "propagateEntry: repeat a nested inverse step")
        for name, needle, replacement in [
            ("storedCell", ["<", "window", 0], ["<=", "window", 0]),
            ("snapshotCell", ["call", "probeRead", "steps", "j", "readCount"],
             ["call", "probeRead", "steps", 0, "readCount"]),
            ("snapshotCell", ["!", "nextRead"], ["==", "nextRead", 1]),
            ("knownOrder", ["call", "chargeSteps", "steps", ["at", "orderCount", 0]],
             ["call", "chargeSteps", "steps", 0]),
            ("entryWitness", ["!", "paid"], ["!", "trialCharged"]),
            ("entryWitness", ["!", "trialCharged"], ["!", "charged"]),
            ("propagateEntry", ["!", "sweepCharged"], ["!", "charged"]),
            ("propagateEntry", ["call", "chargeSteps", "steps", 4], ["call", "chargeSteps", "steps", 0]),
            ("invoke", ["text", "runtime-budget"], ["text", "proof-budget"]),
            ("invoke", ["!", "resumeAt"], "resumeAt"),
            ("invoke", ["||", "e", "resumeAt"], "e"),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_step_meter(changed), name + ": missing or incorrect step charge")
        for name, needle, replacement in [
            ("checkPath", ["at", "direction", "otherId"], ["at", "direction", "factId"]),
            ("checkPath", ["<=", "otherId", ["at", "facts", 0]], ["<=", "otherId", ["at", "facts", 1]]),
            ("checkPath", ["call", "projectEquations", "factId", "otherId", 2, ["at", "axes", 0]], 0),
            ("projectEquations", ["==", "k", 2], ["==", "k", 0]),
            ("projectEquations", ["?:", "proof", 16, "n"], "n"),
            ("projectEquations", ["at", "axisRow", "j"], ["at", "axisRow", 0]),
            ("projectEquations", [">=", "j", "n"], [">", "j", "n"]),
            ("projectEquations", ["slice", "delta", ["*", "rowId", 16], 16], ["slice", "delta", 0, 16]),
            ("projectEquations", ["%", "right", "width"], 0),
            ("projectEquations", ["&&", ["!", "proof"], ["==", ["at", "axisMin", "j"], ["at", "axisMax", "j"]]], 1),
            ("projectEquations", ["slice", "residualRow", ["*", "used", 3], 3], ["slice", "residualRow", 0, 3]),
            ("projectEquations", ["==", "used", 3], [">", "used", 3]),
            ("projectEquations", ["call", "witnessProduct", "by", "u"], ["call", "witnessProduct", "bx", "u"]),
            ("projectEquations", ["call", "witnessProduct", "bx", "u"], ["call", "witnessProduct", "ay", "u"]),
            ("projectEquations", ["call", "witnessOffset", ["?:", "j", "second", "first"], "divisor"], 0),
            ("projectEquations", ["==", "used", 1], 1),
            ("projectEquations", ["at", "axisRow", "axis"], ["at", "axisRow", "j"]),
            ("projectEquations", ["slice", "lo", "axisId", 1], ["slice", "lo", "axis", 1]),
            ("projectEquations", ["slice", "axisOffset", "axis", 1], ["slice", "axisOffset", "j", 1]),
            ("matchCell", ["at", "identity", "b"], ["at", "identity", "a"]),
            ("matchCell", ["at", "identity", "y"], ["at", "identity", "x"]),
            ("matchCell", ["at", "hi", "y"], ["at", "hi", "x"]),
            ("matchCell", ["call", "sameTermOperand", "a", "b", 0], 1),
            ("matchCell", ["call", "sameTermOperand", "a", "b", -2], 0),
            ("matchCell", ["at", "hi", "b"], ["at", "hi", "a"]),
            ("matchCell", ["call", "knownOrder", "a", "b", 0], 0),
            ("matchCell", ["==", "match", -2], ["<", "match", 0]),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_equation_projection(changed), name + ": invalid equation evidence")
        for name, needle, replacement in [
            ("add", ["call", "sameTermOperand", "a", "b", -1], ["call", "sameTermOperand", "b", "b", -1]),
            ("knownOrder", order_match("from", "y"), order_match("from", "x")),
            ("multiply", value_comparison("d", "a"), ["call", "sameTermOperand", "d", "a", 0]),
            ("offsetEvidence", value_comparison("u", "a"), value_comparison("w", "a")),
            ("compareValues", ["call", "sameTermOperand", "q", "u", -1], ["call", "sameTermOperand", "q", "u", 0]),
            ("symbolic", ["call", "sameTermOperand", ["at", "formA", "a"], "y", -1], ["call", "sameTermOperand", "x", "y", -1]),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_value_arguments(changed), name + ": incorrect symbolic value arguments")
        changed = mutate_body("proveUnique", ["call", "inRange", "diff", 0, 0], 1)
        rejects(lambda: check_contract_import(changed), "proveUnique: omitted difference check")
        for name, needle, replacement in [
            ("inRange", ["slice", "delta", ["at", "residualRow", 2], 16],
                        ["slice", "delta", ["at", "residualRow", 1], 16]),
            ("inRange", ["call", "lowerEnvelope", "residualRow"], 0),
            ("inRange", ["call", "premiseSign", "kb", ["at", "direction", "b"]],
                        ["call", "premiseSign", "ka", ["at", "direction", "b"]]),
            ("inRange", ["call", "affineFact", ["at", "choiceKind", "b"]], 1),
            ("inRange", ["at", "delta", ["+", ["*", "a", 16], "j"]],
                        ["at", "delta", ["+", ["*", "v", 16], "j"]]),
            ("inRange", ["at", "residualRow", 0], 0),
            ("inRange", [["residualRow"], "var", "kb", ["at", "residualRow", 2]],
                        [["residualRow"], "var", "kb", ["at", "residualRow", 1]]),
            ("inRange", ["call", "projectionPair", "residualRow", "remaining",
                         ["at", "direction", "a"], ["at", "direction", "b"]],
                        ["call", "projectionPair", "residualRow", 0,
                         ["at", "direction", "a"], ["at", "direction", "b"]]),
            ("inRange", ["call", "chargeSteps", "steps", "remaining"], ["call", "chargeSteps", "steps", 1]),
            ("inRange", ["call", "beginProjection", "residualRow", ["==", "b", "a"],
                         ["at", "direction", "a"], ["at", "direction", "b"]], 2),
            ("inRange", ["==", "remaining", 17], ["==", "remaining", 2]),
            ("inRange", ["call", "knownOrder", "v", 0, 0], ["call", "knownOrder", "v", 0, 1]),
            ("inRange", ["==", ["call", "rangeState", ["at", "lo", "v"], ["at", "hi", "v"], "left", "right"], 1],
             "verdict"),
            ("refine", ["call", "rowExcess", ["at", "origin", "v"], ["slice", "delta", ["*", "v", 16], 16]], 0),
            ("refine", ["call", "projectFact", ["slice", "lo", "v", 1], ["slice", "hi", "v", 1],
                        ["slice", "delta", ["*", "v", 16], 16], ["at", "origin", "v"],
                        ["call", "lowerEnvelope", ["slice", "delta", ["*", "v", 16], 16]], 0, 0], 0),
            ("refine", ["call", "lowerEnvelope", ["slice", "delta", ["*", "v", 16], 16]], 0),
            ("refine", ["call", "lowerEnvelope", "residualRow"], 0),
            ("refine", ["*", "weight", ["at", "direction", "j"]], ["at", "direction", "j"]),
            ("refine", ["call", "affineFact", ["at", "choiceKind", "j"]], 1),
            ("inRange", ["slice", "delta", ["*", "b", 16], 16], ["slice", "delta", ["*", "a", 16], 16]),
            ("inRange", ["at", "origin", "b"], ["at", "origin", "a"]),
            ("refine", ["call", "residualTerm", ["at", "origin", "v"], ["at", "origin", "j"],
                        0, "weight", 0], 0),
            ("refine", ["/", ["+", "weight", 1], -2], 0),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_range_flow(changed), name + ": invalid range evidence")
        for name, field in (("zeroMultiple", "uses"), ("zeroMultiple", "requires"),
                            ("zeroMultiple", "ensures"), ("zeroMultiple", "inputs"),
                            ("firstAxis", "ensures"), ("rangeState", "ensures"),
                            ("equationFact", "ensures"), ("equationFact", "uses"),
                            ("basisWidth", "ensures"), ("basisWidth", "inputs"),
                            ("equationColumn", "ensures"), ("equationColumn", "updates"),
                            ("scaledBound", "output"), ("scaledBound", "ensures"), ("applyBound", "updates"),
                            ("beginProjection", "updates"), ("beginProjection", "ensures"), ("beginProjection", "uses"),
                            ("coefficientExcess", "ensures"), ("rowExcess", "ensures"),
                            ("premiseSign", "ensures"), ("projectFact", "uses"), ("projectFact", "inputs"),
                            ("residualTerms", "updates"), ("residualTerm", "ensures"), ("negativePart", "output"),
                            ("lowerEnvelope", "uses"), ("lowerEnvelope", "ensures"), ("lowerEnvelope", "output"),
                            ("projectionPair", "requires"), ("projectFact", "updates"), ("projectFact", "requires"),
                            ("projectionPair", "updates"), ("projectionPair", "ensures"), ("pivotScale", "requires"),
                            ("pivotScale", "updates"), ("pivotScale", "ensures")):
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_range_rules(changed), name + ": missing range rule")
        for name in ("interval", "proveLoans", "symbolic"):
            changed = [dict(p, args=list(reversed(p["args"]))) if p["proc"] == name else p
                       for p in graph["procedures"]]
            rejects(lambda: check_interval_calls(changed), name + ": swapped interval arguments")
        for name, field in (("startForm", "updates"), ("startForm", "uses"), ("resetForm", "updates"),
                            ("clearTerms", "updates"), ("storeRow", "ensures"), ("smallBox", "ensures"),
                            ("initInterval", "requires"), ("initInterval", "ensures"),
                            ("initInterval", "updates"), ("initInterval", "output"),
                            ("guardBasis", "updates"), ("guardBasis", "requires"),
                            ("scalarAxis", "ensures"), ("applyPresence", "updates"),
                            ("arbitrary", "updates"), ("arbitrary", "inputs")):
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_interval_rules(changed), name + ": missing interval rule")
        for name, field in (("divisionEnd", "requires"), ("divisionEnd", "ensures"),
                            ("multipleRange", "updates"), ("multipleRange", "uses"),
                            ("residualFits", "inputs"), ("residualFits", "ensures"),
                            ("digitForm", "ensures"), ("digitShift", "inputs"), ("digitShift", "ensures"),
                            ("signedShift", "uses"), ("signedShift", "ensures"),
                            ("remainingFactor", "ensures"), ("doubleDivision", "ensures"),
                            ("remainderBound", "ensures"), ("wholeEdge", "ensures"), ("remainderEdge", "ensures"),
                            ("quotientPair", "ensures"), ("reversePlan", "ensures"), ("reverseSum", "ensures")):
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_reconstruction_rules(changed), name + ": missing recovery rule")
        end = ["call", "divisionEnd", "xl", "xh", "yl", "yh"]
        quotient = ["call", "interval", [*end, 0], [*end, 2], 0]
        limits = ["call", "narrow", ["slice", "lo", "exactRow", 1], ["slice", "hi", "exactRow", 1]]
        for name, needle, replacement in [
            ("divide", quotient, ["call", "interval", [*end, 0], [*end, 0], 0]),
            ("symbolic", ["call", "textRank", ["call", "len", ["at", "val", "e"]], ["at", "val", "e"]],
                         ["at", "val", "e"]),
            ("proveLoans", ["call", "interval", "w", 0, 2], ["call", "interval", "n", 0, 2]),
            ("storedCell", ["call", "interval", 0, 0, 2], ["call", "interval", 1, 0, 2]),
            ("proveUnique", ["call", "interval", ["at", "outLo", "s"], ["at", "outHi", "s"], 1],
             ["call", "interval", ["at", "outLo", "s"], 0, 2]),
            ("rejoinParts", ["call", "interval", ["at", "cornerRange", 0], ["at", "cornerRange", 1], 0],
             ["call", "interval", ["at", "cornerRange", 0], ["at", "cornerRange", 1], 1]),
            ("snapshotCell", ["call", "interval", ["at", "varLo", "d"], ["at", "varHi", "d"], ["<=", "head", 0]],
             ["call", "interval", ["at", "varLo", "d"], ["at", "varHi", "d"], 0]),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_interval_calls(changed), name + ": wrong interval source")
        axis_call = ["call", "arbitrary", "axes", ["slice", "opaque", "v", 1],
                     ["slice", "delta", ["+", ["*", "v", 16], ["%", ["at", "axes", 0], 16]], 1]]
        for name, needle, replacement in [
            ("interval", ["slice", "identity", "v", 1], ["slice", "identity", 1, 1]),
            ("interval", ["slice", "hi", "v", 1], ["slice", "hi", 1, 1]),
            ("interval", [*axis_call, "width"], [*axis_call, 0]),
            ("interval", ["%", ["at", "axes", 0], 16], ["%", ["at", "axes", 0], 15]),
            ("arithmeticTerm", ["call", "shiftBase", "source", "owner", "offset"], "owner"),
            ("arithmeticTerm", ["at", "termOffset", "prev"], ["at", "termOffset", ["-", "prev", 1]]),
            ("arithmeticTerm", ["&&", [">=", "prev", 0], ["!=", ["at", "termValue", "prev"], "owner"]],
                               ["&&", [">", "prev", 0], ["!=", ["at", "termValue", "prev"], "owner"]]),
            ("arithmeticTerm", ["call", "differentShifts", "base", ["at", "termBase", "i"],
                                "offset", ["at", "termOffset", "i"]], 0),
            ("arithmeticTerm", [["termOffset", "total", "offset"], "set", ["at", "termOffset", "total"], "offset"],
             [["termOffset", "total"], "set", ["at", "termOffset", "total"], 0]),
            ("arithmeticTerm", ["call", "nextIndex", "total", 97], ["call", "nextIndex", "total", 96]),
            ("arithmeticTerm", ["!=", ["at", "lo", "v"], ["at", "hi", "v"]], 1),
            ("arithmeticTerm", ["call", "sameTermOperand", ["at", "termA", "i"], "a", "direct"],
                               ["call", "sameTermOperand", ["at", "termA", "i"], "b", "direct"]),
            ("arithmeticTerm", ["call", "sameTermOperand", ["at", "termB", "i"], "a", "direct"],
                               ["call", "sameTermOperand", ["at", "termB", "i"], "a", ["-", "direct"]]),
            ("arithmeticTerm", ["&&", ["!", "i"], "direct"], ["&&", ["!", "i"], ["!", "direct"]]),
            ("divide", ["call", "remainderRange", "xl", "yl", "yh", 0], 0),
            ("arithmeticTerm", ["at", "joinSize", "ownerId"], ["at", "joinSize", "a"]),
            ("arithmeticTerm", ["call", "textBytes", ["at", "hi", "a"]], ["call", "textBytes", ["at", "lo", "a"]]),
            ("arithmeticTerm", [["formRow", "a"], "var", "ownerId", ["at", "formRow", "a"]],
                               [["a"], "var", "ownerId", "a"]),
            ("symbolic", ["call", "arithmeticTerm", 0, ["text", "#"], "y", "y"],
                         ["call", "arithmeticTerm", 0, ["text", "#"], "x", "x"]),
            ("arithmeticTerm", ["at", "hi", ["at", "identity", "v"]], ["at", "hi", "a"]),
            ("symbolic", ["?:", ["==", "keep", 1], "q", "p"], ["?:", ["==", "keep", 1], "p", "q"]),
            ("symbolic", ["?:", ["==", "group", "front"], "rightWidth", "leftWidth"], "leftWidth"),
            ("symbolic", ["at", "hi", "priorSum"], ["at", "hi", "lengths"]),
            ("symbolic", [">", ["at", "hi", "total"], 4096], [">", ["at", "hi", "total"], 4097]),
            ("symbolic", ["||", "concat", "ordered"], "ordered"),
            ("symbolic", ["call", "joinText", "firstId", "lastId"], ["call", "joinText", "firstId", "firstId"]),
            ("symbolic", ["call", "arithmeticTerm", "resultRow", ["text", "join"], "x", "y"],
                         ["call", "arithmeticTerm", "resultRow", ["text", "+"], "x", "y"]),
            ("symbolic", ["call", "knownOrder", "y", "endsA", 0], ["call", "knownOrder", "endsA", "y", 0]),
            ("symbolic", ["call", "knownOrder", "x", "endsB", 0], ["call", "knownOrder", "y", "endsB", 0]),
            ("symbolic", ["call", "multiply", "x", "y", "at", "partial"], ["call", "multiply", "x", "y", "at", "x"]),
            ("copyVal", ["at", "formRow", "a"], ["at", "formRow", "b"]),
            ("copyVal", ["call", "reserveCopy", "top", "a", "requested"],
             ["call", "reserveCopy", "top", "requested", "a"]),
            ("copyVal", ["slice", "formB", "b", 1], ["slice", "formB", "a", 1]),
            ("interval", ["call", "storeRow", "top", 32767], ["call", "storeRow", "top", 32768]),
            ("sameTermOperand", ["==", "side", 0], ["<=", "side", 0]),
            ("sameTermOperand", ["==", ["at", "formKind", "x"], ["at", "formKind", "y"]], 1),
            ("sameTermOperand", ["call", "mathOp", ["at", "formKind", "x"]], 1),
            ("sameTermOperand", ["&&", ["&&", "a", "b"], "proof"], ["&&", "a", "b"]),
            ("sameTermOperand", ["-", "b"], "b"),
            ("sameTermOperand", ["<=", "request", 0], ["==", "request", 0]),
            ("sameTermOperand", ["==", "request", -1], 0),
            ("sameTermOperand", ["==", "request", -3], 0),
            ("sameTermOperand", ["!=", "direct", 3], ["!=", "direct", 0]),
            ("sameTermOperand", [">=", "plan", 2], [">=", "plan", 1]),
            ("sameTermOperand", ["==", "plan", 3], 1),
            ("sameTermOperand", ["call", "shiftPair", "a", "b", "first", "signedRow", "request", "total", "proof"],
             ["call", "shiftPair", "a", "b", "first", "signedRow", "request", "total", 1]),
            ("sameTermOperand", ["call", "operandProbe", "request", ["at", "termCount", 0],
                                 ["at", "termCount", 1], ["at", "orderCount", 2], "linear"], 3),
            ("sameTermOperand", [[], "set", "request", 0], [[], "set", "request", 2]),
            ("sameTermOperand", ["==", "total", str(-(1 << 63))], 0),
            ("sameTermOperand", ["call", "abs", "first"], ["call", "abs", "signedRow"]),
            ("sameTermOperand", ["call", "subtractShift", "signedRow", ["!=", "tag", ["text", "+"]], "fixed"], 0),
            ("sameTermOperand", ["call", "subtractionFits", ["at", "lo", "a"], ["at", "hi", "b"]], 1),
            ("sameTermOperand", ["call", "operandRow", "pair", -1, "b", ["at", "formA", "x"], ["at", "formB", "x"],
                                 ["at", "formA", "y"], ["at", "formB", "y"]], "a"),
            ("sameTermOperand", ["call", "sameTermOperand", ["at", "formA", "x"], ["at", "formB", "y"], -1],
                                ["call", "sameTermOperand", ["at", "formA", "x"], ["at", "formB", "y"], 0]),
            ("sameTermOperand", ["-", ["at", "steps", 0], "before"], ["at", "steps", 0]),
            ("sameTermOperand", ["call", "chargeProbe", ["slice", "termCount", 1, 1],
                                 ["-", ["at", "steps", 0], "before"], ["at", "facts", 0]], 0),
            ("sameTermOperand", ["call", "advanceShift", ["slice", "termCount", 1, 1], "total",
                                 ["at", "lo", ["?:", "fixed", "rhsRow", "lhsRow"]],
                                 ["call", "subtractShift", "signedRow", ["!=", "tag", ["text", "+"]], "fixed"]], 0),
            ("arithmeticTerm", ["call", "exchangeable", ["call", "byte", "k", 0]],
                               ["call", "exchangeable", ["call", "byte", ["text", "+"], 0]]),
            ("arithmeticTerm", ["at", "termValue", "i"], ["at", "termValue", 0]),
            ("rejoinParts", ["call", "sameTermOperand", "a", ["at", "formA", "right"], 0],
             ["call", "sameTermOperand", "a", ["at", "formB", "right"], 0]),
            ("rejoinParts", ["call", "sameTermOperand", ["at", "formB", "inner"], "outside", 0],
             ["call", "sameTermOperand", ["at", "formA", "inner"], "outside", 0]),
            ("rejoinParts", ["?:", "side", "a", "b"], ["?:", "side", "b", "a"]),
            ("rejoinParts", ["call", "sameTermOperand", ["at", "formB", "whole"], ["at", "formB", "rest"], 0], 1),
            ("rejoinParts", ["?:", "pair", 2, 0], 0),
            ("rejoinParts", [">=", "plan", 2], 1),
            ("rejoinParts", ["call", "productFits", ["at", "hi", "a"], ["at", "lo", "b"]], 1),
            ("rejoinParts", ["call", "subtractionFits", ["at", "lo", "a"], ["at", "hi", "b"]], 1),
            ("rejoinParts", ["call", "remainderBound", ["at", "hi", "d"]], 0),
            ("rejoinParts", ["call", "copyVal", "v", 0], "v"),
            ("rejoinParts", ["slice", "lo", "v", 1], ["slice", "lo", "a", 1]),
            ("symbolic", ["call", "rejoinParts", "k", "x", "y", "at", "pair"], 0),
            ("symbolic", ["call", "rejoinParts", "k", "x", "y", "at", 0], "x"),
            ("divide", ["<", "safety", 0], ["==", "safety", -1]),
            ("divide", [*end, "modulo"], [*end, 0]),
            ("divide", quotient, ["call", "interval", [*end, 2], [*end, 2], 0]),
            ("divide", [*limits, [*end, 0], [*end, 2]], [*limits, [*end, 0], [*end[:-1], "yl", 2]]),
            ("divide", ["slice", "hi", "exactRow", 1], ["slice", "hi", "x", 1]),
            ("divide", ["call", "excludesZero", "yl", "yh"], 1),
            ("symbolic", ["call", "divide", "e", "x", "y"], ["call", "divide", "e", "y", "x"]),
            ("symbolic", ["&&", "leftQuotient", ["call", "sameTermOperand", "endsA", "y", 0]], 1),
            ("symbolic", ["&&", "whole", ["call", "sameTermOperand", "endsA", "y", 0]], 1),
            ("symbolic", ["call", "copyVal", ["at", "formB", "inner"], 0], ["call", "copyVal", ["at", "formA", "inner"], 0]),
            ("symbolic", ["call", "checked", "joined", "at"], "joined"),
            ("symbolic", ["&&", ["&&", "sliceA", "sliceB"],
                          ["call", "sameTermOperand", ["at", "formA", "a"], ["at", "formA", "b"], 0]],
                         ["&&", "sliceA", "sliceB"]),
            ("symbolic", ["call", "sameTermOperand", ["at", "formB", "endsA"],
                          ["at", "formA", "endsB"], 0], 1),
            ("symbolic", ["call", "readCell", "e", "frame", "a", "b"],
                         ["call", "readCell", "e", "frame", "b", "a"]),
            ("symbolic", ["call", "sameTermOperand", ["at", "formA", "endsA"], ["at", "formA", "endsB"], 0], 1),
            ("symbolic", ["!", ["at", "hi", ["at", "formA", "endsA"]]], 1),
            ("symbolic", ["?:", "leftPrefix", -2, 2], ["?:", "leftPrefix", -1, 1]),
            ("symbolic", ["?:", "firstId", ["call", "literalId", ["at", "lo", "y"], ["at", "hi", "y"], ["at", "strings", 1]], 0], 0),
            ("symbolic", ["call", "precedes", "firstId", "lastId"], ["call", "precedes", "lastId", "firstId"]),
            ("symbolic", ["==", "answer", ["==", "k", ["text", "=="]]], "answer"),
            ("symbolic", ["!=", "derived", 3], 1),
            ("symbolic", ["call", "knownOrder", "lx", "ly", 0], ["call", "knownOrder", "x", "y", 0]),
            ("unpackDigit", ["call", "sameTermOperand", "a", "b", 0], ["call", "sameTermOperand", "a", "a", 0]),
            ("unpackDigit", ["at", "identity", "direct"], ["at", "identity", "owner"]),
            ("unpackDigit", ["at", "identity", "owner"], ["at", "identity", "direct"]),
            ("unpackDigit", ["at", "formKind", "direct"], ["at", "formKind", "owner"]),
            ("unpackDigit", ["call", "sameTermOperand", "digitRow", "y", -1], 1),
            ("unpackDigit", ["at", "hi", "otherFactor"], ["at", "lo", "otherFactor"]),
            ("unpackDigit", ["call", "sameTermOperand", "a", "y", 0], ["call", "sameTermOperand", "a", "x", 0]),
            ("unpackDigit", ["call", "interval", "shift", 0, 2], ["call", "interval", 0, 0, 2]),
            ("unpackDigit", ["call", "remainderBound", ["at", "hi", "y"]],
             ["call", "remainderBound", ["at", "lo", "y"]]),
            ("unpackDigit", ["?:", "modulo", "digitRow", "otherFactor"], ["?:", "modulo", "otherFactor", "digitRow"]),
            ("unpackDigit", ["call", "add", ["call", "interval", 0, 0, 2], "r", -1, "at"],
             ["call", "add", ["call", "interval", 0, 0, 2], "r", 1, "at"]),
            ("unpackDigit", ["?:", "minus", 0, "a"], ["?:", "minus", "a", 0]),
            ("unpackDigit", ["?:", "retry", "digitRow", 0], ["?:", "retry", "digitRow", "product"]),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_term_evidence(changed), name + ": incorrect operand evidence")
        def sum_row(peer="b", negate=True, omitted=0):
            rows = [["slice", "delta", ["*", index, 16], 16] for index in ("v", "a", peer, "b")]
            return ["call", "residualTerms", *rows, ["-", "k"] if negate else "k", omitted]

        for name, needle, replacement in [
            ("offsetEvidence", ["call", "unitStep", ["at", "lo", "b"], ["at", "hi", "b"]],
                               ["call", "unitStep", ["at", "lo", "b"], ["at", "lo", "b"]]),
            ("offsetEvidence", ["call", "knownOrder", ["call", "abs", "shifted"], "wanted", 0],
                               ["call", "knownOrder", "wanted", ["call", "abs", "shifted"], 0]),
            ("offsetEvidence", ["call", "sign", "shifted"], 1),
            ("offsetEvidence", ["*", 2, ["at", "orderCount", 0]], ["at", "orderCount", 0]),
            ("offsetEvidence", ["at", "formRow", "term"], "term"),
            ("offsetEvidence", ["call", "knownOrder", "a", "b", 0], ["call", "knownOrder", "b", "a", 0]),
            ("offsetEvidence", ["||", "i", ["at", "orderCount", 3]], "i"),
            ("offsetEvidence", ["call", "offsetRow", "rule", 0, "a", "b", "u", "w"],
                               ["call", "offsetRow", "rule", 1, "a", "b", "u", "w"]),
            ("offsetEvidence", ["call", "offsetRow", "rule", 1, "a", "b", "u", "w"],
             ["call", "offsetRow", "rule", 1, "a", "b", "w", "u"]),
            ("offsetEvidence", ["call", "sign", "rule"], 1),
            ("offsetEvidence", ["call", "mergeLower", "sumLimits", ["at", "lo", "n"], 0, "way"],
             ["call", "mergeLower", "sumLimits", ["at", "hi", "n"], 0, "way"]),
            ("offsetEvidence", value_comparison("n", "wanted"), value_comparison("x", "wanted")),
            ("add", ["?:", "mode", "mode", 1], "mode"),
            ("add", ["call", "arithmeticTerm", "v", ["text", "+"], "a", "b"], "v"),
            ("add", ["?:", ["==", "shape", 2], "a", "b"], "b"),
            ("add", ["call", "sameTermOperand", "a", "b", -1], ["call", "sameTermOperand", "a", "b", 0]),
            ("add", ["call", "rowExcess", ["at", "origin", "v"], ["slice", "delta", ["*", "v", 16], 16]], 0),
            ("add", sum_row(), sum_row(negate=False)),
            ("add", sum_row(), sum_row(peer="a")),
            ("add", sum_row(), sum_row(omitted=1)),
            ("add", ["call", "offsetEvidence", "a", "b", "k", 0],
             ["call", "offsetEvidence", "b", "a", "k", 0]),
            ("add", ["at", "sumLimits", 4], ["at", "sumLimits", 3]),
            ("add", ["!", ["at", "sumLimits", 2]], ["!", ["at", "sumLimits", 0]]),
            ("add", ["?:", [">", "k", 0], ["at", "lo", "b"], ["at", "hi", "b"]],
             ["?:", [">", "k", 0], ["at", "hi", "b"], ["at", "lo", "b"]]),
            ("multiply", value_comparison("a", "b"), value_comparison("a", "a")),
            ("multiply", value_comparison("d", "b"), value_comparison("d", "a")),
            ("multiply", ["?:", "partial", "partial", "a"], ["?:", "partial", "a", "partial"]),
            ("multiply", ["call", "productRadius", ["at", "lo", "d"], ["at", "hi", "d"]],
             ["call", "productRadius", ["at", "hi", "d"], ["at", "lo", "d"]]),
            ("multiply", ["call", "productSense", ["at", "lo", "d"], ["at", "hi", "d"], 1],
             ["call", "productSense", ["at", "lo", "d"], ["at", "hi", "d"], -1]),
            ("multiply", ["call", "mergeLower", "productLimits", ["at", "lo", "n"], "radius", "way"],
             ["call", "mergeLower", "productLimits", ["at", "lo", "n"], 0, "way"]),
            ("multiply", ["call", "hull", "cornerRange", "ll", "lh", "hl", "hh"],
             ["call", "hull", "cornerRange", "ll", "lh", "hl", "hl"]),
            ("multiply", ["at", "cornerRange", 1], ["at", "cornerRange", 0]),
            ("multiply", ["call", "knownOrder", "x", ["at", "termValue", "i"], 0],
             ["call", "knownOrder", "x", ["at", "termA", "i"], 0]),
            ("multiply", ["at", "termB", "i"], ["at", "termA", "i"]),
            ("multiply", ["at", "hi", "n"], ["at", "lo", "n"]),
            ("multiply", ["at", "opaque", "b"], ["at", "opaque", "a"]),
            ("multiply", ["!=", "mode", 1], ["==", "mode", 1]),
            ("multiply", ["slice", "delta", ["+", ["*", "a", 16], 8], 8],
             ["slice", "delta", ["*", "a", 16], 8]),
            ("multiply", ["slice", "delta", ["+", ["*", "v", 16], "j"], 4],
             ["slice", "delta", ["*", "v", 16], 4]),
            ("multiply", ["+", "j", 4], ["+", "j", 8]),
            ("multiply", ["call", "productSpan", ["at", "origin", "a"], ["at", "origin", "b"], "covered"],
             ["call", "productSpan", ["at", "lo", "a"], ["at", "lo", "b"], "covered"]),
            ("multiply", ["at", "productLimits", 0], ["at", "productLimits", 1]),
            ("multiply", ["!", ["at", "formKind", ["at", "formRow", "a"]]], 1),
            ("multiply", ["call", "zeroMultiple", -1, ["slice", "delta", ["*", "a", 16], 16],
                          ["slice", "delta", ["*", "b", 16], 16]], -1),
            ("multiply", ["call", "productEnd", ["slice", "productLimits", 2, 3], ["at", "hi", "a"], ["at", "lo", "b"]],
             ["call", "productEnd", ["slice", "productLimits", 2, 3], ["at", "hi", "a"], ["at", "hi", "b"]]),
            ("multiply", ["?:", "partial", 2, 0], ["?:", "partial", 2, 2]),
            ("multiply", ["at", "hi", "source"], ["at", "lo", "source"]),
            ("multiply", ["!", ["at", "productLimits", 2]], ["!", ["at", "productLimits", 1]]),
            ("multiply", ["call", "scaleCoordinate", ["slice", "origin", "v", 1], ["at", "origin", "a"],
                          "k", ["-", "cap"], "cap"],
             ["call", "scaleCoordinate", ["slice", "origin", "v", 1], ["at", "origin", "a"],
              "k", "cap", "cap"]),
            ("multiply", ["call", "scaleLimit", "k", ["at", "origin", "a"]],
             ["call", "scaleLimit", "k", ["at", "origin", "b"]]),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_product_evidence(changed, graph["functions"]), name + ": incorrect product bounds")
        for name, field in [("tryArithmetic", "ensures"), ("tryArithmetic", "updates"),
                            ("tryArithmetic", "arithmetic"), ("tryArithmetic", "uses"), ("arithmeticError", "ensures"),
                            ("sampleAddress", "ensures"), ("firstSample", "ensures"), ("sampleAxis", "ensures"),
                            ("sampleCell", "updates"), ("sampleCell", "ensures"), ("beginDigit", "updates"),
                            ("carryDigit", "updates"), ("carryDigit", "requires"), ("carryDigit", "ensures"),
                            ("orientTrial", "ensures"), ("trialLink", "ensures"), ("trialProduct", "ensures"),
                            ("trialPart", "requires"), ("trialPart", "ensures"), ("trialDigit", "ensures"),
                            ("trialMove", "requires"), ("trialMove", "ensures"), ("trialMove", "arithmetic"),
                            ("moveCoordinate", "requires"), ("moveCoordinate", "updates"), ("moveCoordinate", "ensures"),
                            ("trialResidual", "requires"), ("trialResidual", "ensures"),
                            ("advanceDigit", "ensures"), ("raiseTrial", "updates"), ("raiseTrial", "requires")]:
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_entry_contracts(changed), name + ": missing entry condition")
        for name, field in [("projectionState", "ensures"), ("applyOrder", "updates"), ("applyOrder", "ensures"),
                            ("quotientStart", "ensures"), ("residueDistance", "ensures"),
                            ("setTrial", "updates"), ("setTrial", "ensures"),
                            ("alignTrial", "updates"), ("alignTrial", "ensures"), ("alignTrial", "requires"),
                            ("sumShape", "ensures"), ("sumShape", "inputs"),
                            ("inverseMode", "ensures"), ("inverseEnd", "uses"), ("inverseEnd", "inputs"),
                            ("inverseEnd", "ensures"), ("sumEnd", "updates"), ("sumEnd", "ensures"), ("sumEnd", "requires"),
                            ("boundRow", "ensures"), ("boundRow", "requires"), ("hasBound", "ensures"),
                            ("offsetRow", "ensures"), ("beginSum", "updates"),
                            ("productPeak", "ensures"), ("productSpan", "requires"), ("hull", "updates"),
                            ("partialProduct", "ensures"), ("narrow", "updates"),
                            ("beginProduct", "updates"), ("guardDirection", "ensures"),
                            ("productSense", "ensures"), ("productRadius", "ensures"),
                            ("mergeLower", "updates"), ("mergeUpper", "updates"),
                            ("productEnd", "updates"), ("productEnd", "ensures"),
                            ("productMode", "ensures"), ("positiveExcess", "ensures"),
                            ("scaleExcess", "ensures"), ("scaleTerms", "requires"), ("scaleTerms", "updates"),
                            ("scaleLimit", "ensures"),
                            ("scaleCoordinate", "requires"), ("scaleCoordinate", "updates")]:
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_product_evidence(graph["procedures"], changed), name + ": missing product condition")
        for name, needle, replacement in [
            ("traceBindings", ["+", "j", 1], "j"),
            ("traceBindings", ["<", "i", "stop"], ["<=", "i", "stop"]),
            ("traceBindings", ["at", "body", ["-", 1, "stop"]], ["at", "body", "f"]),
            ("localGraph", ["call", "traceBindings", "f", "s", ["at", "body", "f"]], ["call", "traceBindings", "f", "s", 0]),
            ("traceBindings", ["at", "nodeIdLine", "d"], ["at", "nodeLine", "d"]),
            ("traceBindings", ["at", "intentLine", "s"], ["at", "fnLine", "f"]),
            ("traceBindings", ["at", "bufLine", "b"], ["at", "bufLine", "list"]),
            ("traceBindings", ["at", "varLine", "i"], ["at", "stLine", "i"]),
            ("traceBindings", ["slice", "traceVar", "i", 1], ["slice", "traceVar", 1, 1]),
            ("traceDictionary", ["call", "tokenPosition", ["at", "traceRows", "j"]],
             ["call", "tokenPosition", ["at", "traceRows", 1]]),
            ("traceDictionary", ["call", "tokenKind", ["at", "traceRows", "j"]],
             ["call", "tokenText", ["at", "traceRows", "j"]]),
            ("traceBlock", ["at", "traceRows", ["at", "traceVar", "i"]], ["at", "traceRows", "n"]),
            ("traceBindings", ["call", "traceParameterCell", "f", "j", ["at", "arity", "f"]],
             ["call", "traceParameterCell", "f", 0, ["at", "arity", "f"]]),
            ("traceExpr", ["call", "traceParameterCell", "g", "j", ["at", "arity", "g"]],
             ["call", "traceParameterCell", "e", "j", ["at", "arity", "g"]]),
            ("traceExpr", ["!", "e"], 0),
            ("traceExpr", ["call", "showExpr", "e", 1], ["call", "showExpr", "e", 0]),
            ("traceExpr", ["at", "spec", "g"], ["at", "spec", 0]),
            ("traceExpr", ["call", "traceExpr", ["call", "traceOperand", ["slice", "child", ["*", "e", 8], 8], "e", "j", "operands"],
                           "raw", ["?:", "calleeSpec", ["call", "traceInputMode", "calleeSpec",
                           ["slice", "updateCount", ["*", "calleeSpec", 8], 8], "j", "operands"], 1], "pass"],
                          ["call", "traceExpr", 1, "raw", 1, "pass"]),
            ("traceExpr", ["at", "count", "e"], ["at", "count", "g"]),
            ("traceExpr", [["traceInputMode", "calleeSpec", "updateCount", "j", "operands"], "var", "inputMode", ["call", "traceInputMode", "calleeSpec",
                            ["slice", "updateCount", ["*", "calleeSpec", 8], 8], "j", "operands"]],
                          ["var", "inputMode", 1]),
            ("traceExpr", ["slice", "traceMode", "binding", 1], ["slice", "traceMode", 1, 1]),
            ("traceExpr", ["slice", "traceRefs", ["+", ["at", "traceRefs", 0], 1], 1],
             ["slice", "traceRefs", ["at", "traceRefs", 0], 1]),
            ("traceDictionary", ["slice", "traceMode", "id", 1], ["slice", "traceMode", "pos", 1]),
            ("traceDictionary", ["call", "takeAccess", ["slice", "traceMode", "id", 1], "selector"],
             ["call", "takeAccess", ["slice", "traceMode", "id", 1], 0]),
            ("traceDictionary", [">", "pos", ["at", "traceRows", 0]], [">=", "pos", ["at", "traceRows", 0]]),
            ("traceBlock", ["+", ["at", "arity", "f"], 1], ["at", "arity", "f"]),
            ("traceBlock", ["!", "parent"], 1),
            ("traceBlock", ["call", "traceExpr", 0, ["at", "traceSlots", "idx"], 1, 0], 0),
            ("traceEmit", ["call", "traceExpr", 0, "defines", 2, 0], ["call", "traceExpr", 0, "defines", 1, 0]),
            ("traceEmit", ["call", "traceExpr", "value", "raw", 1, 0], ["call", "traceExpr", "value", 0, 1, 0]),
            ("traceEmit", ["call", "traceDictionary", 0, 2], ["call", "traceDictionary", 0, 0]),
            ("traceEmit", ["call", "traceDictionary", 0, 1], ["call", "traceDictionary", 0, 0]),
            ("traceEmit", ["call", "traceDictionary", 0, 0], ["call", "traceDictionary", 0, 1]),
            ("traceExpr", ["at", "traceGlobal", "g"], ["at", "traceGlobal", "e"]),
            ("traceExpr", ["==", "inputMode", 3], ["==", "inputMode", 1]),
            ("traceExpr", ["slice", "traceBits", ["/", ["-", "key", 1], 32], 1],
             ["slice", "traceBits", ["/", "key", 32], 1]),
            ("traceExpr", ["call", "callMask", ["%", ["-", "key", 1], 32]],
             ["call", "callMask", ["%", ["-", "key", 1], 31]]),
            ("traceExpr", ["slice", "traceCalls", "rowId", 1], ["slice", "traceCalls", 0, 1]),
            ("summarize", ["slice", "reached", "g", 1], ["slice", "reached", "f", 1]),
            ("summarize", ["slice", "pending", "tail", 1], ["slice", "pending", "head", 1]),
            ("summarize", ["at", "impl", ["at", "seen", "d"]], ["at", "impl", "d"]),
            ("summarize", ["at", "spec", "f"], 0),
            ("context", ["at", "impl", ["at", "seen", "d"]], ["at", "fnIndex", ["at", "edge", "d"]]),
            ("context", ["at", "fnIndex", ["at", "edge", "d"]], ["at", "impl", ["at", "seen", "d"]]),
            ("summarize", ["slice", "traceBits", ["/", ["-", "key", 1], 32], 1],
             ["slice", "traceBits", ["/", "key", 32], 1]),
            ("summarize", ["slice", "traceCalls", "rowId", 1], ["slice", "traceCalls", 0, 1]),
            ("context", ["call", "effectRecord", "f", 3], ["call", "effectRecord", "f", 2]),
            ("traceEmit", ["call", "effectRecord", "list", 1], ["call", "effectRecord", "list", 3]),
            ("reportProcs", ["at", "schedule", "i"], ["at", "schedule", 0]),
            ("reportProcs", ["call", "effectRecord", "f", 2], ["call", "effectRecord", "f", 3]),
            ("showEffects", ["call", "reportLimit", "f"], 4),
            ("showEffects", ["?:", ["<", "f", 0], 4, 0], 0),
            ("showEffects", ["slice", "listedMode", ["?:", ["<", "section", 2], "j", 0], 1], ["slice", "listedMode", "j", 1]),
            ("showEffects", ["call", "accessPrefix", ["text", "0123456789"], "f", "section", ["at", "pureCount", 0]], 0),
            ("showEffects", ["at", "multiResult", ["at", "spec", "j"]], ["at", "multiResult", "j"]),
            ("showEffects", ["at", "bufName", "j"], ["at", "bufName", 0]),
            ("showEffects", ["at", "traceCalls", 0], ["at", "nf", 0]),
            ("showEffects", ["at", "traceCalls", "j"], ["at", "traceCalls", 0]),
            ("showEffects", ["at", "reached", "j"], ["at", "reached", "f"]),
            ("emitModule", ["at", "reached", "i"], ["at", "reached", "f"]),
            ("emitModule", ["<", "mode", 0], ["<=", "mode", 0]),
            ("emitModule", [">=", "mode", 3], [">=", "mode", 2]),
            ("emitModule", ["!", "raw"], 0),
            ("emitProcs", ["call", "emitModule", "g", 3], ["call", "emitModule", "g", 0]),
            ("showEffects", ["at", "exempt", "j"], ["at", "exempt", 0]),
            ("enforce", ["at", "exempt", "f"], ["at", "exempt", 0]),
            ("enforce", ["at", "multiResult", "s"], ["at", "multiResult", "f"]),
            ("enforce", [">=", "fault", 0], [">", "fault", 0]),
            ("enforce", ["call", "reportProcs", 3], ["call", "reportProcs", 1]),
            ("enforce", ["<", "pos", 4], ["<", "pos", 3]),
            ("enforce", ["slice", "projectPolicy", 1, 2], ["slice", "projectPolicy", 0, 2]),
            ("enforce", ["call", "matchFile", "path"], ["call", "matchFile", "lock"]),
            ("enforce", ["call", "capture"], ["call", "finish"]),
            ("main", ["call", "enforce", ["!=", ["at", "cliFlags", 0], 0], ["at", "cliFlags", 2], ["at", "cliFlags", 3], "preview"],
                     ["call", "enforce", ["!=", ["at", "cliFlags", 0], 0], ["at", "cliFlags", 3], ["at", "cliFlags", 2], "preview"]),
            ("traceDictionary", ["at", "exempt", "f"], ["at", "exempt", 0]),
            ("main", [["context", "ownerId"], "set", "status", ["call", "context", "ownerId"]],
                     [["context", "ownerId"], "return", ["call", "context", "ownerId"]]),
            ("traceEmit", ["at", "traceBits", ["/", ["-", ["at", "traceCalls", "j"], 1], 32]],
             ["at", "traceBits", ["/", ["at", "traceCalls", "j"], 32]]),
            ("traceEmit", ["call", "traceRoot", "k", "extra"], ["call", "traceRoot", "k", "value"]),
            ("traceEmit", ["call", "traceExpr", "extra", "raw", "mode", 1],
             ["call", "traceExpr", "extra", "raw", 1, 1]),
            ("traceEmit", ["at", "traceRefs", 1], ["at", "traceRefs", 2]),
            ("traceEmit", ["==", "mode", 2], ["==", "mode", 1]),
            ("traceEmit", ["call", "num", "subject"], ["call", "num", "current"]),
            ("traceBlock", ["at", "traceSlots", ["at", "slot", ["at", "rhs", "i"]]], 0),
            ("traceEmit", ["call", "traceExpr", "extra", "raw", "mode", 0],
             ["call", "traceExpr", "value", "raw", "mode", 0]),
            ("traceNodes", ["call", "dataSlot", 0, ["at", "arity", "f"], "f", "d", ["at", "nodeCount", "f"]],
             ["call", "dataSlot", 0, ["at", "arity", "f"], "f", "k", ["at", "nodeCount", "f"]]),
            ("traceNodes", ["!", ["at", "body", "f"]], 1),
            ("traceNodes", ["call", "traceParameter", ["-", ["at", "updateParam", "u"], ["*", "s", 8]], ["at", "arity", "f"]],
             ["call", "traceParameter", ["%", ["at", "updateParam", "u"], 8], ["at", "arity", "f"]]),
            ("traceNodes", ["at", "updateParam", "u"], ["at", "updateParam", "k"]),
            ("traceBlock", ["?:", "subject", 0, ["at", "rhs", "i"]], ["at", "rhs", "i"]),
            ("traceNodes", ["call", "traceEmit", ["text", "updates"], ["at", "updateLine", "u"], 0, 0,
                               ["text", "contract"], ["call", "traceParameter", ["-", ["at", "updateParam", "u"], ["*", "s", 8]], ["at", "arity", "f"]],
                               ["at", "updateValue", "u"], ["at", "updateIndex", "u"]],
             ["call", "traceEmit", ["text", "updates"], ["at", "updateLine", "u"], 0, 0,
              ["text", "contract"], ["call", "traceParameter", ["-", ["at", "updateParam", "u"], ["*", "s", 8]], ["at", "arity", "f"]],
              ["at", "updateIndex", "u"], ["at", "updateValue", "u"]]),
            ("traceBlock", ["call", "traceEmit", ["text", "split"], ["at", "splitLine", "f"], 0, 0,
                            ["text", "proof"], 0, 0, 0],
             ["call", "traceEmit", ["text", "split"], ["at", "splitLine", "f"], 0, 0, ["text", "proof"], 0, 1, 0]),
            ("main", ["call", "localGraph", "i", ["text", "--locals"], "links"],
                     ["call", "localGraph", "i", ["text", "--locals"], 0]),
            ("main", ["?:", ["==", "argc", 5], ["call", "arg", 4], ["text", "--locals"]], ["text", "--locals"]),
            ("main", ["==", "query", 2], ["==", "query", 1]),
            ("main", ["?:", ["==", "argc", 5], ["call", "arg", 4], 0], 0),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_trace_storage(changed, graph["functions"]), name + ": incorrect expression links")
        writable = [dict(f, updates=["operands", "position", "parentId"]) if f["fn"] == "traceOperand" else f
                    for f in graph["functions"]]
        rejects(lambda: check_trace_storage(graph["procedures"], writable), "writable expression view")
        for name, field in (("beginProof", "ensures"), ("loadDomain", "updates"), ("firstBox", "ensures"),
                            ("firstBox", "updates"), ("secondBox", "requires"), ("secondBox", "updates"),
                            ("storeRow", "updates"),
                            ("recordChoice", "requires"), ("recordChoice", "updates"),
                            ("advance", "requires"), ("advance", "updates"), ("advance", "ensures"),
                            ("nextOperand", "inputs"), ("nextOperand", "ensures")):
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_partition_rules(changed), name + ": missing proof domain rule")
        for name, field in (("traceCall", "updates"), ("traceCall", "requires"), ("callMask", "ensures"),
                            ("traceCall", "arithmetic"), ("callMask", "arithmetic"),
                            ("calledFunction", "requires"), ("calledFunction", "ensures"),
                            ("pushEffect", "updates"), ("pushEffect", "requires"),
                            ("pushEffect", "ensures"), ("isExempt", "ensures")):
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_trace_storage(graph["procedures"], changed), name + ": missing bit rule")
        for name, field in (("traceInputMode", "inputs"), ("traceInputMode", "requires"), ("traceInputMode", "ensures"),
                            ("traceRef", "requires"), ("traceRef", "updates"), ("traceRef", "ensures"),
                            ("traceRef", "uses"), ("startTrace", "inputs"), ("mergeUse", "ensures"),
                            ("mergeUse", "updates"), ("takeAccess", "updates"), ("takeAccess", "ensures"),
                            ("accessPrefix", "ensures"), ("accessPrefix", "requires"), ("accessPrefix", "uses"),
                            ("reportMember", "updates"), ("reportMember", "requires"), ("reportMember", "ensures"),
                            ("reportLabel", "ensures"), ("reportLimit", "ensures"), ("reportSize", "ensures"),
                            ("traceDeclare", "requires"), ("traceDeclare", "updates"), ("traceDeclare", "ensures"),
                            ("bodyStop", "requires"), ("bodyStop", "ensures"),
                            ("strictViolation", "uses"), ("strictViolation", "ensures"),
                            ("admission", "inputs"), ("admission", "uses"), ("admission", "ensures"),
                            ("baselinePath", "inputs"), ("baselinePath", "ensures"),
                            ("traceRoot", "requires"), ("traceRoot", "ensures"), ("traceRoot", "inputs"),
                            ("traceKind", "ensures"), ("traceMatch", "uses"), ("traceSlot", "requires"),
                            ("encodeToken", "ensures"), ("tokenPosition", "ensures")):
            changed = [dict(f, **{field: None}) if f["fn"] == name else f for f in graph["functions"]]
            rejects(lambda: check_trace_storage(graph["procedures"], changed), name + ": missing reference rule")
        setup = next(p["body"] for p in graph["procedures"] if p["proc"] == "localGraph")
        changed = mutate_body("localGraph", setup[0][2][2], ["slice", "traceRows", 1, 1])
        rejects(lambda: check_trace_storage(changed, graph["functions"]), "localGraph: reset first name instead of count")
        # The same two calls in reverse order would list a write before the RHS references.
        summary = next(p["body"] for p in graph["procedures"] if p["proc"] == "traceEmit")
        changed = mutate_body("traceEmit", summary, [*summary[:3], summary[4], summary[3], *summary[5:]])
        rejects(lambda: check_trace_storage(changed, graph["functions"]), "traceEmit: value before destination or index")
        changed = mutate_body("traceEmit", summary, [*summary[:4], summary[5], summary[4], *summary[6:]])
        rejects(lambda: check_trace_storage(changed, graph["functions"]), "traceEmit: definition before initializer")
        for name, needle, replacement in [
            ("checkPath", ["call", "storeRow", ["slice", "paths", "f", 1], 1024],
             ["call", "storeRow", ["slice", "paths", "f", 1], 2048]),
            ("checkBox", ["at", "facts", 2], ["at", "facts", 1]),
            ("checkBox", ["slice", "direction", "pivot", 1], ["slice", "direction", 0, 1]),
            ("checkBox", ["at", "choiceKind", "pivot"], ["at", "choiceKind", 0]),
            ("checkBox", ["<", "more", 0], ["<=", "more", 0]),
            ("checkPath", ["call", "resetPath", "top", "termCount", "orderCount", "choiceGroups",
                            "readCount", "regionCount", "disjointCount", "axes"],
                          ["call", "resetPath", "top", "termCount", "orderCount", "choiceGroups",
                            "readCount", "regionCount", "axes", "disjointCount"]),
            ("symbolicCall", [["activeCall", "priorSite"], "set", ["at", "activeCall", 0], "priorSite"],
                             [["activeCall"], "set", ["at", "activeCall", 0], 0]),
            ("compareValues", ["slice", "choiceInfo", ["*", "j", 3], 3], ["slice", "choiceInfo", "j", 3]),
            ("compareValues", ["at", "activeCall", 0], 0),
            ("compareValues", ["?:", "merged", 3, ["!", "diff"]], ["!", "diff"]),
            ("compareValues", ["&&", "merged", ["at", "direction", "j"]], "merged"),
            ("compareValues", ["call", "relation", "k", 1], ["call", "relation", "k", 0]),
            ("compareValues", ["at", "orderedUse", ["at", "currentFn", 0]], 0),
            ("compareReads", ["at", "formA", ["at", "identity", "b"]],
                             ["at", "formA", ["at", "identity", "a"]]),
            ("compareReads", ["/", "pair", 1024], ["%", "pair", 1024]),
            ("compareReads", [">=", "pair", 0], 1),
            ("compareReads", ["call", "readExclusion", "alignment", ["at", "disjointCount", 0],
                              "predicate", "answer"], 1),
            ("compareReads", ["at", "readHead", "y"], ["at", "readHead", "x"]),
            ("refineOrder", ["*", "textRoute", "side"], "side"),
            ("refineOrder", ["==", ["at", "formKind", ["at", "formRow", "v"]], ["text", "#"]], 1),
            ("refineOrder", ["at", "hi", "opposite"], ["at", "lo", "opposite"]),
            ("refineOrder", ["?:", "textRoute", ["*", "textRoute", "side"], 3], 0),
            ("refineOrder", ["!", "side"], "side"),
            ("refineOrder", ["*", "route", "side"], "side"),
            ("refineOrder", ["<", "route", 0], [">", "route", 0]),
            ("refineOrder", ["call", "orderRoute", ["at", "identity", "v"],
                             ["at", "identity", "x"], ["at", "identity", "y"]], 1),
            ("refineOrder", ["call", "fixedEnd", "x", "y", ["at", "lo", "x"], ["at", "hi", "x"],
                             ["at", "lo", "y"], ["at", "hi", "y"], ["at", "lo", "v"], ["at", "hi", "v"]], "x"),
            ("refineOrder", ["at", "identity", ["?:", ["==", "fixed", "x"], "y", "x"]], ["at", "identity", "fixed"]),
            ("refineOrder", ["at", "disjointRight", "pos"], ["at", "disjointLeft", "pos"]),
            ("refineOrder", ["call", "chargeSteps", "steps", "pos"], ["call", "chargeSteps", "steps", 1]),
            ("refineOrder", ["call", "excludePoint", ["slice", "lo", "v", 1], ["slice", "hi", "v", 1], ["at", "lo", "fixed"]],
                            ["call", "excludePoint", ["slice", "lo", "v", 1], ["slice", "hi", "peer", 1], ["at", "lo", "fixed"]]),
            ("compareValues", ["!", "e"], ["==", "e", 1]),
            ("compareValues", ["<", ["at", "hi", ["call", "add", "a", "b", -1, "at"]], 0],
                              ["<=", ["at", "hi", ["call", "add", "a", "b", -1, "at"]], 0]),
            ("compareValues", ["call", "knownOrder", "originalLeft", "originalRight", 0],
                              ["call", "knownOrder", "originalRight", "originalLeft", 0]),
            ("compareValues", ["at", "formA", "firstRoot"], ["at", "formB", "firstRoot"]),
            ("compareValues", ["at", "formB", "lastRoot"], ["at", "formA", "lastRoot"]),
            ("compareValues", ["==", "inclusive", -2], ["==", "inclusive", 2]),
            ("compareValues", ["?:", ["at", "direction", "j"], ["at", "direction", "j"], "inclusive"],
                              ["at", "direction", "j"]),
            ("compareValues", ["call", "sameTermOperand", "a", "b", -2], ["call", "sameTermOperand", "a", "a", -2]),
            ("compareValues", ["&&", "diff", ["at", "opaque", "diff"]], ["at", "opaque", "a"]),
            ("compareReads", ["call", "sameTermOperand", "a", "b", -2], ["call", "sameTermOperand", "a", "b", 0]),
            ("compareValues", ["||", ["==", "k", 2], ["==", "k", 5]], ["||", ["==", "k", 2], ["==", "k", 4]]),
            ("compareReads", ["at", "activeCall", 0], 0),
            ("symbolicCall", ["at", "target", ["at", "child", ["+", ["*", "e", 8], "j"]]], ["at", "target", "e"]),
            ("symbolicCall", ["call", "proveWindow", ["at", "child", ["+", ["*", "e", 8], "j"]], "frame"], 0),
            ("symbolicCall", ["call", "symbolic", ["at", "pre", "s"], "base", 0],
                             ["call", "symbolic", ["at", "pre", "s"], "base", 1]),
            ("checkPath", ["call", "symbolic", ["at", "post", "s"], 0, 0],
                          ["call", "symbolic", ["at", "post", "s"], 0, 1]),
            ("symbolic", ["at", "op", "e"], ["at", "op", 0]),
            ("checkPath", ["call", "symbolic", ["at", "post", "s"], 0, 0],
                          ["call", "symbolic", ["at", "post", "s"], 0, 2]),
            ("symbolic", ["call", "symbolic", ["at", "child", ["+", ["*", "e", 8], 1]], "frame", "demand"], 0),
            ("compareValues", ["call", "sameTermOperand", "a", "b", 2],
                              ["call", "sameTermOperand", "b", "a", 2]),
            ("compareValues", ["-", "shifted", 2], ["-", 2, "shifted"]),
            ("compareValues", ["call", "relation", "k", "first"], 1),
            ("compareValues", ["call", "demandEnd", "last", "priorFirst", [">", "demand", 0],
                               "rightTruth", "atZero", "leftTruth"], "last"),
            ("compareValues", ["call", "strictSide", "k"], "ranks"),
            ("importBounds", ["||", ["==", ["at", "slot", "e"], 2], ["at", "opaque", "a"]],
                             ["at", "opaque", "a"]),
            ("importBounds", ["at", "activeCall", 0], 0),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_contract_import(changed), name + ": incorrect proof replay")
        def guard_bounds(upper):
            # The square rule reads the same pair of slices independently.
            direct = ["||", ["==", ["at", "op", "basis"], ["text", "id"]],
                      ["==", ["at", "op", "basis"], ["text", "at"]]]
            return ["call", "guardInput", direct, ["at", "slot", "basis"], ["at", "inputs", "s"],
                    ["slice", "lower", ["*", "s", 8], 8], ["slice", upper, ["*", "s", 8], 8]]

        for name, needle, replacement in [
            ("guardedFactor", ["at", "count", "e"], 2),
            ("guardedFactor", ["call", "guardChild", ["slice", "child", ["*", "e", 8], 3], "e", "kind", 1, "test"],
             ["call", "guardChild", ["slice", "child", ["*", "e", 8], 3], "e", "kind", 1, 1]),
            ("guardedFactor", ["call", "guardChild", ["slice", "child", ["*", "e", 8], 3], "e", "kind", 2, "test"], "b"),
            ("guardedFactor", ["?:", "b", ["call", "guardedFactor", "b", "multiplier"], 0], 1),
            ("guardedFactor", ["==", "kind", 4], ["==", "kind", 3]),
            ("guardedFactor", ["slice", "child", ["*", "subject", 8], 8],
             ["slice", "child", ["*", "multiplier", 8], 8]),
            ("guardedFactor", ["call", "identical", "b", "right"], ["call", "identical", "a", "right"]),
            ("guardedFactor", ["call", "identical", "subject", "multiplier"], 1),
            ("guardedFactor", ["at", "val", "literal"], ["at", "val", "subject"]),
            ("isolate", ["<", ["call", "guardedFactor", ["at", "pre", "s"], "basis"], 0],
             ["<=", ["call", "guardedFactor", ["at", "pre", "s"], "basis"], 0]),
            ("isolate", guard_bounds("upper"), guard_bounds("lower")),
            ("isolate", ["at", "slot", "basis"], ["at", "slot", "common"]),
            ("isolate", [["common"], "var", "basis", "common"], [["next"], "var", "basis", "next"]),
            ("isolate", ["call", "cancellation", ["call", "byte", "k", 0], "nz"],
             ["call", "cancellation", ["call", "byte", "k", 0], 1]),
        ]:
            changed = mutate_body(name, needle, replacement)
            rejects(lambda: check_contract_import(changed), name + ": incorrect zero evidence")
        for name in ("symbolicCall", "importBounds"):
            changed = json.loads(json.dumps(graph["procedures"]))
            body = next(p["body"] for p in changed if p["proc"] == name)
            if name == "symbolicCall":
                # Import the postcondition even if the child was exempt.
                body[14][4][-1][2][0] = "<="
            else:
                conjunction = next(s for s in body if s[1:3] == ["if", ["==", "k", ["text", "&&"]]])
                conjunction[2][2][1] = "||"
            rejects(lambda: check_contract_import(changed), name + ": accepted conditional evidence")
        changed = json.loads(json.dumps(graph["procedures"]))
        body = next(p["body"] for p in changed if p["proc"] == "symbolicCall")
        scalar = next(s for s in graph_statements(body) if s[1:3] == ["var", "v"])
        scalar[3][-2] = "base"
        rejects(lambda: check_contract_import(changed), "symbolicCall: argument read from callee")
        changed = json.loads(json.dumps(graph["procedures"]))
        body = next(p["body"] for p in changed if p["proc"] == "compareReads")
        current = next(s for s in graph_statements(body) if s[1:3] == ["var", "current"])
        current[3][2][2] = "a"
        rejects(lambda: check_contract_import(changed), "compareReads: visited left operand twice")
        for change in ("reverse", "shift"):
            changed = json.loads(json.dumps(graph["procedures"]))
            body = next(p["body"] for p in changed if p["proc"] == "importBounds")
            if change == "reverse":
                body[16][3][2:4] = ["b", "a"]
            else:
                body[19][3][0][3][4] = -1
            rejects(lambda: check_contract_import(changed), "importBounds: incorrect affine " + change)
        for needle, replacement in [
            (["call", "expandChoice", "pendingNodes", 0, 1, "x", "y"],
             ["call", "expandChoice", "pendingNodes", 0, 1, "x", "x"]),
            (["call", "expandChoice", "pendingNodes", "pos", "amount", "l", "r"],
             ["call", "expandChoice", "pendingNodes", "pos", "amount", "l", "l"]),
            (["call", "choicePeer", "b", "a", "second", "pos", ["slice", "pendingNodes", "pos", 1]],
             ["call", "choicePeer", "a", "b", "second", "pos", ["slice", "pendingNodes", "pos", 1]]),
            (["slice", "pendingArms", "pos", 1], ["slice", "pendingArms", 0, 1]),
            (["call", "selectPeers", "first", "second", "choiceTarget", "pendingArms", "pendingNodes", "amount"],
             ["call", "selectPeers", "second", "first", "choiceTarget", "pendingArms", "pendingNodes", "amount"]),
            (["call", "selectPeers", "first", "second", "choiceTarget", "pendingArms", "pendingNodes", "amount"],
             ["call", "selectPeers", "first", "second", "choiceTarget", "pendingArms", "pendingNodes", 8]),
            (["at", "identity", ["at", "env", ["+", "frame", ["at", "slot", "l"]]]], ["at", "slot", "l"]),
        ]:
            changed = mutate_body("collectChoices", needle, replacement)
            rejects(lambda: check_contract_import(changed), "collectChoices: invalid common row")
        changed = mutate_body("reuseProof", ["at", "proofStart", 0], 0)
        rejects(lambda: check_contract_import(changed), "reuseProof: charged previous proofs twice")
        changed = json.loads(json.dumps(graph["procedures"]))
        body = next(p["body"] for p in changed if p["proc"] == "reducedFormula")
        body[2][2][2][1] = "||"
        rejects(lambda: check_contract_import(changed), "reducedFormula: treated disjunction as conjunction")
        for helper, field in (("resetExtreme", 2), ("resetExtreme", 3),
                              ("projectSides", 2), ("projectSides", 3)):
            changed = json.loads(json.dumps(graph["procedures"]))
            body = next(p["body"] for p in changed if p["proc"] == "verify")
            call = next(s[2] for s in graph_statements(body)
                        if s[1] == "do" and s[2][:2] == ["call", helper])
            call[field] = "pendingNodes"
            rejects(lambda: check_contract_import(changed), "verify: wrong input to " + helper)
        for subject in ("targetRow", "candidate"):
            changed = mutate_body("symbolic", ["call", "containsRow", "pendingArms", "amount", subject],
                                  ["call", "containsRow", "pendingArms", 8, subject])
            rejects(lambda: check_contract_import(changed), "symbolic: searched unused alternatives")
        for name in ("proveUnique", "symbolic"):
            changed = json.loads(json.dumps(graph["procedures"]))
            body = next(p["body"] for p in changed if p["proc"] == name)
            start = next(s for s in graph_statements(body) if s[1:3] == ["var", "covered"])
            start[3] = 1
            rejects(lambda: check_contract_import(changed), name + ": skipped first candidate")
        changed = json.loads(json.dumps(graph["procedures"]))
        body = next(p["body"] for p in changed if p["proc"] == "reuseProof")
        decision = next(s for s in body if s[1:3] == ["var", "decision"])
        decision[3][-2] = 0
        rejects(lambda: check_contract_import(changed), "reuseProof: ignored dependency change")
        changed = json.loads(json.dumps(graph["procedures"]))
        body = next(p["body"] for p in changed if p["proc"] == "compareReads")
        choice = next(s for s in graph_statements(body) if s[1] == "do" and s[2][:2] == ["call", "recordChoice"])
        choice[2][-2] = 0
        rejects(lambda: check_contract_import(changed), "compareReads: skipped second alternative")
        changed = mutate_body("invoke", ["==", "k", ["text", "||"]], ["==", "k", ["text", "&&"]])
        rejects(lambda: check_frame_access(changed), "invoke: reversed lazy operator")
        changed = mutate_body("invoke", ["call", "resumePosition", "back"], 1)
        rejects(lambda: check_frame_access(changed), "invoke: repeated conditional arm")
        for name, before, after in [
            ("invoke", ["call", "argumentSlot", "frame", "j"], ["call", "argumentSlot", "frame", 0]),
            ("invoke", ["call", "childEdge", ["at", "returnPoint", "f"], "j"], ["call", "childEdge", "e", "j"]),
            ("invoke", ["at", "upper", "p"], ["at", "lower", "p"]),
            ("invoke", ["!", "ok"], "ok"),
            ("stepFlow", ["?:", "l", 1, "width"], 1),
            ("stepFlow", ["?:", "l", "x", 0], "x"),
            ("stepFlow", ["call", "elementAt", "owner", "frame", "base", "width",
                          ["?:", "l", ["at", "evalValue", ["at", "child", ["*", "l", 8]]], "remaining"]], 0),
        ]:
            changed = mutate_body(name, before, after)
            rejects(lambda: check_frame_access(changed), f"{name}: redirected argument or array access")
        changed = json.loads(json.dumps(graph["procedures"]))
        body = next(p["body"] for p in changed if p["proc"] == "stepFlow")
        for stmt in graph_statements(body):
            if stmt[1:3] == ["if", ["<", "address", 0]]:
                stmt[2][0] = "<="
                break
        rejects(lambda: check_frame_access(changed), "rejected legal address zero")
        check_mixed_inputs()
        check_projection()
        check_multiple_updates()
        check_scopes()
        check_array_precondition()
        check_borrowed_calls()
        check_slice_calls()
        check_slice_contract()
        check_segment_guards()
        check_order_mutations(graph["procedures"], specs, buffers)
        check_projection_mutations(graph["procedures"], specs, buffers)
        # The same dependencies and writable buffers can designate a different cell.
        for namespace, offset, replacement in (("fn", 2, "id"), ("intent", 5, 0), ("buf", 3, 0)):
            procedures = json.loads(json.dumps(graph["procedures"]))
            reader = "graphProcs" if namespace == "buf" else "readDeclaration"
            body = next(p["body"] for p in procedures if p["proc"] == reader)
            register = next(s[3] for s in graph_statements(body) if s[1] in ("var", "set")
                            and isinstance(s[3], list) and s[3][:2] == ["call", "registerSymbol"]
                            and s[3][2][1] == namespace + "Index")
            register[offset][2] = replacement
            rejects(lambda: check_symbol_writes(procedures, specs, buffers), namespace + ": incorrect registration cell")
        # A builtin must leave registration unsuccessful and share the duplicate diagnostic.
        lookup = ["call", "builtin", "name", ["call", "len", "name"], "builtinNames"]
        for before, after in [([[], "var", "inserted", 0], [[], "var", "inserted", 1]),
                              (["<", lookup, 0], ["<=", lookup, 0])]:
            changed = mutate_body("graphProcs", before, after)
            rejects(lambda: check_declarations(changed), "builtin accepted as buffer")
        # Keeping the tentative ID would let registration fail silently.
        procedures = json.loads(json.dumps(graph["procedures"]))
        body = next(p["body"] for p in procedures if p["proc"] == "readDeclaration")
        next(s for s in graph_statements(body) if "registerSymbol" in s[0])[2] = "at"
        rejects(lambda: check_declarations(procedures), "ignored symbol registration result")
        changed = json.loads(json.dumps(graph["functions"]))
        registration = next(f for f in changed if f["fn"] == "registerSymbol")
        registration["updates"][-1][2][-1] = "at"
        rejects(lambda: check_registration(changed), "duplicate may change location")
        for reader, index in (("readProcs", 0), ("graphFn", 0), ("graphFn", 1), ("graphFn", 2)):
            procedures = json.loads(json.dumps(graph["procedures"]))
            body = next(p["body"] for p in procedures if p["proc"] == reader)
            assignment = [s for s in graph_statements(body) if "readDeclaration" in s[0]][index]
            assignment[3][-1] = 1 - assignment[3][-1]
            rejects(lambda: check_declarations(procedures), reader + ": swapped declaration namespace")
        procedures = json.loads(json.dumps(graph["procedures"]))
        body = next(p["body"] for p in procedures if p["proc"] == "has")
        marker = next(s[3] for s in body if s[1] == "var" and s[3][:2] == ["call", "recordDependency"])
        marker[3][2] = 0
        rejects(lambda: check_symbol_writes(procedures, specs, buffers), "mismatched edge and marker")
        for index, replacement in ((-2, "list"), (-1, "k")):
            procedures = json.loads(json.dumps(graph["procedures"]))
            body = next(p["body"] for p in procedures if p["proc"] == "has")
            marker = next(s[3] for s in body if s[1] == "var" and s[3][:2] == ["call", "recordDependency"])
            marker[index] = replacement
            rejects(lambda: check_symbol_writes(procedures, specs, buffers), "wrong dependency interval")
        procedures = json.loads(json.dumps(graph["procedures"]))
        body = next(p["body"] for p in procedures if p["proc"] == "has")
        body[-1][2][-1] = "k"
        rejects(lambda: check_symbol_writes(procedures, specs, buffers), "bypassed dependency validation")
        main.body.block_items[-1].expr.iftrue.value = "0"
        rejects(lambda: entry(main), "ignored output failure")
        # A modified helper must fail even if its contract and output agree.
        for module in (False, True):
            from prove_strings import prove_join
            original = join_source(specs["emitJoin"], module)
            for old, wrong in [("n < 4096", "n <= 4096"), ("*a++;", "*b++;"), ("*b++;", "*b;"),
                               ("n++", "++n"), ("out.data[n] = 0", "out.data[n+1] = 0"),
                               ("data[4097]", "data[4096]"), ("*a) out", "*b) out")]:
                require(old in original, "stale join mutation")
                rejects(lambda: prove_join(original.replace(old, wrong, 1), module), "invalid join " + wrong)
            rejects(lambda: prove_join(original, not module), "incorrect target overflow policy")
        from prove_strings import prove_span
        original = span_source(specs["emitSpan"])
        for old, wrong in (("start < end", "start <= end"), ("s[start++]", "s[++start]"),
                           ("out.data[n++]", "out.data[++n]"), ("out.data[n] = 0", "out.data[n+1] = 0")):
            require(old in original, "stale span mutation")
            rejects(lambda: prove_span(original.replace(old, wrong)), "invalid span " + wrong)
        sign = definitions["f_factorSign"]
        mark = next(item for item in sign.body.block_items if isinstance(item, c.Decl))
        byte = mark.init.expr
        mark.init.expr = byte.expr
        rejects(lambda: translation.contracted(sign, specs["factorSign"], specs), "signed byte read")
        mark.init.expr = byte
        byte.expr.subscript.name = "v2"
        rejects(lambda: translation.contracted(sign, specs["factorSign"], specs), "incorrect separator index")
        sliced = definitions["f_spanText"]
        sliced.body.block_items[0].expr.args.exprs[1:] = sliced.body.block_items[0].expr.args.exprs[1:][::-1]
        rejects(lambda: translation.contracted(sliced, specs["spanText"], specs), "reversed span endpoints")
        ordering = definitions["f_joinText"]
        ordering.body.block_items[0].expr.args.exprs.reverse()
        rejects(lambda: translation.contracted(ordering, specs["joinText"], specs), "reversed string inputs")
        display = definitions["f_showView"]
        storage, view = display.body.block_items[2:4]
        view.init.name.name = "s3"
        rejects(lambda: translation.contracted(display, specs["showView"], specs), "wrong string storage")
        view.init.name.name = storage.name
        before = definitions["f_emitBefore"]
        comparison, = before.body.block_items
        right = comparison.expr.args.exprs[1]
        right.name.args.exprs[1].name = "v2"
        rejects(lambda: translation.contracted(before, specs["emitBefore"], specs), "wrong temporary in comparison")
        writer = definitions["w_cname"]
        writer.body.block_items[-1].expr.args.exprs[1].args.exprs[0].name.name = "v0"
        rejects(lambda: translation.boundary(writer, specs["cname"], stream=True), "writer uses wrong byte length")
        wrapper = definitions["z_assembleText"]
        wrapper.body.block_items[-1].expr.args.exprs[0].field.name = "other"
        rejects(lambda: translation.boundary(wrapper, specs["assembleText"]), "incorrect owned result")
        bound = definitions["z_joinText"]
        bound.body.block_items[-2].cond.expr.op = "<"
        rejects(lambda: translation.boundary(bound, specs["joinText"]), "excluded maximum length")
        text_order = definitions["f_precedes"]
        text_order.body.block_items[-1].expr.cond.left.args.exprs.reverse()
        rejects(lambda: translation.contracted(text_order, specs["precedes"], specs), "reversed string comparison")
        text_guard = definitions["z_precedes"]
        text_guard.body.block_items[1].cond.right.value = "4097"
        rejects(lambda: translation.boundary(text_guard, specs["precedes"]), "oversized string accepted")
        func = definitions["f_sourceBase"]
        expr = func.body.block_items[0].init
        require(isinstance(expr, c.BinaryOp) and expr.op == "*", "sourceBase multiplication")
        expr.op = "+"
        rejects(lambda: translation.contracted(func, specs["sourceBase"], specs), "changed arithmetic")
        guard = definitions["z_nextIndex"]
        guard.body.block_items[0].cond.left.op = "<="
        rejects(lambda: translation.boundary(guard, specs["nextIndex"]), "changed boundary")
        func = definitions["f_nextIndex"]
        branch = func.body.block_items[1]
        branch.cond.op = ">"
        rejects(lambda: translation.contracted(func, specs["nextIndex"], specs), "changed branch")
        sample = c_parser.CParser().parse("void example(void){(t[0]=v_a,t[1]=v_b,cl_sub(t[0],t[1]));}")
        call = sample.ext[0].body.block_items[0]
        expected = translation.runtime(["-", "a", "b"])
        translation.match(call, expected)
        call.exprs[-1].args.exprs.reverse()
        rejects(lambda: translation.match(call, expected), "reversed temporary arguments")
        literals = c_parser.CParser().parse(
            r'void f(void) { cl_literal(&l[0],"\077\077/n"); cl_literal(&l[0],"??/n"); cl_literal(&l[0],"\x4142"); }'
        ).ext[0].body.block_items
        expected = translation.runtime(["text", "??/n"], literals=iter([0]))
        translation.match(literals[0], expected)
        rejects(lambda: translation.match(literals[1], expected), "raw C trigraph")
        rejects(lambda: translation.match(literals[2], translation.runtime(["text", "A42"], literals=iter([0]))),
                "variable-width hexadecimal escape")

    print(f"Checked {len(specs)} strict core functions against standalone and embedded C, "
          f"{len(graph['procedures'])} procedures, "
          f"{total} statements and {len(buffers)} buffers against the C seed.")


project = ROOT / "compiler/compiler.cl"
graph = json.loads(subprocess.check_output([sys.argv[1], "graph", project, "--require-contracts",
                                            ROOT / "compiler/contracts.json"]))
effects = json.loads((ROOT / "compiler/effects.json").read_text(encoding="utf-8"))
source_path = Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT / "bootstrap/seed.c"
print("Generated C comparison" if len(sys.argv) > 2 else "Seed comparison and mutation checks", flush=True)
check(source_path.read_text(encoding="utf-8"), graph, effects)
check_builtin_calls(sys.argv[1])
check_reserved_names(sys.argv[1])


def output_positions(spec):
    targets = translation.update_parameters(spec)
    return [i for i, param in enumerate(spec["inputs"]) if param[0] in targets]


def module_ast(path, name, spec):
    module = subprocess.check_output([sys.argv[1], "emit-module", path, name, "--strict"], text=True)
    header = subprocess.check_output([sys.argv[1], "emit-header", path, name, "--strict"], text=True)
    require(module.startswith(header), f"{name}: public header differs from module")
    positions = output_positions(spec)
    widths = ["t" if p[1] == ["string"] else translation.view_extent(p) or 0 for p in spec["inputs"]]
    prefix = ["v3", len(positions)] if len(positions) > 1 else ["v2" if positions else "v1"]
    # String results have their own link tag before the argument count.
    result_tag = ["t"] if spec["output"] == ["string"] else []
    layout = "_".join(map(str, [*prefix, *positions, *result_tag, len(widths), *widths, name]))
    if "t" in widths or result_tag:
        require(header.startswith(TEXT_HEADER), f"{name}: missing public text representation")
    if header.startswith(TEXT_HEADER):
        # Integer entries in the compiler project also receive the shared
        # definitions. Validate them before inspecting just the entry ABI.
        helpers = "".join(TEXT_HELPERS)
        if path == ROOT / "compiler/core.cl":
            helpers += join_source(next(f for f in graph["functions"] if f["fn"] == "emitJoin"), True)
            helpers += span_source(next(f for f in graph["functions"] if f["fn"] == "emitSpan"))
        require(module.startswith(header + helpers), "incorrect module text helpers")
        header = header[len(TEXT_HEADER):]
    directives = [line for line in header.splitlines() if line.startswith("#")]
    require(directives == [
        f"#ifdef CL_API_DEFINED_{name}", f"#ifndef CL_LAYOUT_{layout}",
        "#error incompatible Codelang parameter layout", "#endif", "#else",
        f"#define CL_API_DEFINED_{name}", f"#define CL_LAYOUT_{layout}",
        f"#define cl_api_{name} cl_entry_{layout}", "#endif"
    ], f"{name}: wrong public layout or link name")
    if positions:
        parallel = subprocess.check_output([sys.argv[1], "emit-parallel", path, name, "--strict"], text=True)
        require(parallel == module, f"{name}: mutable procedure emitted as parallel dataflow")
    if module.startswith(TEXT_HEADER):
        module = header + module[len(TEXT_HEADER + header + helpers):]
    return c_parser.CParser().parse("\n".join(line for line in module.splitlines() if not line.startswith("#")))


def compare_api(unit, spec):
    """Construct the public interface independently from parameter positions and ranges."""
    def literal(x):
        return "(-9223372036854775807LL - 1LL)" if int(x) == -(1 << 63) else f"{x}LL"

    name = spec["fn"]
    positions = output_positions(spec)
    structs, parameters, checks = [], [], []
    slots = {}
    for i, param in enumerate(spec["inputs"]):
        slots[param[0]] = f"v{i}"
        if param[1] == ["string"]:
            parameters.append(f"struct cl_string input{i}")
            checks.append(f"const char *v{i}=input{i}.data;")
            checks.append(f"if(cl_text_length(v{i})<0) return r;")
            continue
        width = translation.view_extent(param)
        lo, hi = map(literal, param[1][:2])
        if width:
            tag = f"struct cl_arg_{name}_{i}"
            structs.append(f"{tag} {{long long data[{width}];}};")
            parameters.append(f"{tag} input{i}")
            qualifier = "" if i in positions else "const "
            checks.append(f"{qualifier}long long *v{i}=input{i}.data;")
            checks.append(f"for(int j=0;j<{width};++j) if(v{i}[j]<{lo} || v{i}[j]>{hi}) return r;")
        else:
            parameters.append(f"long long v{i}")
            checks.append(f"if(v{i}<{lo} || v{i}>{hi}) return r;")
    result = f"struct cl_result_{name}"
    fields = {i: "updated" if len(positions) == 1 else f"updated{i}" for i in positions}
    members = "".join(f"struct cl_arg_{name}_{i} {field};" for i, field in fields.items())
    text_result = spec["output"] == ["string"]
    value_type = "struct cl_string" if text_result else "long long"
    structs.append(f"{result} {{int status; {value_type} value; {members}}};")
    signature = f"{result} cl_api_{name}({', '.join(parameters) or 'void'})"
    zero = "{{0}}" if text_result else "0"
    init = f"{result} r = " + "{1," + zero + ",{{0}}" * len(fields) + "};"
    guard = "r.status=2; if(!predicate) return r;" if spec["requires"] is not None else ""
    call = f"r.value=f_{name}({','.join(slots.values())});"
    copies = "".join(f"r.{field}=input{i};" for i, field in fields.items())
    expected = c_parser.CParser().parse("".join(structs) + signature + ";" + signature + "{"
        + init + "".join(checks) + guard + call + copies + "r.status=0;return r;}").ext
    actual = [node for node in unit.ext if not isinstance(node, c.FuncDef) or node.decl.name == "cl_api_" + name]
    require(len(actual) == len(expected) and isinstance(actual[-1], c.FuncDef), f"{name}: wrong API declarations")
    if guard:
        index = len(checks) + 2
        body = actual[-1].body.block_items or []
        require(len(body) > index and isinstance(body[index], c.If), f"{name}: missing precondition")
        strings = {p[0] for p in spec["inputs"] if p[1] == ["string"]}
        translation.match(body[index].cond, ("!", translation.pure(spec["requires"], slots, translation.width(spec), strings)))
        expected[-1].body.block_items[index].cond = body[index].cond
    require(list(map(structure, actual)) == list(map(structure, expected)), f"{name}: wrong public ABI or result")


def compare_output(path, spec):
    name = spec["fn"]
    text = subprocess.check_output([sys.argv[1], "emit-c", path, name, "--strict"], text=True)
    # RuntimeEntry also emits this signature inside a C string literal.
    marker = "\nint main("
    require(text.count(marker) == 1, f"{name}: missing or repeated CLI entry")
    main_text = text[text.index(marker) + 1:]
    # Verify both text argument branches before parsing the portable one.
    # A preceding array consumes its full width on the command line.
    offset = 1
    for i, param in enumerate(spec["inputs"]):
        if param[1] == ["string"]:
            portable = f"    const char *v{i}=argv[{offset}];"
            check = f"    if (!v{i} || strlen(v{i})>4096) return 2;"
            branches = f"""#ifdef _WIN32
    char utf8{i}[4097];
    const char *v{i}=cl_text_arg(argc,{offset},utf8{i});
#else
{portable}
#endif
{check}"""
            require(main_text.count(branches) == 1, f"{name}: wrong text argument {i}")
            main_text = main_text.replace(branches, portable + "\n" + check)
        offset += translation.view_extent(param) or 1
    entry_nodes = c_parser.CParser().parse(main_text).ext
    require(len(entry_nodes) == 1 and isinstance(entry_nodes[0], c.FuncDef)
            and entry_nodes[0].decl.name == "main", f"{name}: wrong CLI entry")
    main = entry_nodes[0].body.block_items
    args = ",".join(f"v{i}" for i in range(len(spec["inputs"])))
    copies = "".join(
        f'for(int j=0;j<{spec["inputs"][i][2][0]};++j) if(printf(" %lld",v{i}[j])<0) return 2;'
        for i in output_positions(spec))
    text_result = spec["output"] == ["string"]
    value_type = "struct cl_string" if text_result else "long long"
    output = '"%s",result.data' if text_result else '"%lld",result'
    tail = c_parser.CParser().parse(f"""
        int main(void) {{
            {value_type} result=f_{name}({args});
            if(printf({output})<0) return 2;
            {copies}
            return putchar('\\n')==EOF || fflush(stdout) ? 2 : 0;
        }}
    """).ext[0].body.block_items
    require(list(map(structure, main[-len(tail):])) == list(map(structure, tail))
            and not any(refs(node) & {"f_" + name, "printf", "putchar"} for node in main[:-len(tail)]),
            f"{name}: wrong update output order or repeated call")


def check_module(path, name, unit=None):
    graph = json.loads(subprocess.check_output([sys.argv[1], "graph", path, "--strict"]))
    effects = json.loads(subprocess.check_output([sys.argv[1], "effects", path, "--strict"]))
    specs, access = tables(graph, effects)
    require(access.keys() == specs.keys(), "module effects do not match graph")
    if unit is None:
        unit = module_ast(path, name, specs[name])
    compare_api(unit, specs[name])
    if "updates" in specs[name]:
        compare_output(path, specs[name])
    functions = [n for n in unit.ext if isinstance(n, c.FuncDef)]
    defs = {n.decl.name: n for n in functions}
    needed, pending = set(), [name]
    while pending:
        key = pending.pop()
        if key not in needed:
            needed.add(key)
            pending.extend(access[key]["calls"])
    require(len(defs) == len(functions) and set(defs) == {"cl_api_" + name} | {"f_" + k for k in needed},
            f"{name}: missing or extra module definition")
    peaks = {}
    for symbol, fn in defs.items():
        if symbol.startswith("f_"):
            key = symbol[2:]
            compare_checked(fn, specs[key], specs, access[key], peaks)
    return defs, specs


# The logical length has no executable C load at declaration. It must still
# be visible in the graph and determine the reserved storage in C.
defs, specs = check_module(ROOT / "examples/length.cl", "readBack")
read_back = specs["readBack"]
read_back["body"][0][0] = []
rejects(lambda: translation.contracted(defs["f_readBack"], read_back, specs), "missing length dependency")
read_back["body"][0][0] = ["n"]
defs["f_readBack"].body.block_items[0].type.dim.value = "63"
rejects(lambda: translation.contracted(defs["f_readBack"], read_back, specs), "short variable-length storage")
check_module(ROOT / "examples/count.cl", "store")
check_module(ROOT / "examples/inventory.cl", "twoOrders")


# Read-only arrays and nested forwarding in the freestanding module.
defs, specs = check_module(ROOT / "examples/views.cl", "localPick")
node = specs["pick"]["nodes"][0]
node["depends"].remove("index")
rejects(lambda: translation.contracted(defs["f_pick"], specs["pick"], specs), "missing index dependency")
node["depends"].append("index")
relay = specs["relay"]
rejects(lambda: translation.contracted(defs["f_relay"], dict(relay, uses=[]), specs),
        "omitted child intent")
local = defs["f_localPick"]
local.body.block_items[0].storage = ["static"]
rejects(lambda: translation.contracted(local, specs["localPick"], specs), "persistent local array")
param = defs["f_pick"].decl.type.args.params[0]
param.type.type.quals = []
try:
    translation.contracted(defs["f_pick"], specs["pick"])
except ValueError as exc:
    require("read-only input" in str(exc), "unexpected view validation failure")
else:
    raise ValueError("accepted writable view parameter")

# The same update is forwarded first at slot 0, then at slot 1. Check all
# three definitions and the public by-value boundary of the final callee.
updates = ROOT / "examples/updates.cl"
defs, specs = check_module(updates, "localUpdate")
for name in ("replace", "forward"):
    require(specs[name].get("updates") == ["data", "position", "value"], f"{name}: wrong update")
bad_update = dict(specs["replace"], updates=["position", "position", "value"])
rejects(lambda: translation.contracted(defs["f_replace"], bad_update), "scalar update target")

# Verify the zeroed failure result, all guards and the order of the call
# and copy. Copying before the call would silently return the old array.
expected = c_parser.CParser().parse("""
    struct cl_arg_replace_1 { long long data[4]; };
    struct cl_result_replace { int status; long long value; struct cl_arg_replace_1 updated; };
    struct cl_result_replace cl_api_replace(long long v0, struct cl_arg_replace_1 input1, long long v2) {
        struct cl_result_replace r = {1, 0, {{0}}};
        if (v0 < 0LL || v0 > 3LL) return r;
        long long *v1 = input1.data;
        for (int j=0; j<4; ++j)
            if (v1[j] < 0LL || v1[j] > 100LL) return r;
        if (v2 < 0LL || v2 > 100LL) return r;
        r.value = f_replace(v0, v1, v2);
        r.updated = input1;
        r.status = 0;
        return r;
    }
""").ext
module = module_ast(updates, "replace", specs["replace"])
check_module(updates, "replace", module)
public = module.ext
require([structure(node) for node in (public[0], public[1], public[-1])] ==
        [structure(node) for node in expected], "wrong array update ABI or result")

# The source order of updates is observable in the graph. Output order
# instead follows the declaration, with a single copy per writable array.
exchange = ROOT / "examples/exchange.cl"
_, swaps = check_module(exchange, "exchange")
require(swaps["exchange"]["updates"] == [
    ["data", "i", ["at", "data", "j"]], ["data", "j", ["at", "data", "i"]]
], "same-array exchange graph")
across = swaps["exchangeAcross"]
require(across["updates"] == [
    ["right", "other", ["at", "left", "pos"]], ["left", "pos", ["at", "right", "other"]]
], "cross-array exchange graph")
module = module_ast(exchange, "exchangeAcross", across)
check_module(exchange, "exchangeAcross", module)
body = module.ext[-1].body.block_items
body[-4].rvalue.name = "input2"
rejects(lambda: compare_api(module, across), "wrong array returned in updated0")
body[-4].rvalue.name = "input0"
body[0].init.exprs[-1].exprs[0].exprs[0].value = "1"
rejects(lambda: compare_api(module, across), "nonzero second array on failure")

# Both the verified dataflow and procedure backends pass a window of a
# larger argument. The graph must preserve its base, offset and length.
slices = ROOT / "examples/slices.cl"
for name, child in (("sumAt", "pairSum"), ("swapAt", "swapPair")):
    _, specs = check_module(slices, name)
    outer = specs[name]
    expr = outer["nodes"][-1]["expr"] if "nodes" in outer else outer["body"][-1][-1]
    require(expr == ["call", child, ["slice", "data", "start", 2]], f"{name}: wrong slice graph")

# The public boundary checks non-overlap. The verified call itself
# requires no dynamic check or temporary copy of the two windows.
_, segments = check_module(ROOT / "examples/segments.cl", "movePair")
move = segments["movePair"]
require(move["requires"] == ["||", ["<=", ["+", "to", 2], "from"], ["<=", ["+", "from", 2], "to"]],
        "movePair: wrong disjointness contract")
require(move["body"][-1][-1] == ["call", "copyPair", ["slice", "data", "to", 2], ["slice", "data", "from", 2]],
        "movePair: wrong window projection")

# Check the by-value API for every multi-output writer and for writers
# with both text and mutable array inputs, including a single output.
for contract in graph["functions"]:
    writes = translation.update_parameters(contract)
    if len(writes) > 1 or (writes and any(p[1] == ["string"] for p in contract["inputs"])):
        check_module(ROOT / "compiler/core.cl", contract["fn"])
