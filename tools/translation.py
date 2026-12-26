"""Structural translation validation for Codelang expressions.

Interpret the emitted C AST and the checked graph as small expression trees.
The graph describes values, not C slots. For the runtime dialect, reconstruct
the sequencing, temporary slots and checked operators independently. No C
code is executed by this checker.
"""
from collections import Counter
import re
from typing import NamedTuple

from pycparser import c_ast as c

JSON_MAX = (1 << 53) - 1
I64_MAX = (1 << 63) - 1


def expect(ok, node, reason):
    if not ok:
        raise ValueError(f"{getattr(node, 'coord', None)}: {reason}")


def args(node):
    return node.args.exprs if node.args else []


def tree(n):
    if isinstance(n, c.ID):
        return n.name
    if isinstance(n, c.Constant):
        if n.type == "string":
            # C11 can replace trigraphs before tokenization and consumes all
            # following hex digits in a hexadecimal escape. Accept only the
            # emitter's printable bytes and fixed-width octal escapes.
            expect(re.fullmatch(r'"(?:(?=[ -~])[^"?\\]|\\[0-3][0-7]{2})*"', n.value),
                   n, "unexpected C string encoding")
            encoded = n.value[1:-1].encode("ascii")
            return ("bytes", re.sub(rb"\\([0-3][0-7]{2})",
                                    lambda m: bytes([int(m[1], 8)]), encoded))
        token = re.fullmatch(r"(0|[1-9][0-9]{0,18})(LL)?", n.value)
        expect(token and int(token[1]) <= I64_MAX, n, "unexpected C literal")
        return ("number", n.value)
    if isinstance(n, c.StructRef):
        expect(n.type == "." and isinstance(n.field, c.ID) and n.field.name == "data",
               n, "expected owned string payload")
        return ("data", tree(n.name))
    if isinstance(n, c.Cast):
        expect(isinstance(n.to_type, c.Typename) and not n.to_type.quals and not n.to_type.align,
               n, "unexpected cast")
        target = n.to_type.type
        if (isinstance(target, c.TypeDecl) and isinstance(target.type, c.IdentifierType)
                and target.type.names == ["unsigned", "char"]):
            integer_type(target, "unsigned char")
            return ("byte-cast", tree(n.expr))
        integer_type(target, "long long")
        return ("integer-cast", tree(n.expr))
    if isinstance(n, c.FuncCall):
        return ("call", tree(n.name), *map(tree, args(n)))
    if isinstance(n, c.ArrayRef):
        return ("at", tree(n.name), tree(n.subscript))
    if isinstance(n, c.BinaryOp):
        return (n.op, tree(n.left), tree(n.right))
    if isinstance(n, c.UnaryOp):
        return (n.op, tree(n.expr))
    if isinstance(n, c.Assignment):
        return (n.op, tree(n.lvalue), tree(n.rvalue))
    if isinstance(n, c.TernaryOp):
        return ("?:", tree(n.cond), tree(n.iftrue), tree(n.iffalse))
    if isinstance(n, c.ExprList):
        return ("sequence", *map(tree, n.exprs))
    raise ValueError(f"{n.coord}: unsupported C expression {type(n).__name__}")


def identifier(x):
    return isinstance(x, str) and re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", x) is not None


def width(contract):
    if "arithmetic" not in contract:
        return 32
    if contract["arithmetic"] != "i64":
        raise ValueError("unknown arithmetic width")
    return 64


def number(x, bits=64):
    """Decode the graph's exact decimal spelling before comparing C tokens."""
    if isinstance(x, str):
        if not re.fullmatch(r"-?[1-9][0-9]{15,18}", x) or abs(int(x)) <= JSON_MAX:
            raise ValueError("invalid quoted integer")
        x = int(x)
    elif type(x) is not int or abs(x) > JSON_MAX:
        raise ValueError("invalid JSON integer")
    if not -(1 << (bits - 1)) <= x < (1 << (bits - 1)):
        raise ValueError(f"integer outside i{bits}")
    if x == -I64_MAX - 1:
        return ("-", ("-", ("number", str(I64_MAX) + "LL")), ("number", "1LL"))
    n = ("number", str(abs(x)) + "LL")
    return ("-", n) if x < 0 else n


def temp(j):
    return ("at", "t", ("number", str(j)))


ARITHMETIC = {"+": "cl_add", "-": "cl_sub", "*": "cl_mul", "/": "cl_div", "%": "cl_mod"}
BINARY = {*ARITHMETIC, "==", "!=", "<", ">", "<=", ">=", "&&", "||"}


def operation(expr, raw=False):
    """Check the CL grammar before matching a potentially equally malformed C tree."""
    if not expr or not isinstance(expr[0], str):
        raise ValueError("missing operator")
    op, *args = expr
    if op == "call":
        valid = 1 <= len(args) <= 9 and identifier(args[0])
    elif op == "at":
        valid = len(args) == 2 and identifier(args[0])
    elif not raw and op == "span":
        valid = len(args) == 3 and identifier(args[0])
    elif op == "text":
        valid = (len(args) == 1 and isinstance(args[0], str) and "\0" not in args[0]
                 and (raw or len(args[0].encode("utf-8")) <= 4096))
    elif not raw and op == "#":
        valid = len(args) == 1
    else:
        valid = ((op in ("!", "-") and len(args) == 1) or
                 (op in BINARY and len(args) == 2) or (op == "?:" and len(args) == 3))
    if not valid:
        raise ValueError(f"invalid operator or operand count: {op!r}, {len(args)}")
    return op, args


def pure(expr, slots, bits=64, strings=(), *, owned=False, contracts=None):
    """Reconstruct the strict core's C expression and validate its result kind."""
    def lower(node):
        if not isinstance(node, list):
            if identifier(node):
                return slots[node], node in strings
            return number(node, bits), False
        op, args = operation(node)
        if op == "text":
            return ("bytes", args[0].encode("utf-8")), True
        if op == "call":
            callee = (contracts or {}).get(args[0])
            values = []
            for i, arg in enumerate(args[1:]):
                if isinstance(arg, list) and arg[:1] == ["slice"]:
                    name, offset = array_argument(arg)
                    index = pure(offset, slots, bits, strings, contracts=contracts)
                    values.append(("+", slots[name], index))
                    continue
                value, text = lower(arg)
                if text != bool(callee and callee["inputs"][i][1] == ["string"]):
                    raise ValueError("unexpected string argument in strict compiler core")
                values.append(value)
            result = ("call", "f_" + args[0], *values)
            if callee and callee.get("output") == ["string"]:
                return ("data", result), True
            return result, False
        parts = [lower(x) for x in args]
        values = [value for value, _ in parts]
        kinds = [text for _, text in parts]
        if op == "#":
            if not kinds[0]:
                raise ValueError("expected string length operand")
            return ("integer-cast", ("call", "cl_text_length", values[0])), False
        if op == "at" and kinds == [True, False]:
            # char may be signed. Recover the byte before widening it.
            return ("integer-cast", ("byte-cast", ("at", *values))), False
        if op == "span":
            if kinds != [True, False, False]:
                raise ValueError("expected string and two span indices")
            return ("data", ("call", "cl_text_span", *values)), True
        if any(kinds):
            if op == "?:" and kinds == [False, True, True]:
                return ("?:", *values), True
            if op == "+" and all(kinds):
                return ("data", ("call", "cl_text_join", *values)), True
            if op in ("==", "!=", "<", "<=", ">", ">=") and all(kinds):
                return (op, ("call", "cl_text_different", *values), ("number", "0")), False
            raise ValueError("unsupported string operands in strict compiler core")
        return (op, *values), False

    value, text = lower(expr)
    if text != owned:
        raise ValueError("unexpected string result in strict compiler core")
    if owned:
        # Only a fresh structure may escape. Borrowed strings must be
        # copied before the end of this full expression.
        return value[1] if value[0] == "data" else ("call", "cl_text_join", value, ("bytes", b""))
    return value


def view_extent(param):
    if len(param) == 2:
        return None
    layout = param[2] if len(param) == 3 else None
    if (not isinstance(layout, list) or not layout or type(layout[0]) is not int
            or not 1 <= layout[0] <= 1024):
        raise ValueError("invalid fixed input extent")
    return layout[0]


def array_argument(arg, extent=None):
    """Return the borrowed base and optional offset, never a new alias identity."""
    if identifier(arg):
        return arg, None
    if (not isinstance(arg, list) or len(arg) != 4 or arg[0] != "slice"
            or not identifier(arg[1]) or arg[2] is None or type(arg[3]) is not int
            or not 1 <= arg[3] <= 1024 or (extent is not None and arg[3] != extent)):
        raise ValueError(f"invalid array or slice argument {arg!r}")
    return arg[1], arg[2]


def slice_limit(buffer, extent):
    """One beyond the last valid starting index, computed from the actual array."""
    capacity = ("/", ("sizeof", buffer), ("sizeof", ("at", buffer, ("number", "0"))))
    return ("+", ("-", capacity, ("number", str(extent))), ("number", "1"))


class Borrow(NamedTuple):
    name: str
    offset: object  # None for a whole array, otherwise a graph expression
    extent: int
    capacity: int
    writable: bool

    def in_bounds_literal(self):
        return type(self.offset) is int and 0 <= self.offset <= self.capacity - self.extent

    def local_shift(self):
        """A stable local base and its displacement, without evaluating any call."""
        if identifier(self.offset):
            return self.offset, 0
        if isinstance(self.offset, list) and len(self.offset) == 3:
            op, a, b = self.offset
            if op == "+" and identifier(b):
                a, b = b, a
            if op in ("+", "-") and identifier(a) and type(b) is int and 0 <= b < 1048576:
                return a, b if op == "+" else -b
        return None, 0


def alias_pairs(views):
    """Identify the pairs that still require a disjointness check."""
    pairs = []
    for j, right in views.items():
        for i, left in views.items():
            if i >= j or left.name != right.name or not (left.writable or right.writable):
                continue
            if left.offset is None or right.offset is None:
                raise ValueError("aliased whole-array update argument")
            if left.in_bounds_literal() and right.in_bounds_literal():
                if left.offset < right.offset + right.extent and right.offset < left.offset + left.extent:
                    raise ValueError("overlapping slice update arguments")
                continue
            x, a = left.local_shift()
            y, b = right.local_shift()
            if x and x == y and (a + left.extent <= b or b + right.extent <= a):
                continue
            pairs.append((i, j))
    return pairs


def alias_guard(left, left_width, right, right_width):
    before = ("<=", ("+", left, ("number", str(left_width))), right)
    after = ("<=", ("+", right, ("number", str(right_width))), left)
    return ("?:", ("||", before, after), ("number", "0"), ("call", "cl_stop", ("bytes", b"update-alias")))


def borrowed_arguments(contract, arguments, buffers):
    """Recover the backing buffer and extent of each raw array argument."""
    if contract is None:
        return {}
    if len(arguments) != len(contract["inputs"]):
        raise ValueError("wrong number of boundary arguments")
    updates = update_parameters(contract)
    borrowed = {}
    for i, param in enumerate(contract["inputs"]):
        extent = view_extent(param)
        if extent is not None:
            name, offset = array_argument(arguments[i], extent)
            capacity = buffers.get(name, 0) if buffers else 0
            if capacity < extent or (offset is None and capacity != extent):
                raise ValueError(f"expected a buffer of length {extent} for {param[0]}")
            borrowed[i] = Borrow(name, offset, extent, capacity, param[0] in updates)
    return borrowed


def runtime(expr, base=0, contracts=None, buffers=None, literals=None, *, stream=False):
    if not isinstance(expr, list):
        if identifier(expr) and buffers is not None and expr in buffers:
            raise ValueError("buffer used as a scalar")
        return "v_" + expr if identifier(expr) else number(expr)

    def operand(value, offset=base):
        return runtime(value, offset, contracts, buffers, literals)

    op, children = operation(expr, raw=True)
    if op == "text":
        if not children[0]:
            return number(0)
        index = next(literals, None) if literals is not None else None
        if index is None:
            raise ValueError("missing literal cell")
        return ("call", "cl_literal", ("&", ("at", "l", ("number", str(index)))),
                ("bytes", children[0].encode("utf-8")))
    if op == "at":
        return ("call", "AT", "b_" + children[0], operand(children[1]))
    if op in ("!", "&&", "||", "?:"):
        return (op, *(operand(arg) for arg in children))
    if op == "-" and len(children) == 1:
        return ("call", "cl_sub", ("number", "0"), operand(children[0]))
    borrowed = {}
    if op == "call":
        name, *children = children
        borrowed = borrowed_arguments(contracts.get(name) if contracts else None, children, buffers)
        target = ("call", ("w_" if stream else "z_") + name)
    elif op in ARITHMETIC:
        target = ("call", ARITHMETIC[op])
    else:
        target = (op,)
    values, saved = [], []
    for i, child in enumerate(children):
        slot = base + len(saved)
        if i in borrowed:
            view = borrowed[i]
            buffer = "b_" + view.name
            if view.offset is not None:
                guard = ("call", "cl_index", operand(view.offset, slot), slice_limit(buffer, view.extent))
                saved.append(("=", temp(slot), guard))
                values.append(("+", buffer, temp(slot)))
            else:
                values.append(buffer)
        else:
            values.append(temp(slot))
            saved.append(("=", temp(slot), operand(child, slot)))
    for i, j in alias_pairs(borrowed):
        saved.append(alias_guard(values[i][2], borrowed[i].extent, values[j][2], borrowed[j].extent))
    final = (*target, *values)
    return ("sequence", *saved, final) if saved else final


def match(node, expected):
    actual = tree(node)
    expect(actual == expected, node, f"translation mismatch: expected {expected!r}, got {actual!r}")


def runtime_statement(item, action, operands, store=None, contracts=None, buffers=None, literals=None):
    def value(expr, base=0):
        return runtime(expr, base, contracts, buffers, literals)

    if action == "var":
        declaration(item, initialized=True)
        integer_type(item.type, "V")
        match(item.init, value(operands[1]))
    elif action == "set":
        dest, rhs = operands
        if isinstance(dest, list):
            expect(len(dest) == 3 and dest[0] == "at" and identifier(dest[1]), item, "invalid buffer store")
            buffer = "b_" + dest[1]
            match(item, ("=", temp(0), ("call", "CL_INDEX", buffer, value(dest[2]))))
            match(store, ("=", ("at", buffer, temp(0)), value(rhs, 1)))
        else:
            match(item, ("=", value(dest), value(rhs)))
    elif action in ("if", "while"):
        match(item.cond, value(operands[0]))
    elif action == "return":
        match(item.expr, ("call", "cl_leave", value(operands[0])))
    elif action == "stream":
        expr, = operands
        expect(isinstance(expr, list) and len(expr) == 3 and expr[:2] == ["call", "put"]
               and isinstance(expr[2], list) and len(expr[2]) >= 2 and expr[2][0] == "call",
               item, "invalid stream sink")
        call = expr[2]
        check_writer(item, (contracts or {}).get(call[1]))
        match(item, runtime(call, 0, contracts, buffers, literals, stream=True))
    elif action == "do":
        match(item, value(operands[0]))
    else:
        raise ValueError(f"unknown statement {action}")


def declaration(node, *, static=False, readonly=False, initialized=False):
    """Storage duration and initial state are part of the program semantics."""
    expect(isinstance(node, c.Decl) and not node.funcspec and not node.align
           and node.bitsize is None, node, "unexpected declaration")
    expect(node.storage == (["static"] if static else []), node, "storage class")
    expect(node.quals == (["const"] if readonly else []), node, "declaration qualifiers")
    expect((node.init is not None) == initialized, node, "initialization")


def integer_type(t, spelling, *, readonly=False):
    expect(isinstance(t, c.TypeDecl) and isinstance(t.type, c.IdentifierType)
           and not t.align and t.type.names == spelling.split(), t, "integer representation")
    expect(t.quals == (["const"] if readonly else []), t,
           "read-only input" if readonly else "integer qualifiers")


def array_length(t, spelling, *, readonly=False):
    expect(isinstance(t, c.ArrayDecl) and not t.dim_quals and isinstance(t.dim, c.Constant)
           and t.dim.type == "int" and re.fullmatch("[1-9][0-9]*", t.dim.value),
           t, "fixed decimal array extent")
    integer_type(t.type, spelling, readonly=readonly)
    return int(t.dim.value)


def runtime_array(decl, *, static):
    declaration(decl, static=static)
    return array_length(decl.type, "V")


def runtime_prefix(body):
    items = body.block_items or []
    expect(2 <= len(items) <= 4 and isinstance(items[-1], c.Compound), body, "procedure body")
    match(items[-2], ("call", "cl_enter"))
    prefix = items[:-2]
    count = cells = 0
    if prefix and isinstance(prefix[0], c.Decl) and prefix[0].name == "t":
        count = runtime_array(prefix.pop(0), static=False)
        expect(count <= 64, body, "temporary storage")
    if prefix:
        cells = runtime_array(prefix[0], static=True)
        expect(len(prefix) == 1 and prefix[0].name == "l" and cells <= 131071, body, "literal storage")
    return count, cells


def update_clauses(contract):
    """Accept one flat update or two to sixteen ordered update triples."""
    if "updates" not in contract:
        return []
    clauses = contract["updates"]
    if ("body" not in contract or contract.get("unverified")
            or not isinstance(clauses, list) or not clauses):
        raise ValueError("invalid array update contract")
    if identifier(clauses[0]):
        clauses = [clauses]
    elif not 2 <= len(clauses) <= 16:
        raise ValueError("invalid number of array updates")
    seen = []
    for clause in clauses:
        if not isinstance(clause, list) or len(clause) != 3 or not identifier(clause[0]):
            raise ValueError("invalid array update triple")
        targets = [p for p in contract["inputs"] if p[0] == clause[0]]
        if len(targets) != 1 or view_extent(targets[0]) is None:
            raise ValueError("update target must be a fixed array input")
        if clause[:2] in seen:
            raise ValueError("duplicate array update location")
        seen.append(clause[:2])
    return clauses


def update_parameters(contract):
    """The ABI orders unique writable targets by parameter, not clause."""
    targets = {clause[0] for clause in update_clauses(contract)}
    return tuple(p[0] for p in contract["inputs"] if p[0] in targets)


def update_effect(contract):
    names = update_parameters(contract)
    if not names:
        return None
    return names[0] if len(names) == 1 else list(names)


class View(NamedTuple):
    length: int
    lower: int
    upper: int
    access: str
    units: tuple


def view_units(param):
    return (param[1][2] if len(param[1]) > 2 else None, param[2][1] if len(param[2]) > 1 else None)


def product_unit(left, right, divide):
    """Combine the normalized unit factors in a product or quotient."""
    factors = Counter()
    for unit, scale in ((left, 1), (right, -1 if divide else 1)):
        if unit and unit != "$literal":
            for op, name in re.findall(r"([*/]?)([A-Za-z_][A-Za-z_0-9]*)", unit):
                factors[name] += -scale if op == "/" else scale
    numer = "*".join(sorted(factors.elements()))
    denom = sorted((-factors).elements())
    return "/".join([numer or "1", *denom]) if denom else numer or None


TEXT = object()  # A scalar string binding in this lexical scope.


class ContractGraph:
    """Reconstruct dependencies, array permissions and storage from lexical scopes."""

    def __init__(self, contract, contracts, reserved=()):
        self.name = contract["fn"]
        self.contracts = contracts
        self.reserved = set(contracts) | set(reserved) | {"result", self.name}
        self.executable, self.proofs = set(), set()
        self.cells = 0
        self.inputs = {}
        self.written = Counter()
        self.branched = False
        self.bits = width(contract)
        updates = update_parameters(contract)
        scope = {}
        self.text_nodes = set()
        self.check(len(contract["inputs"]) <= 8, "too many parameters")
        for param in contract["inputs"]:
            name, bounds = param[:2]
            size = view_extent(param)
            access = "write" if name in updates else "read"
            unit = bounds[2] if len(bounds) > 2 else None
            binding = View(size, int(bounds[0]), int(bounds[1]), access, view_units(param)) if size else unit
            self.declare(scope, name, TEXT if bounds == ["string"] else binding)
            self.inputs[name] = bounds
        self.check(sum(v.length for v in scope.values() if isinstance(v, View)) <= 1024, "input extent limit")
        clauses = update_clauses(contract)
        for name, index, value in clauses:
            if type(index) is int:
                self.check(0 <= index < scope[name].length, f"invalid update index for {name}")
            self.expr(index, scope, proof=True)
            self.expr(value, scope, proof=True)
        if contract.get("requires") is not None:
            self.expr(contract["requires"], scope, proof=True)
        result = TEXT if contract.get("output") == ["string"] else None
        for key in ("ensures", "allows"):
            if key in contract:
                self.expr(contract[key], {**scope, "result": result}, proof=True)
        self.check(not self.proofs, "call in contract")
        if "body" in contract:
            self.check(self.block(contract["body"], scope), "missing return")
            # Count possible direct and forwarded writes. A repeated site
            # covers at most the full 16-clause quota. The proof checks
            # exact indices, values and counts on each path.
            required = Counter(c[0] for c in clauses)
            self.check(not (required - self.written) and (self.branched or self.written == required),
                       "wrong number of writes to borrowed arrays")
        else:
            for i, node in enumerate(contract["nodes"]):
                self.check((node["id"] == "result") == (i + 1 == len(contract["nodes"])),
                           "result must be the final node")
                self.edges(node["depends"], self.expr(node["expr"], scope))
                unit = result
                if node["id"] != "result":
                    unit = node.get("unit") or self.node_unit(node["expr"], scope)
                    self.declare(scope, node["id"], None if unit == "$literal" else unit)
                if unit is TEXT:
                    self.text_nodes.add(node["id"])
        self.edges(contract["uses"], {contracts[g]["intent"] for g in self.executable | self.proofs})

    def check(self, ok, reason):
        if not ok:
            raise ValueError(f"{self.name}: {reason}")

    def edges(self, declared, actual):
        self.check(len(declared) == len(actual) and set(declared) == actual,
                   f"expected dependencies {actual}, got {declared}")

    def declare(self, scope, name, binding):
        self.check(identifier(name) and name not in scope and name not in self.reserved,
                   f"invalid or shadowed name {name}")
        scope[name] = binding

    def array(self, scope, name, write=False):
        self.check(identifier(name) and isinstance(scope.get(name), View), f"expected array {name}")
        view = scope[name]
        self.check(view.access != "released", f"released array {name}")
        if write:
            self.check(view.access == "write", f"forbidden write to {name}")
        return view

    def integer_unit(self, expr, scope):
        unit = self.node_unit(expr, scope)
        self.check(unit is not TEXT, "expected integer index")
        return unit

    def node_unit(self, expr, scope):
        """Infer string bindings and the units of earlier dataflow nodes."""
        if not isinstance(expr, list):
            return scope[expr] if identifier(expr) else "$literal"
        op, *args = expr
        if op in ("text", "span"):
            return TEXT
        if op == "#":
            return None
        if op == "call":
            out = self.contracts[args[0]]["output"]
            if out == ["string"]:
                return TEXT
            return out[2] if len(out) > 2 else None
        if op == "at":
            if scope.get(args[0]) is TEXT:
                return None
            return scope[args[0]].units[0]
        if op == "-" and len(args) == 1:
            return self.integer_unit(args[0], scope)
        self.check(op in ("+", "-", "*", "/", "%", "?:"), "expected integer index")
        a, b = (self.node_unit(x, scope) for x in args[-2:])
        if a is TEXT or b is TEXT:
            self.check(op in ("+", "?:") and a is b, "invalid dataflow string operands")
            return TEXT
        if op in ("*", "/"):
            return product_unit(a, b, op == "/")
        self.check(a == b or "$literal" in (a, b), "inconsistent index units")
        merged = b if a == "$literal" else a
        return None if merged == "$literal" and op != "?:" else merged

    def expr(self, expr, scope, proof=False, allow_update=False, loop=False):
        if not isinstance(expr, list):
            if not identifier(expr):
                number(expr, self.bits)
                return set()
            self.check(expr in scope and not isinstance(scope[expr], View), f"expected visible scalar {expr}")
            return {expr}
        op, args = operation(expr)
        if op == "text":
            return set()
        if op == "at":
            if scope.get(args[0]) is not TEXT:
                self.array(scope, args[0])
            return {args[0]} | self.expr(args[1], scope, proof)
        if op == "span":
            self.check(scope.get(args[0]) is TEXT, f"expected visible string {args[0]}")
        if op != "call":
            return set().union(*(self.expr(x, scope, proof) for x in args))
        name, *actuals = args
        self.check(name in self.contracts, f"unknown call {name}")
        callee = self.contracts[name]
        self.check(len(actuals) == len(callee["inputs"]), f"wrong arity for {name}")
        (self.proofs if proof else self.executable).add(name)
        updates = Counter(c[0] for c in update_clauses(callee))
        self.check(not updates or allow_update, f"hidden update in {name}")
        reads, views = {name}, {}
        for i, (arg, param) in enumerate(zip(actuals, callee["inputs"])):
            size = view_extent(param)
            if size is None:
                reads.update(self.expr(arg, scope, proof))
                continue
            writing = param[0] in updates
            arg, offset = array_argument(arg, size)
            view = self.array(scope, arg, writing)
            lo, hi = map(int, param[1][:2])
            if offset is None:
                self.check(view.length == size, f"wrong array length for {arg}")
            else:
                self.check(size <= view.length, f"short slice backing array {arg}")
                reads.update(self.expr(offset, scope, proof))
                unit = self.integer_unit(offset, scope)
                self.check(unit in ("$literal", view.units[1]), f"wrong offset unit for {arg}")
                if not isinstance(offset, list) and not identifier(offset):
                    self.check(0 <= int(offset) <= view.length - size, f"invalid slice offset for {arg}")
            self.check(view.units == view_units(param), f"incompatible array units for {arg}")
            self.check(lo <= view.lower <= view.upper <= hi, f"incompatible array range for {arg}")
            if writing:
                self.check((view.lower, view.upper) == (lo, hi), f"wrong write range for {arg}")
                if arg in self.inputs:
                    self.written[arg] += 16 if loop else updates[param[0]]
            views[i] = Borrow(arg, offset, size, view.length, writing)
            reads.add(arg)
        alias_pairs(views)
        return reads

    def block(self, statements, scope, cells=0, loop=False):
        for index, (edges, kind, *args) in enumerate(statements):
            if kind == "var":
                name, layout, init = args
                size = layout[0]
                units = (layout[3] if len(layout) > 3 else None, layout[4] if len(layout) > 4 else None)
                reads = self.expr(init, scope, allow_update=not size, loop=loop)
                if isinstance(size, str):
                    self.check(size in self.inputs and not isinstance(scope[size], View), f"invalid length {size}")
                    reads.add(size)
                    if len(self.inputs[size]) > 2:
                        self.check(self.inputs[size][2] == units[1], f"invalid length unit for {size}")
                    lower, size = self.inputs[size][:2]
                    self.check(type(lower) is int and 0 <= lower, "invalid array length")
                    self.check(type(size) is int and size > 0, "invalid array capacity")
                self.check(type(size) is int and size >= 0 and cells + size <= 1024, "invalid local extent")
                binding = View(size, int(layout[1]), int(layout[2]), "write", units) if size else units[0]
                self.declare(scope, name, TEXT if layout == [0, "string"] else binding)
                cells += size
                self.cells = max(self.cells, cells)
            elif kind == "set":
                dest, rhs = args
                reads = self.expr(rhs, scope, allow_update=isinstance(dest, str), loop=loop)
                if isinstance(dest, list):
                    self.check(dest[0] == "at", "expected indexed store")
                    self.array(scope, dest[1], True)
                    if dest[1] in self.inputs:
                        self.written[dest[1]] += 16 if loop else 1
                    reads.update(self.expr(dest, scope))
                else:
                    self.check(dest in scope and not isinstance(scope[dest], View) and dest not in self.inputs,
                               f"invalid assignment to {dest}")
            elif kind in ("seal", "release"):
                name = args[0]
                view = self.array(scope, name, kind == "seal")
                self.check(name not in self.inputs, f"invalid resource transition for {name}")
                scope[name] = view._replace(access="read" if kind == "seal" else "released")
                reads = {name}
            elif kind in ("if", "while"):
                self.branched = True
                reads = self.expr(args[0], scope)
                if kind == "while":
                    inv, invariant, rank, decreases = args[1]
                    self.edges(inv, self.expr(invariant, scope, proof=True))
                    self.edges(rank, self.expr(decreases, scope, proof=True))
                    branches = (args[2], [])
                else:
                    branches = args[1:]
                live = []
                for branch in branches:
                    child = scope.copy()
                    if not self.block(branch, child, cells, loop or kind == "while"):
                        live.append({k: child[k] for k in scope})
                self.edges(edges, reads)
                if not live:
                    self.check(index + 1 == len(statements), "unreachable statement")
                    return True
                self.check(live[0] == live[-1], "inconsistent array permissions across branches")
                scope.update(live[0])
                continue
            else:
                self.check(kind in ("assert", "return"), f"unexpected statement {kind}")
                reads = self.expr(args[0], scope, proof=kind == "assert", allow_update=kind == "return", loop=loop)
            self.edges(edges, reads)
            if kind == "return":
                self.check(index + 1 == len(statements), "unreachable statement")
                return True
        return False


def text_pointer(decl, *, initialized=False):
    declaration(decl, readonly=True, initialized=initialized)
    expect(isinstance(decl.type, c.PtrDecl) and not decl.type.quals, decl, "string pointer")
    integer_type(decl.type.type, "char", readonly=True)


def owned_buffer(ty):
    expect(isinstance(ty, c.TypeDecl) and not ty.quals and not ty.align
           and isinstance(ty.type, c.Struct) and ty.type.name == "cl_string" and ty.type.decls is None,
           ty, "expected an owned string buffer")


def signature(function, names, spelling, inputs=None, updates=(), *, owned=False):
    expect(len(names) <= 8, function, "too many parameters")
    if isinstance(function, c.FuncDef):
        expect(not function.param_decls, function, "unexpected parameter declarations")
        decl = function.decl
    else:
        decl = function
    declaration(decl, static=True)
    expect(isinstance(decl.type, c.FuncDecl) and decl.type.args is not None, decl, "function signature")
    if owned:
        owned_buffer(decl.type.type)
    else:
        integer_type(decl.type.type, spelling)
    params = decl.type.args.params
    if not names:
        expect(len(params) == 1 and isinstance(params[0], c.Typename), decl, "void signature")
        integer_type(params[0].type, "void")
    else:
        expect([p.name for p in params] == names, decl, "parameter order")
        for i, param in enumerate(params):
            extent = view_extent(inputs[i]) if inputs else None
            if spelling == "long long" and inputs and inputs[i][1] == ["string"]:
                expect(extent is None, param, "string array")
                text_pointer(param)
            elif extent is not None:
                readonly = inputs[i][0] not in updates
                declaration(param, readonly=readonly)
                expect(array_length(param.type, spelling, readonly=readonly) == extent,
                       param, "input extent")
            else:
                declaration(param)
                integer_type(param.type, spelling)


def array_guard(loop, extent):
    expect(isinstance(loop, c.For) and isinstance(loop.init, c.DeclList)
           and len(loop.init.decls) == 1 and loop.cond is not None and loop.next is not None,
           loop, "missing array range loop")
    index = loop.init.decls[0]
    declaration(index, initialized=True)
    integer_type(index.type, "int")
    expect(index.name == "j", index, "range loop index")
    match(index.init, ("number", "0"))
    match(loop.cond, ("<", "j", ("number", str(extent))))
    match(loop.next, ("++", "j"))
    return loop.stmt


def check_writer(node, contract):
    expect(contract and contract.get("unverified") is False and contract.get("ensures") is not None
           and contract.get("allows") is None and contract.get("output") == ["string"]
           and not contract.get("updates"), node, "expected a verified string producer without writes")


def boundary(function, contract, *, stream=False):
    bits = width(contract)
    slots = {v[0]: f"v{i}" for i, v in enumerate(contract["inputs"])}
    strings = {name for name, bounds, *_ in contract["inputs"] if bounds == ["string"]}
    names = [f"t{i}" if name in strings else slots[name] for i, name in enumerate(slots)]
    signature(function, names, "V", contract["inputs"], update_parameters(contract))
    checks = []
    for param in contract["inputs"]:
        name, bounds = param[:2]
        extent = view_extent(param)
        if name in strings:
            expect(extent is None, function, "string array")
            checks.append(((">", ("call", "strlen", slots[name]), ("number", "4096")), "string-length", None))
            continue
        # cl_runtime.h fixes V to exactly the signed i64 domain. The graph
        # encodes both endpoints as canonical, lossless decimal strings.
        if bits == 64 and bounds[:2] == [str(-I64_MAX - 1), str(I64_MAX)]:
            continue
        v = ("at", slots[name], "j") if extent is not None else slots[name]
        checks.append((("||", ("<", v, number(bounds[0], bits)), (">", v, number(bounds[1], bits))),
                       "argument-range", extent))
    if contract["requires"] is not None:
        checks.append((("!", pure(contract["requires"], slots, bits, strings)), "precondition", None))
    items = function.body.block_items or []
    tail = 2 if stream else 1
    expect(len(items) == len(checks) + len(strings) + tail, function, "missing boundary check")
    cursor = iter(items[:-tail])
    for guard, code, extent in checks:
        item = next(cursor)
        if code == "string-length":
            slot = guard[1][2]
            text_pointer(item, initialized=True)
            expect(item.name == slot, item, "wrong string slot")
            match(item.init, ("call", "cl_ptr", "t" + slot[1:]))
            item = next(cursor)
        if extent is not None:
            item = array_guard(item, extent)
        expect(isinstance(item, c.If) and item.iffalse is None, item, "invalid guard")
        match(item.cond, guard)
        match(item.iftrue, ("call", "cl_stop", ("bytes", code.encode())))
    expect(isinstance(items[-1], c.Return), items[-1], "boundary return")
    result = ("call", "f_" + contract["fn"], *slots.values())
    if stream:
        check_writer(function, contract)
        local = items[-2]
        declaration(local, initialized=True)
        expect(local.name == "out", local, "expected output slot")
        owned_buffer(local.type)
        match(local.init, result)
        data = ("data", "out")
        result = ("call", "cl_write", data, ("call", "strlen", data))
    elif contract.get("output") == ["string"]:
        result = ("call", "cl_s", ("data", result))
    match(items[-1].expr, result)


def block(body, statements, slots, limits, bits, updates, strings, owned, contracts):
    def expression(expr, *, result=False):
        return pure(expr, slots, bits, strings, owned=result, contracts=contracts)

    def branch(child, code):
        block(child, code, slots.copy(), limits, bits, updates, strings, owned, contracts)

    strings = set(strings)
    statements = [s for s in statements if s[1] not in ("seal", "release", "assert")]
    expect(body is None or isinstance(body, c.Compound), body, "expected block")
    items = (body.block_items or []) if body else []
    cursor = iter(items)
    for _, kind, *operands in statements:
        item = next(cursor, None)
        expect(item is not None, body, "missing statement")
        if kind == "var":
            name, layout, init = operands
            expect(name not in slots, item, "shadowed local")
            slot = f"v{len(slots)}"
            if layout == [0, "string"]:
                # The owned storage and the view must share the same slot.
                declaration(item, initialized=True)
                expect(item.name == f"s{len(slots)}", item, "string storage slot")
                owned_buffer(item.type)
                match(item.init, expression(init, result=True))
                view = next(cursor, None)
                text_pointer(view, initialized=True)
                expect(view.name == slot, view, "string view slot")
                match(view.init, ("data", item.name))
                slots[name] = slot
                strings.add(name)
                continue
            expect(isinstance(item, c.Decl) and item.name == slot, item, "local slot")
            declaration(item, initialized=True)
            if layout[0]:
                expect(array_length(item.type, "long long") == limits.get(layout[0], layout[0]),
                       item, "local array extent")
                expect(isinstance(item.init, c.InitList) and len(item.init.exprs) == 1
                       and init == 0, item, "array initialization")
                match(item.init.exprs[0], ("number", "0"))
            else:
                integer_type(item.type, "long long")
                match(item.init, expression(init))
            slots[name] = item.name
        elif kind == "set":
            dest, value = operands
            name = dest[1] if isinstance(dest, list) else dest
            if name in limits:
                expect(name in updates and isinstance(dest, list) and dest[0] == "at",
                       item, "write to read-only input")
            if name in strings:
                expect(dest == name, item, "indexed string assignment")
                match(item, ("=", "s" + slots[name][1:], expression(value, result=True)))
            else:
                match(item, ("=", expression(dest), expression(value)))
        elif kind == "return":
            expect(isinstance(item, c.Return), item, "return")
            match(item.expr, expression(operands[0], result=owned))
        elif kind == "if":
            expect(isinstance(item, c.If), item, "branch")
            match(item.cond, expression(operands[0]))
            branch(item.iftrue, operands[1])
            branch(item.iffalse, operands[2])
        elif kind == "while":
            expect(isinstance(item, c.While), item, "loop")
            match(item.cond, expression(operands[0]))
            branch(item.stmt, operands[2])
        else:
            raise ValueError(f"invalid checked statement {kind}")
    expect(next(cursor, None) is None, body, "extra statement")


def contracted(function, contract, contracts=None, reserved=()):
    audit = ContractGraph(contract, contracts or {}, reserved)
    bits = width(contract)
    updates = update_parameters(contract)
    slots = {v[0]: f"v{i}" for i, v in enumerate(contract["inputs"])}
    expect(len(slots) == len(contract["inputs"]), function, "duplicate input")
    owned = contract.get("output") == ["string"]
    signature(function, list(slots.values()), "long long", contract["inputs"], updates, owned=owned)
    strings = {v[0] for v in contract["inputs"] if v[1] == ["string"]}
    if "body" in contract:
        limits = {v[0]: v[1][1] for v in contract["inputs"] if v[1] != ["string"]}
        block(function.body, contract["body"], slots, limits, bits, updates, strings, owned, contracts)
        return audit
    # A string node owns storage sN. Only intermediate nodes expose a
    # borrowed vN view. A string result must return the structure itself.
    items = function.body.block_items
    views = audit.text_nodes - {"result"}
    expect(len(items) == len(contract["nodes"]) + len(views) + 1, function, "node count")
    available = {str(i) for i in range(len(slots), len(slots) + len(contract["nodes"]))}
    cursor = iter(items)
    for node in contract["nodes"]:
        item = next(cursor)
        name = node["id"]
        text = name in audit.text_nodes
        expect(name not in slots, item, "shadowed dataflow name")
        declaration(item, initialized=True)
        prefix = "s" if text else "v"
        expect(isinstance(item.name, str) and item.name.startswith(prefix) and item.name[1:] in available,
               item, "dataflow slot")
        index = item.name[1:]
        available.remove(index)
        if text:
            owned_buffer(item.type)
        else:
            integer_type(item.type, "long long")
        match(item.init, pure(node["expr"], slots, bits, strings, owned=text, contracts=contracts))
        if name in views:
            view = next(cursor)
            text_pointer(view, initialized=True)
            expect(view.name == "v" + index, view, "dataflow string view")
            match(view.init, ("data", item.name))
            strings.add(name)
            slots[name] = view.name
        else:
            slots[name] = item.name
    expect(isinstance(items[-1], c.Return), items[-1], "dataflow return")
    match(items[-1].expr, slots["result"])
    return audit
