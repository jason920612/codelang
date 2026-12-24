"""Small proof checker for the actual C guard ASTs in cl_runtime.h.

Partition the signed input domain at sign changes and exceptional divisors.
On each rectangle rewrite C threshold comparisons into predicates on the
mathematical result. For text reads, discharge each executed path using
linear inequalities. Refuse unrecognized ASTs, including new side effects.
No random inputs, machine arithmetic or external proof search.

The reader lemmas use a table invariant established at initialization
and preserved by the writer in prove_intern. Calls are sequential, input
spans are readable and no outside code modifies the private table.
As in the C header, V is signed 64-bit and bytes have 8 bits. Plain char
is unsigned or two's complement, so unsigned char recovers the raw byte.
"""
from itertools import product
from functools import lru_cache
from operator import add, sub, mul
import re
from prove_capture import CAPTURE_ASSUMPTIONS
from prove_stream import STREAM_ASSUMPTIONS
from prove_strings import STRING_ASSUMPTIONS

MIN, MAX = -(1 << 63), (1 << 63) - 1
SIGNS = [(MIN, -1), (0, 0), (1, MAX)]
ARITH = {"cl_add": "+", "cl_sub": "-", "cl_mul": "*", "cl_div": "/", "cl_mod": "%"}
TABLE = "0 <= cl_last < STR_COUNT, immutable entries with O,L >= 0 and NUL at O+L < STR_BYTES"
TEXT_ASSUMPTIONS = {
    "cl_ptr": [TABLE],
    "z_nargs": ["hosted main argc and argv unchanged"],
    "z_arg": ["hosted main argc and argv unchanged", "cl_s preconditions"],
    "z_len": [TABLE],
    "z_byte": [TABLE, "8-bit unsigned or two's-complement char"],
    "z_part": [TABLE],
    "cl_intern": ["sequential private table", "s readable for n bytes when n > 0",
                  "standard memcmp and memmove", "8-bit unsigned or two's-complement char"],
    "cl_s": ["valid NUL-terminated C string", "standard strlen", "cl_intern preconditions"],
    "cl_literal": ["private zero-initialized V cell per nonempty literal",
                   "sequential calls with the same immutable string and table", "cl_s preconditions"],
}
ASSUMPTIONS = {**TEXT_ASSUMPTIONS, **CAPTURE_ASSUMPTIONS, **STREAM_ASSUMPTIONS, **STRING_ASSUMPTIONS}
PROVEN = {*ARITH, "cl_index", *ASSUMPTIONS}


def require(condition, message):
    if not condition:
        raise ValueError("C proof failed: " + message)


def check_macros(header):
    # Bind the array-bound lemma to the two actual access macros. Generated
    # code passes fixed arrays here, never pointers or expressions with effects.
    expected = {
        "CL_INDEX": "(a,k)cl_index((k),sizeof(a)/sizeof((a)[0]))",
        "AT": "(a,k)((a)[CL_INDEX(a,k)])",
    }
    for name, body in expected.items():
        matches = re.findall(r"(?m)^#define\s+" + name + r"\b(.*)$", header)
        require(len(matches) == 1 and "".join(matches[0].split()) == body,
                name + " must use the checked array length")


def expr(n):
    from pycparser import c_ast as c, c_generator
    if isinstance(n, c.ID):
        return {"LLONG_MAX": MAX, "LLONG_MIN": MIN}.get(n.name, n.name)
    if isinstance(n, c.Constant) and n.type == "int":
        return int(n.value)
    if isinstance(n, c.BinaryOp):
        return (n.op, expr(n.left), expr(n.right))
    if isinstance(n, c.TernaryOp):
        return ("?:", expr(n.cond), expr(n.iftrue), expr(n.iffalse))
    if isinstance(n, c.UnaryOp):
        if n.op == "-" and expr(n.expr) == 1:
            return -1
        if n.op == "!":
            return ("!", expr(n.expr))
    if isinstance(n, c.Cast):
        return ("cast", c_generator.CGenerator().visit(n.to_type), expr(n.expr))
    raise ValueError(f"C proof failed: unsupported guard at {n.coord}")


def decide(condition, box, op, region):
    """Decide guard truth over a whole box, optionally restricted by result sign of overflow."""
    if isinstance(condition, str):
        lo, hi = box[condition]
        require(lo > 0 or hi < 0 or lo == hi == 0, "undecided truth value")
        return lo != 0
    tag, *parts = condition
    test = lambda part: decide(part, box, op, region)
    if tag == "!":
        return not test(parts[0])
    if tag == "&&":
        return test(parts[0]) and test(parts[1])
    if tag == "||":
        return test(parts[0]) or test(parts[1])
    if tag == "?:":
        return test(parts[1] if test(parts[0]) else parts[2])

    x, rhs = parts
    require(x in box, "unknown comparison operand")
    lo, hi = box[x]
    if isinstance(rhs, int):
        if tag == "==":
            require(hi < rhs or lo > rhs or lo == hi == rhs, "undecided equality")
            return lo == hi == rhs
        if tag == "<":
            require(hi < rhs or lo >= rhs, "undecided <")
            return hi < rhs
        if tag == ">":
            require(lo > rhs or hi <= rhs, "undecided >")
            return lo > rhs
        raise ValueError("C proof failed: unsupported predicate")

    # x CMP (limit +/- y) iff (x -/+ y) CMP limit, provided the
    # threshold itself is representable. Both endpoints are exact.
    transform, bound, y = rhs
    require(bound in (MIN, MAX) and y in box and y != x, "unexpected threshold")
    yl, yh = box[y]
    if transform in ("+", "-"):
        require((transform, op) in (("+", "-"), ("-", "+")), "wrong inverse operation")
        require(op != "-" or x == "a", "reversed subtraction")
        offset = add if transform == "+" else sub
        require(all(MIN <= offset(bound, k) <= MAX for k in (yl, yh)), "overflow in guard")
    else:
        # C division rounds toward zero. For positive divisors use floor
        # at MAX and ceil at MIN. MAX / negative rounds up, reversing <.
        require(op == "*" and transform == "/", "wrong multiplicative guard")
        if yl > 0:
            require((bound, tag) in ((MIN, "<"), (MAX, ">")), "wrong rounding direction")
        else:
            require(yh < 0 and bound == MAX and tag == "<", "unsafe or inexact quotient")
            tag = ">"
    require((tag, bound) in (("<", MIN), (">", MAX)), "non-boundary comparison")
    return region == ("low" if tag == "<" else "high")


def prove_op(name, guard, result):
    op = ARITH[name]
    require(result == (op, "a", "b"), name + " result")
    if op in ("/", "%"):
        # Every integer quotient except MIN/-1 fits. The same two
        # exceptional cases (zero divisor and MIN/-1) govern C remainder.
        xs = [(MIN, MIN), (MIN+1, -1), (0, 0), (1, MAX)]
        ys = [(MIN, -2), (-1, -1), (0, 0), (1, MAX)]
        for a, b in product(xs, ys):
            invalid = b == (0, 0) or (a == (MIN, MIN) and b == (-1, -1))
            require(decide(guard, dict(a=a, b=b), op, None) == invalid, name + " domain")
        return
    for a, b in product(SIGNS, repeat=2):
        # These operations are affine in each operand separately, so
        # extrema over a rectangle occur at its four corners.
        fn = {"+": add, "-": sub, "*": mul}[op]
        corners = [fn(x, y) for x, y in product(a, b)]
        regions = ["fits"]
        if min(corners) < MIN:
            regions.append("low")
        if max(corners) > MAX:
            regions.append("high")
        for region in regions:
            require(decide(guard, dict(a=a, b=b), op, region) == (region != "fits"),
                    f"{name} guard on {a} x {b} / {region}")


def prove_index(guard, result):
    # k<0 is evaluated before either cast. On k>=0 the unsigned long long
    # cast is exact. k<n then implies k fits size_t, since n is size_t.
    require(guard == ("||", ("<", "k", 0), (">=", ("cast", "unsigned long long", "k"), "n")),
            "cl_index must reject exactly the complement of [0,n)")
    require(result == ("cast", "size_t", "k"), "cl_index changed the index")


class Linear(tuple):
    """An affine form over integers. As a constraint it means form <= 0."""
    def __add__(self, other):
        return Linear(map(add, self, other))

    def __sub__(self, other):
        return Linear(map(sub, self, other))

    def times(self, k):
        return Linear(k * x for x in self)


ONE, ID, LAST, OFF, LEN, POS, START, N = (
    Linear(int(j == k) for j in range(8)) for k in range(8))
VALID_ID = (ONE.times(0) - ID, ID - LAST)


def impossible(rows):
    # Fourier-Motzkin elimination. Every combined inequality is a positive
    # linear combination of premises. Only a positive constant <= 0 proves
    # contradiction. A feasible real relaxation never proves an integer claim.
    rows = set(rows)
    for j in range(1, len(ONE)):
        pos = [r for r in rows if r[j] > 0]
        neg = [r for r in rows if r[j] < 0]
        rows = {r for r in rows if not r[j]}
        rows.update(a.times(-b[j]) + b.times(a[j]) for a in pos for b in neg)
    return any(r[0] > 0 for r in rows)


def entails(path, claims, message):
    # For integral forms the exact complement of r <= 0 is 1-r <= 0.
    for r in claims:
        require(impossible((*path, ONE - r)), message)


def text_type(node):
    from pycparser import c_ast as c
    pointer = isinstance(node, c.PtrDecl)
    if pointer:
        require(not node.quals, "qualified text pointer")
        node = node.type
    require(isinstance(node, c.TypeDecl) and isinstance(node.type, c.IdentifierType), "unexpected text type")
    name = " ".join(node.type.names)
    if pointer and name == "V" and not node.quals:
        return "V *"
    require(node.quals == (["const"] if pointer else []), "unexpected text qualifiers")
    return "const " + name + " *" if pointer else name


def decimal(node):
    from pycparser import c_ast as c
    require(isinstance(node, c.Constant) and node.type == "int"
            and re.fullmatch(r"0|[1-9][0-9]*", node.value), "expected decimal int")
    n = int(node.value)
    require(n < 1 << 31, "text constant outside int")
    return n


def identifier(node, name):
    from pycparser import c_ast as c
    return isinstance(node, c.ID) and node.name == name


TEXT_ARRAYS = {"cl_pool": ("char", "STR_BYTES"), "cl_off": ("int", "STR_COUNT"),
               "cl_len": ("int", "STR_COUNT"), "cl_map": ("int", "STR_BUCKETS")}
TEXT_COUNTERS = {"cl_used": 1, "cl_last": 0}
TEXT_STORAGE = TEXT_ARRAYS.keys() | TEXT_COUNTERS.keys()
ARG_STORAGE = {"cl_ac", "cl_av"}
CAPTURE_STORAGE = {"cl_capture", "cl_written", "cl_capacity", "cl_body_limit"}
RUNTIME_STORAGE = TEXT_STORAGE | ARG_STORAGE | CAPTURE_STORAGE | {"cl_depth"}


def runtime_layout(ast, mode=None):
    """Establish initial state, array extents and linkage for one C unit."""
    from pycparser import c_ast as c
    storage = {None: ["static"], "CL_PART": ["extern"], "CL_OWNER": []}[mode]
    tables, limits = set(), {}
    for d in ast.ext:
        if not isinstance(d, c.Decl):
            continue
        if isinstance(d.type, c.Enum) and d.type.values:
            for v in d.type.values.enumerators:
                if v.name in ("STR_COUNT", "STR_BYTES", "STR_BUCKETS"):
                    require(v.name not in limits, "duplicate text capacity")
                    limits[v.name] = decimal(v.value)
        name = d.name
        if name not in RUNTIME_STORAGE:
            continue
        require(name not in tables and d.storage == storage, name + " ownership")
        tables.add(name)
        if name in TEXT_ARRAYS:
            element, bound = TEXT_ARRAYS[name]
            require(isinstance(d.type, c.ArrayDecl) and text_type(d.type.type) == element
                    and identifier(d.type.dim, bound) and d.init is None, name + " layout")
        elif name in TEXT_COUNTERS:
            require(text_type(d.type) == "int" and
                    (d.init is None if mode == "CL_PART" else decimal(d.init) == TEXT_COUNTERS[name]),
                    name + " initial state")
        elif name == "cl_capture":
            require(isinstance(d.type, c.PtrDecl) and not d.type.quals
                    and text_type(d.type.type) == "char" and d.init is None, "capture pointer layout")
        elif name != "cl_av":
            kind = {"cl_body_limit": "V", "cl_capacity": "size_t", "cl_written": "size_t"}.get(name, "int")
            require(text_type(d.type) == kind and d.init is None, name + " layout")
        else:
            require(isinstance(d.type, c.PtrDecl) and not d.type.quals
                    and isinstance(d.type.type, c.PtrDecl) and not d.type.type.quals
                    and text_type(d.type.type.type) == "char" and not d.init, "argument vector layout")
    require(tables == RUNTIME_STORAGE, "incomplete runtime storage")
    # Compiler name indexes are keyed directly by handles 0 through 65535.
    require(limits.get("STR_COUNT") == 65536, "STR_COUNT must match compiler name indexes")
    require(limits.get("STR_BYTES", 0) >= 2 and limits.get("STR_BUCKETS", 0) >= limits["STR_COUNT"],
            "invalid byte or bucket capacity")
    return tuple(ONE.times(limits[k]) for k in ("STR_COUNT", "STR_BYTES", "STR_BUCKETS"))


def prove_arguments(functions):
    from pycparser import c_ast as c
    count, arg = functions["z_nargs"], functions["z_arg"]
    # In hosted main argc is nonnegative. It fits V by C integer rank,
    # and fits size_t because argv actually contains argc+1 pointers.
    sig = count.decl.type
    require(count.decl.storage == ["static"] and isinstance(sig, c.FuncDecl)
            and text_type(sig.type) == "V" and sig.args and len(sig.args.params) == 1
            and isinstance(sig.args.params[0], c.Typename)
            and text_type(sig.args.params[0].type) == "void", "argument count signature")
    text_signature(arg, "V", [("k", "V")])
    for f in (count, arg):
        body = f.body.block_items
        require(body and len(body) == 1 and isinstance(body[0], c.Return), f.decl.name + " body")
    require(identifier(count.body.block_items[0].expr, "cl_ac"), "incorrect argument count")
    # cl_index must finish before the subscript can be read. Its success
    # proves 0 <= k < argc, so cl_s receives a terminated string.
    value, = call_args(arg.body.block_items[0].expr, "cl_s", 1)
    require(isinstance(value, c.ArrayRef) and identifier(value.name, "cl_av"), "argument vector")
    index, limit = call_args(value.subscript, "cl_index", 2)
    require(identifier(index, "k") and identifier(limit, "cl_ac"), "argument index or extent")


def integer(node, path, names):
    """Evaluate only the signed C subset used by the text predicates."""
    from pycparser import c_ast as c
    if isinstance(node, c.Constant):
        return ONE.times(decimal(node)), "int"
    if isinstance(node, c.ID):
        if node.name == "cl_last":
            return LAST, "int"
        require(node.name in names, "unknown text operand")
        return names[node.name], "V"
    if isinstance(node, c.ArrayRef):
        require(identifier(node.subscript, "id") and isinstance(node.name, c.ID)
                and node.name.name in ("cl_off", "cl_len"), "wrong table index")
        entails(path, VALID_ID, "table accessed before handle validation")
        return (OFF if node.name.name == "cl_off" else LEN), "int"
    require(isinstance(node, c.BinaryOp) and node.op in ("+", "-"), "unsupported text arithmetic")
    a, ta = integer(node.left, path, names)
    b, tb = integer(node.right, path, names)
    # Usual arithmetic conversions promote a signed int to signed V here.
    require("V" in (ta, tb), "unproved int arithmetic")
    result = a + b if node.op == "+" else a - b
    entails(path, (ONE.times(MIN) - result, result - ONE.times(MAX)), "signed overflow in text guard")
    return result, "V"


def split(node, path, names):
    """Propagate the left operand's facts only where C evaluates the right."""
    from pycparser import c_ast as c
    if isinstance(node, c.UnaryOp) and node.op == "!":
        for truth, facts in split(node.expr, path, names):
            yield not truth, facts
        return
    require(isinstance(node, c.BinaryOp), "unsupported text condition")
    if node.op in ("&&", "||"):
        for truth, facts in split(node.left, path, names):
            if truth == (node.op == "||"):
                yield truth, facts
            else:
                yield from split(node.right, facts, names)
        return
    require(node.op in ("<", "<=", ">", ">="), "unexpected text comparison")
    a, _ = integer(node.left, path, names)
    b, _ = integer(node.right, path, names)
    row = a - b if node.op in ("<", "<=") else b - a
    if node.op in ("<", ">"):
        row = row + ONE
    yield True, path + (row,)
    yield False, path + (ONE - row,)


def call_args(node, name, count):
    from pycparser import c_ast as c
    require(isinstance(node, c.FuncCall) and identifier(node.name, name)
            and isinstance(node.args, c.ExprList) and len(node.args.exprs) == count,
            name + " call")
    return node.args.exprs


def check_message(message):
    from pycparser import c_ast as c
    require(isinstance(message, c.Constant) and message.type == "string"
            and message.value.startswith('"'), "expected narrow trap message")


def trap_guard(node, returning):
    from pycparser import c_ast as c
    require(isinstance(node, c.If) and node.iffalse is None, "text guard control flow")
    trap = node.iftrue
    require(isinstance(trap, c.Return) == returning, "unexpected text failure path")
    message, = call_args(trap.expr if returning else trap, "cl_stop", 1)
    check_message(message)
    return node.cond


def address(node, base, expected, path, names):
    from pycparser import c_ast as c
    require(isinstance(node, c.BinaryOp) and node.op == "+" and identifier(node.left, base),
            "wrong text pointer base or operator")
    index, _ = integer(node.right, path, names)
    entails(path, (index - expected, expected - index), "wrong text pointer offset")


def text_signature(f, result, parameters):
    from pycparser import c_ast as c
    decl = f.decl.type
    require(f.decl.storage == ["static"] and not f.decl.funcspec and isinstance(decl, c.FuncDecl)
            and text_type(decl.type) == result and decl.args
            and all(isinstance(p, c.Decl) for p in decl.args.params)
            and [(p.name, text_type(p.type)) for p in decl.args.params] == parameters,
            f.decl.name + " signature")


def prove_text(functions, count, capacity):
    from pycparser import c_ast as c
    zero = ONE.times(0)
    # The valid entry's half-open payload is followed by an in-pool NUL.
    table = (zero - LAST, LAST + ONE - count, zero - OFF, zero - LEN, OFF + LEN + ONE - capacity)
    specs = {"cl_ptr": ("const char *", {"id": ID}, 2), "z_len": ("V", {"id": ID}, 2),
             "z_byte": ("V", {"id": ID, "i": POS}, 2),
             "z_part": ("V", {"id": ID, "start": START, "n": N}, 3)}
    for name, (result_type, names, size) in specs.items():
        f = functions[name]
        text_signature(f, result_type, [(k, "V") for k in names])
        body = f.body.block_items
        require(body and len(body) == size and isinstance(body[-1], c.Return), name + " control flow")
        result = body[-1].expr
        path = table + tuple(bound for x in names.values()
                             for bound in (ONE.times(MIN) - x, x - ONE.times(MAX)))
        if name == "cl_ptr":
            for failed, facts in split(trap_guard(body[0], False), path, names):
                if failed:
                    require(impossible(facts + VALID_ID), "valid handle rejected")
                else:
                    entails(facts, (*VALID_ID, ID + ONE - count, zero - OFF, OFF + ONE - capacity),
                            "invalid handle or pointer accepted")
                    address(result, "cl_pool", OFF, facts, names)
            continue

        # cl_ptr was proved above. Returning from it establishes VALID_ID
        # and gives exactly the base address for this handle.
        first = body[0]
        if name != "z_len":
            require(isinstance(first, c.Decl) and first.name == "s" and not first.storage
                    and text_type(first.type) == "const char *", name + " pointer type")
            first = first.init
        handle, = call_args(first, "cl_ptr", 1)
        require(identifier(handle, "id"), name + " must validate its own handle")
        path += VALID_ID
        if name == "z_len":
            length, _ = integer(result, path, names)
            entails(path, (length - LEN, LEN - length, length - ONE.times(MAX)), "incorrect length")
        elif name == "z_byte":
            require(isinstance(result, c.TernaryOp), "byte read must be conditional")
            inside = (zero - POS, POS + ONE - LEN)
            for yes, facts in split(result.cond, path, names):
                arm = result.iftrue if yes else result.iffalse
                if isinstance(arm, c.Constant):
                    require(decimal(arm) == 0 and impossible(facts + inside), "wrong byte fallback")
                    continue
                require(isinstance(arm, c.Cast) and text_type(arm.to_type.type) == "unsigned char"
                        and isinstance(arm.expr, c.ArrayRef) and identifier(arm.expr.name, "s"),
                        "expected unsigned byte from validated text")
                index, _ = integer(arm.expr.subscript, facts, names)
                entails(facts, (*inside, POS - index, index - POS, OFF + index + ONE - capacity),
                        "wrong byte index or read outside payload")
        else:
            span = (zero - START, zero - N, START + N - LEN)
            for failed, facts in split(trap_guard(body[1], True), path, names):
                if failed:
                    require(impossible(facts + span), "valid substring rejected")
                    continue
                ptr, cast = call_args(result, "cl_intern", 2)
                address(ptr, "s", START, facts, names)
                require(isinstance(cast, c.Cast) and text_type(cast.to_type.type) == "size_t",
                        "substring length type")
                length, _ = integer(cast.expr, facts, names)
                # sizeof(cl_pool) is representable in size_t, including on
                # 32-bit targets. A zero-length suffix can point at the NUL.
                entails(facts, (*span, length - N, N - length, length + ONE - capacity,
                                OFF + START + length + ONE - capacity), "invalid substring span")


@lru_cache(maxsize=1)
def target_assertions():
    # Parse with the same generator so parentheses inserted by different
    # versions of pycparser do not affect the comparison.
    from pycparser import c_parser, c_ast as c, c_generator
    expected = c_parser.CParser().parse("""
        typedef long long V;
        typedef unsigned long long size_t;
        _Static_assert(CHAR_BIT==8 && sizeof(V)==8 && LLONG_MAX==9223372036854775807LL
                       && LLONG_MIN==(-9223372036854775807LL-1), "");
        _Static_assert(sizeof(size_t)<=sizeof(unsigned long long), "");
        _Static_assert(SIZE_MAX>=4294967295ULL, "");
        _Static_assert(CHAR_MIN==0 || CHAR_MIN==-128, "");
        _Static_assert(INT_MAX>=2147483647 && INT_MAX>=STR_BYTES && STR_COUNT<=STR_BUCKETS
                       && STR_BUCKETS<UINT_MAX, "");
    """)
    gen = c_generator.CGenerator()
    return frozenset(gen.visit(n.cond) for n in expected.ext if isinstance(n, c.StaticAssert))


def prove(ast):
    from pycparser import c_ast as c, c_generator
    from prove_capture import prove_capture
    from prove_intern import prove_intern
    from prove_stream import prove_stream
    from prove_strings import prove_strings
    gen = c_generator.CGenerator()
    functions = {}
    protected = PROVEN
    for n in ast.ext:
        if isinstance(n, c.FuncDef) and n.decl.name in protected:
            require(n.decl.name not in functions and not n.decl.funcspec,
                    "duplicate or qualified verified definition")
            functions[n.decl.name] = n
        elif isinstance(n, c.Decl):
            require(n.name not in protected, "unexpected native redeclaration")
    require(protected == functions.keys(), "missing native guard")
    require(any(isinstance(n, c.Typedef) and gen.visit(n) == "typedef long long V" for n in ast.ext),
            "unexpected V type")
    require(target_assertions() <= {gen.visit(n.cond) for n in ast.ext if isinstance(n, c.StaticAssert)},
            "missing C target assumptions")
    count, capacity, buckets = runtime_layout(ast)
    prove_arguments(functions)
    prove_intern(functions, count, capacity, buckets)
    prove_text(functions, count, capacity)
    prove_capture(functions, capacity[0])
    prove_stream(functions, capacity[0])
    prove_strings(functions, capacity[0])
    for name in sorted({*ARITH, "cl_index"}):
        f = functions[name]
        signature = "size_t cl_index(V k, size_t n)" if name == "cl_index" else f"V {name}(V a, V b)"
        require(gen.visit(f.decl) == "static " + signature, name + " signature")
        block = f.body.block_items
        require(len(block) == 2 and isinstance(block[0], c.If) and block[0].iffalse is None
                and isinstance(block[1], c.Return), name + " unexpected control flow")
        branch = block[0].iftrue
        call = branch.expr if isinstance(branch, c.Return) else branch
        message, = call_args(call, "cl_stop", 1)
        check_message(message)
        guard, result = expr(block[0].cond), expr(block[1].expr)
        if name == "cl_index":
            prove_index(guard, result)
        else:
            prove_op(name, guard, result)

