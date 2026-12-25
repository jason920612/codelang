"""Local arithmetic and structural proofs for the independent C reference verifier.

Use the actual typed AST, with C11 semantics for int64_t, INT64_C, bool,
llabs, designated initializers and signed division. Reject unknown statements.
The caller supplies valid storage and affine premises where recorded. No
assumption that an interval is nonempty is needed to intersect two bounds.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, product
from operator import eq, ge, gt, le, lt, ne

from pycparser import c_ast as c
from prove_capture_cache import rules, shape
from prove_runtime import ID as X, LEN as Y, MIN, MAX, N, ONE, call_args, entails, require, split, decimal

ARGS, FACTS, LIMIT = 8, 32, 1 << 54
HEIGHT, POOL = 64, 8192
ZERO = ONE.times(0)
FAIL = "fail terminates with the requested diagnostic"
ROOT_NAME = "root points to a valid Fn with a readable NUL-terminated id.name"
PREMISES = [
    "0 <= depth <= 32, immutable active affine facts with abs(base) and abs(delta[i]) <= 2^54",
    "at common coordinates in [0,1], fact values are integral with recorded signs in {-1,0,1}",
    "preservation applies to integral values in the input interval at those coordinates", FAIL,
]
OPERANDS = [
    "both inputs are initialized, with i32 endpoints enclosing their integral values",
    "nonopaque inputs are exact affine forms at the same coordinates",
    *PREMISES,
]
TREES = [
    "readable initialized expression trees of height <= 64, 0..8 children, NUM and VAR leaves, EQ binary",
    "resolved variable slots in one scope and stack space for the bounded descent",
]
TOKEN = ["initialized line and NUL-terminated token, next returns one token or empty EOF, or terminates", FAIL]
DECIMAL = [*TOKEN, "tokens beginning with a digit are decimal magnitudes, C locale isdigit and strtoll"]
NEXT = [
    "first parse only, valid input stream or readable disjoint parse_text data (or source itself)",
    "between calls source unchanged, p and line preserved, no writes through aliases",
    "8-bit ASCII-compatible C locale, standard ctype, string and file operations",
    "int, size_t and ptrdiff_t represent 0..262145", FAIL,
]
NAME_INPUT = [
    *TOKEN, "tokens from next in the current mode, C locale ctype on unsigned bytes",
    "int and size_t at least 32 bits, standard strlen, memmove and memcpy",
    "sequential calls, no alias writes into the name pool or its saved strings",
]
READ_ENV = [
    "first parse, static storage initialized by C, no outside mutation of parser state",
    "8-bit ASCII-compatible C locale, standard ctype, string, strtoll and snprintf operations",
    "int, size_t and ptrdiff_t at least 32 bits, stack for the bounded recursive descent", FAIL,
]
READ_STATE = [
    *READ_ENV, "current token and cursor from next, fresh suffixes after initialized table prefixes",
]
PARSER = {
    "parse": [*READ_ENV, "valid input stream, standard fread, ferror and memchr"],
    "parse_text": [*READ_ENV, "for n <= 262144 readable n bytes disjoint from source or source itself"],
    "spec": [*READ_STATE, "source mode just after the intent keyword, 0 <= nintent <= 64"],
    "function": [*READ_STATE, "source mode, 0 <= nfunc <= 64"],
    "graph_function": [*READ_STATE, "graph mode, 0 <= nfunc == nintent <= 64"],
    "expression": [*READ_STATE, "source mode, minimum precedence 1..8, depth 0..129"],
    "graph_expr": [*READ_STATE, "graph mode, depth 1..65"],
    "next": NEXT,
    "ident": NAME_INPUT,
    "list": [*NAME_INPUT, "standard strcmp, no alias writes into Ref storage during parsing"],
    "operator_name": ["8-bit bytes, NULL is the standard null pointer constant"],
    "take": [*TOKEN, "readable NUL-terminated s, standard strcmp"],
    "need": [*TOKEN, "readable NUL-terminated s, standard strcmp"],
    "field": [*TOKEN, "readable NUL-terminated key, standard strcmp"],
    "number": DECIMAL,
    "bounds": [*DECIMAL, "standard strcmp"],
    "graph_range": [*DECIMAL, "standard strcmp"],
    "make": ["sequential allocations, no writes through aliases into unallocated pool slots", FAIL],
    "append": ["distinct initialized nodes, writable parent with 0..8 children, both depths in 1..64", FAIL],
}
ASSUMPTIONS = {
    "min64": [], "max64": [], "sign64": [], "constant": [], "interval": [],
    "narrow": ["a points to one writable initialized Value"],
    "bound": [FAIL],
    "scale": ["b is an i32", FAIL],
    "parallel": ["a and b point to readable Values, abs(b.delta[i]) <= 2^54, k in {-1,1}"],
    "refine": PREMISES,
    "add": ["k in {-1,1}, both bases and all nonopaque coefficients have magnitude <= 2^54", *OPERANDS],
    "multiply": OPERANDS,
    "checked": [ROOT_NAME, FAIL],
    "compare": ["op is one of the six distinct comparison codes, d is an initialized integer difference",
                "0 <= depth,replay <= 32, replay slots are initialized, origin is a boolean", ROOT_NAME, FAIL],
    "advance": ["0 <= depth <= 32, active facts have -1 <= sign <= last <= 1"],
    "mentions": TREES,
    "identical": TREES,
    "definition": ["valid Fn and contract, 0..8 parameters and 1..32 nodes, result in final slot", *TREES],
}


@lru_cache(maxsize=None)
def pattern(code):
    # Typedefs only guide the parser. Check the concrete layouts below.
    return rules("typedef long long int64_t; typedef int bool; typedef int Value; typedef int Fact;"
                 "typedef int Expr; typedef int Fn; typedef int Id; typedef int Ref;"
                 "typedef int int32_t; typedef int Range; typedef int FILE;"
                 "typedef int Intent; typedef int Node; typedef int Param; typedef int Operator;" + code)[15:]


def block(items, code, label):
    wanted = pattern("void rule(void) {" + code + "}")[0].body.block_items
    require(list(map(shape, items)) == list(map(shape, wanted)), "reference " + label)


def declarations(ast, expected):
    # File-scope tables can have both an extern declaration and a
    # definition. Check each exactly once, preserving their order.
    groups = {}
    for decl in expected:
        groups.setdefault(decl.name, []).append(shape(decl))
    for name, wanted in groups.items():
        found = [shape(item) for item in ast.ext if getattr(item, "name", None) == name]
        require(found == wanted, "reference declaration " + name)


def check_owners(ast, owners):
    """Allow each cursor or table only in the functions checking its protocol."""
    class Owners(c.NodeVisitor):
        def visit_ID(self, node):
            if node.name in owners:
                require(self.owner in owners[node.name], "reference private " + node.name)

    private = Owners()
    for node in ast.ext:
        private.owner = node.decl.name if isinstance(node, c.FuncDef) else None
        private.visit(node)


def check_limits(ast, limits):
    values = {}
    for n in ast.ext:
        if isinstance(n, c.Decl) and isinstance(n.type, c.Enum) and n.type.values:
            for v in n.type.values.enumerators:
                if v.name in limits:
                    require(v.name not in values, "duplicate reference limit")
                    values[v.name] = decimal(v.value)
    require(values == limits, "reference table sizes")


def check_fields(ast, fields, anonymous):
    for record in fields:
        name = record.type.name
        matches = [n for n in ast.ext if isinstance(n, c.Typedef) and n.name == name]
        require(len(matches) == 1 and isinstance(matches[0].type, c.TypeDecl)
                and isinstance(matches[0].type.type, c.Struct), "reference struct " + name)
        found = matches[0].type.type
        require(found.name == (None if name in anonymous else name), "reference struct tag " + name)
        for item in record.type.decls:
            actual = [shape(f) for f in found.decls or [] if f.name == item.name]
            require(actual == [shape(item)], "reference field " + name + "." + item.name)


def expression_layout(ast):
    limits = {"MAX_ARGS": ARGS, "MAX_VARS": 32, "MAX_DEPTH": HEIGHT, "MAX_EXPR": POOL}
    check_limits(ast, limits)
    # The shared expression rules access these fields. Check their signed
    # types, pointer targets and array sizes, independent of field order.
    fields = rules("""
        typedef int int32_t; typedef int Expr; typedef int Intent; typedef int Node;
        struct Expr { int op, line, depth, slot, count; int32_t value; struct Expr *child[MAX_ARGS]; };
        struct Node { Expr *expr; };
        struct Intent { int argc; struct Expr *post; };
        struct Fn { Intent *spec; int count; Node nodes[MAX_VARS]; };
    """)[4:]
    check_fields(ast, fields, {"Node"})
    codes = rules("enum { NUM=256, VAR, CALL, EQ, NE, LE, GE, AND, OR, NEG, SELECT };")[0]
    require(sum(shape(n) == shape(codes) for n in ast.ext if isinstance(n, c.Decl)
                and isinstance(n.type, c.Enum)) == 1, "reference expression codes")

    declarations(ast, rules("_Noreturn void fail(int line, const char *code, const char *fmt, ...);"))


def program_layout(ast):
    """One layout for the parser, resolver, evaluator and writers sharing cl.h."""
    expression_layout(ast)
    check_limits(ast, {"MAX_FN": 64})
    check_fields(ast, pattern("""
        struct Id { const char *name; int line; };
        struct Ref { Id id; struct Ref *next; bool used; };
        struct Range { int32_t lo, hi; };
        struct Param { Id id; Range domain; };
        struct Intent { Id id; Param params[MAX_ARGS]; Range output; Ref *uses; struct Expr *pre; struct Fn *impl; };
        struct Expr { Id id; struct Fn *callee; };
        struct Node { Id id; Ref *deps; int state; };
        struct Fn { Id id, contract; bool unverified; int order[MAX_VARS], ordered, state; Id split; int32_t cut; int paths; };
    """), {"Id", "Param", "Node", "Range"})


def layout(ast):
    program_layout(ast)
    prove_same(ast)
    check_limits(ast, {"MAX_FACTS": FACTS, "MAX_PATHS": 1024, "MAX_STEPS": 1000000})
    # Elaboration of unlisted members in (Value){...} depends on this
    # precise, nonoverlapping set of fields and their declared types.
    expected = rules("""
        typedef long long int64_t;
        typedef int bool;
        typedef struct { int64_t base, delta[MAX_ARGS], lo, hi; bool opaque; } Value;
        typedef struct { Value expr; int sign, last; } Fact;
        static Fact facts[MAX_FACTS];
        static int depth, replay, steps;
        static bool origin, admitted, nonempty;
        static const int64_t limit = INT64_C(1) << 54;
    """)
    declarations(ast, [*expected, *pattern("""
        static Fn *root; static Range box[MAX_ARGS];
        extern Fn *schedule[MAX_FN]; extern int nfunc;
        static Value expr(Expr *,Value *); void verify(void);
    """)])
    check_owners(ast, {
        "root": {"verify", "checked", "compare"}, "schedule": {"verify"}, "nfunc": {"verify"},
        "box": {"verify", "check_box"}, "admitted": {"verify", "check_box"}, "nonempty": {"verify", "check_box"},
        "steps": {"expr", "entry_witness"}, "origin": {"compare", "check_box"}, "replay": {"compare", "check_box"},
        "facts": {"refine", "compare", "advance", "entry_witness"},
        "depth": {"refine", "compare", "advance", "entry_witness", "check_box"},
    })
    require(0 < LIMIT == (1 << 54) <= MAX, "reference coefficient limit")


def interval(x, lo=MIN, hi=MAX):
    return ONE.times(lo) - x, x - ONE.times(hi)


def compare(node, path, names):
    # No arithmetic, hidden calls or table accesses in these predicates.
    require(isinstance(node, c.BinaryOp), "reference comparison")
    for operand in (node.left, node.right):
        require(isinstance(operand, c.ID) and operand.name in names or
                isinstance(operand, c.Constant) and decimal(operand) == 0, "reference comparison operand")
    return split(node, path, names)


def order_rules(body):
    names = {"a": X, "b": Y}
    for name, direction in (("min64", 1), ("max64", -1)):
        stmts = body(name, "int64_t", "int64_t a, int64_t b")
        require(len(stmts) == 1 and isinstance(stmts[0], c.Return) and
                isinstance(stmts[0].expr, c.TernaryOp), name + " selection")
        select = stmts[0].expr
        for truth, path in compare(select.cond, interval(X) + interval(Y), names):
            branch = select.iftrue if truth else select.iffalse
            require(isinstance(branch, c.ID) and branch.name in names, name + " returns one input")
            value = names[branch.name]
            entails(path, [(value - x).times(direction) for x in names.values()], name + " order")

    stmts = body("sign64", "int", "int64_t x")
    require(len(stmts) == 1 and isinstance(stmts[0], c.Return) and isinstance(stmts[0].expr, c.BinaryOp)
            and stmts[0].expr.op == "-", "sign64 difference of booleans")
    diff = stmts[0].expr
    for left, path in compare(diff.left, interval(X), {"x": X}):
        for right, facts in compare(diff.right, path, {"x": X}):
            # C comparisons produce int 0 or 1, so subtraction fits int.
            entails(facts, {-1: [X + ONE], 0: [X, ZERO - X], 1: [ONE - X]}[left - right], "sign64 sign")


def coefficient_rules(body):
    failure = 'fail(line, "proof-required", "coefficient limit");'
    # Write Q for the maximum accepted magnitude. For scale, the left
    # short circuit handles b=0. Otherwise D=abs(b) fits long long, and
    # truncation gives Q=floor(LIMIT/D), -LIMIT/D=-Q. Thus |a|<=Q iff
    # |a*b|<=LIMIT, without computing an out-of-range product first.
    for name, params, variable, divisor in (
            ("bound", "int64_t x, int line", "x", ""),
            ("scale", "int64_t a, int64_t b, int line", "a", " / llabs(b)")):
        scaled = name == "scale"
        stmts = body(name, "int64_t" if scaled else "void", params)
        require(len(stmts) == 1 + scaled and isinstance(stmts[0], c.If) and
                stmts[0].iffalse is None, name + " failure branch")
        block([stmts[0].iftrue], failure, name + " failure")
        guard = stmts[0].cond
        if scaled:
            require(isinstance(guard, c.BinaryOp) and guard.op == "&&" and isinstance(guard.left, c.ID)
                    and guard.left.name == "b", "scale must guard division")
            guard = guard.right
            block(stmts[1:], "return a*b;", "scale result")
            require(1 << 31 <= MAX and MIN <= -LIMIT, "scale magnitudes")
        require(isinstance(guard, c.BinaryOp) and guard.op == "||", name + " range")
        # Each disjunct cuts off one entire integer half-line. Equality
        # with either endpoint must survive, including at both extremes.
        cuts = set()
        for cmp in (guard.left, guard.right):
            require(isinstance(cmp, c.BinaryOp) and isinstance(cmp.left, c.ID)
                    and cmp.left.name == variable, name + " threshold")
            for sign in ("", "-"):
                rhs = pattern("int64_t q = " + sign + "limit" + divisor + ";")[0].init
                if shape(cmp.right) == shape(rhs):
                    cuts.add((cmp.op, sign))
        require(cuts == {("<", "-"), (">", "")}, name + " closed bounds")

def loop(node, index, stop):
    # Exactly the indices [0, stop), in order, with no other exits or
    # writes to the counter except those checked in the loop body.
    ref = pattern(f"void f(void) {{for(int {index}=0;{index}<{stop};{index}++);}}")[0].body.block_items[0]
    require(isinstance(node, c.For) and all(shape(getattr(node, field)) == shape(getattr(ref, field))
            for field in ("init", "cond", "next")), "reference loop " + index)
    return node.stmt


def projections(body):
    # A nonmatching coordinate is the only possible early exit, and k is
    # a sign. The right coefficient is bounded, so its negation fits.
    parallel = body("parallel", "bool", "Value *a, Value *b, int k")
    require(len(parallel) == 2, "parallel structure")
    block([loop(parallel[0], "i", "MAX_ARGS")], "if(a->delta[i]!=k*b->delta[i]) return false;", "parallel pair")
    block(parallel[1:], "return true;", "parallel completion")
    stmts = body("refine", "Value", "Value a, int line")
    require(len(stmts) == 8, "refine structure")
    block(stmts[:4], "if(a.opaque) return a; bound(a.base,line); int64_t lo=a.base, hi=a.base;", "refine start")
    terms = loop(stmts[4], "i", "MAX_ARGS")
    require(isinstance(terms, c.Compound), "refine term loop")
    block(terms.block_items, """
        bound(a.delta[i],line);
        lo += min64(0,a.delta[i]);
        hi += max64(0,a.delta[i]);
    """, "coefficient envelope")
    # For each normalized coordinate in [0,1], its contribution is
    # between the endpoints 0 and delta. After j coefficients the bounds
    # have magnitude at most (j+1)*LIMIT. Check all prefix additions.
    for j in range(1, ARGS + 2):
        require(MIN <= -j * LIMIT <= j * LIMIT <= MAX, "refine prefix sum")
    block(stmts[5:6], "narrow(&a,lo,hi);", "refine intersection")
    facts = loop(stmts[6], "j", "depth")
    require(isinstance(facts, c.Compound) and len(facts.block_items or []) == 6, "refine fact loop")
    block(facts.block_items[:5], """
        Value *b = &facts[j].expr;
        int k = parallel(&a,b,1) ? 1 : parallel(&a,b,-1) ? -1 : 0;
        if (!k) continue;
        int64_t shift = a.base - k*b->base;
        int sign = k*facts[j].sign;
    """, "refine affine transformation")
    # Parallel coefficients cancel, leaving A = shift + k*B. The sign
    # carried by a premise is the sign of the integral value B. Check
    # both multipliers, including the reversal of strict inequalities.
    first = facts.block_items[5]
    require(isinstance(first, c.If) and isinstance(first.iffalse, c.If) and
            first.iffalse.iffalse is not None, "refine trichotomy")
    second = first.iffalse
    block([first.iftrue], "a.hi=min64(a.hi,shift-1);", "refine upper")
    block([second.iftrue], "a.lo=max64(a.lo,shift+1);", "refine lower")
    block([second.iffalse], "narrow(&a,shift,shift);", "refine equality")
    require(MIN <= -2*LIMIT-1 and 2*LIMIT+1 <= MAX, "refine endpoint adjustment")
    for k, sign in product((-1, 1), (-1, 0, 1)):
        path = {-1: (X + ONE,), 0: (X, ZERO - X), 1: (ONE - X,)}[sign]
        names = {"sign": ONE.times(k*sign)}
        diff = X.times(k)
        for upper, facts1 in compare(first.cond, path, names):
            if upper:
                entails(facts1, (diff + ONE,), "refine strict upper")
            else:
                for lower, facts2 in compare(second.cond, facts1, names):
                    entails(facts2, (ONE - diff,) if lower else (diff, ZERO - diff), "refine lower or exact")
    block(stmts[7:], "return a;", "refine result")


def sums(body):
    from copy import deepcopy
    stmts = body("add", "Value", "Value a, Value b, int k, int line")
    require(len(stmts) == 4 and isinstance(stmts[0], c.Decl)
            and isinstance(stmts[0].init, c.InitList) and len(stmts[0].init.exprs) == 4, "add initializer")
    # Both bases are used even on an opaque path. For nonopaque inputs
    # the same linear combination is applied to each of the eight slopes.
    for magnitude in (LIMIT, 1 << 31):
        require(MIN <= -2*magnitude and 2*magnitude <= MAX, "add intermediate range")
    for k in (-1, 1):
        decl = deepcopy(stmts[0])
        for field in decl.init.exprs[2:]:
            require(isinstance(field, c.NamedInitializer) and isinstance(field.expr, c.BinaryOp)
                    and isinstance(field.expr.right, c.TernaryOp), "add interval endpoint")
            choice = field.expr.right
            for positive, path in compare(choice.cond, (), {"k": ONE.times(k)}):
                if positive != (k > 0):
                    entails(path, (ONE,), "add endpoint direction")
            field.expr.right = choice.iftrue if k > 0 else choice.iffalse
        # Negation reverses endpoints. Checking the selected expressions
        # separately also covers INT32_MIN, negated in int64_t.
        low, high = ("b.lo", "b.hi") if k > 0 else ("-b.hi", "-b.lo")
        block([decl], "Value c={.base=a.base+k*b.base, .opaque=a.opaque||b.opaque,"
              f".lo=a.lo+{low}, .hi=a.hi+{high}}};", "add signed bounds")
    block(stmts[1:2], "if(c.opaque) return interval(c.lo,c.hi);", "add interval fallback")
    block([loop(stmts[2], "i", "MAX_ARGS")], "c.delta[i]=a.delta[i]+k*b.delta[i];", "add coefficients")
    block(stmts[3:], "return refine(c,line);", "add projection")


def products(body):
    stmts = body("multiply", "Value", "Value a, Value b, int line")
    require(len(stmts) == 7 and isinstance(stmts[1], c.If) and stmts[1].iffalse is None and
            isinstance(stmts[1].iftrue, c.Compound), "multiply branches")
    # All direct products are of two i32 endpoints stored in int64_t.
    # Coefficients instead pass through the proved, rejecting scale guard.
    require(MIN <= -(1 << 62) and (1 << 62) <= MAX, "multiply endpoint range")
    block(stmts[:1], "if(a.lo==a.hi) {Value tmp=a; a=b; b=tmp;}", "multiply normalization")
    exact_guard = pattern("bool exact = b.lo == b.hi && !a.opaque;")[0].init
    require(shape(stmts[1].cond) == shape(exact_guard), "multiply exact operand")
    exact = stmts[1].iftrue.block_items
    require(len(exact or []) == 8, "multiply affine path")
    block(exact[:4], "int64_t k=b.lo, l=a.lo*k, h=a.hi*k; a.base=scale(a.base,k,line);", "multiply scaling")
    block([loop(exact[4], "i", "MAX_ARGS")], "a.delta[i]=scale(a.delta[i],k,line);", "multiply slopes")
    block(exact[5:], "a.lo=min64(l,h); a.hi=max64(l,h); return refine(a,line);", "multiply signed bounds")

    # Holding either operand fixed makes the product affine in the other.
    # Two endpoint reductions therefore suffice, even for correlated inputs.
    corners = dict(zip("xyzw", product(("lo", "hi"), repeat=2)))
    block(stmts[2:6], "int64_t " + ",".join(f"{v}=a.{i}*b.{j}" for v, (i, j) in corners.items()) + ";",
          "multiply corners")
    corner_bounds(stmts[6], corners, "multiply")


# These decisions can only observe the order of two endpoints and zero,
# not their magnitudes. Each primitive compares members of ONE ordered set.
# Boolean results may be combined, but never compared to an endpoint.
RELATIONS = {"<": lt, ">": gt, "<=": le, ">=": ge, "==": eq, "!=": ne}


@lru_cache(maxsize=None)
def operand(name):
    return shape(pattern("int t=" + name + ";")[0].init)


def predicate(expr, values, equality=None):
    require(isinstance(expr, c.BinaryOp), "reference predicate")
    left, right = expr.left, expr.right
    if expr.op in ("&&", "||") or (expr.op in ("==", "!=") and isinstance(left, c.BinaryOp)):
        a, b = predicate(left, values, equality), predicate(right, values, equality)
        if expr.op == "&&":
            return a and b
        if expr.op == "||":
            return a or b
        return RELATIONS[expr.op](a, b)
    require(expr.op in RELATIONS, "reference relation")
    if equality is not None and shape(left) == operand("op") and shape(right) == operand("EQ"):
        require(expr.op == "==", "reference equality opcode")
        return equality
    def value(node):
        for name, v in values.items():
            if shape(node) == operand(name):
                return v
        require(False, "reference ordered operand")
    return RELATIONS[expr.op](value(left), value(right))


def ranges(body):
    # Preserve the classification of failures, even for an empty interval
    # with endpoints outside i32. All comparisons below are signed.
    checks = body("checked", "Value", "Value a, int line")
    require(len(checks) == 3 and all(isinstance(s, c.If) and s.iffalse is None for s in checks[:2]),
            "checked range guards")
    block([checks[0].iftrue, checks[1].iftrue, checks[2]], """
        fail(line,"proof-required","inconsistent path constraints");
        fail(line,"overflow","cannot prove intermediate i32 range in %s",root->id.name);
        return a;
    """, "checked diagnostics")
    # Representatives for every weak ordering of (lo,hi,INT32_MIN,INT32_MAX).
    # Two distinct values in each open interval suffice for two endpoints.
    for lo, hi in product(range(-3, 5), repeat=2):
        values = {"a.lo": lo, "a.hi": hi, "INT32_MIN": -1, "INT32_MAX": 2}
        empty = predicate(checks[0].cond, values)
        overflow = predicate(checks[1].cond, values)
        require(empty == (lo > hi) and (empty or overflow == (lo < -1 or hi > 2)), "checked interval")


def cases(node, labels):
    require(isinstance(node, c.Switch) and shape(node.cond) == operand("op")
            and isinstance(node.stmt, c.Compound), "reference comparison switch")
    branches = node.stmt.block_items or []
    require(len(branches) == len(labels)+1 and isinstance(branches[-1], c.Default), "comparison cases")
    for case, label in zip(branches, labels):
        require(isinstance(case, c.Case) and shape(case.expr) == operand(label), "comparison opcode")
    return [branch.stmts or [] for branch in branches]


def comparisons(body):
    stmts = body("compare", "int", "Value d, int op, int line")
    require(len(stmts) == 10, "comparison structure")
    block(stmts[:1], 'if(d.lo>d.hi) fail(line,"proof-required","inconsistent comparison");', "empty difference")
    labels = ("'<'", "'>'", "LE", "GE")
    direct = cases(stmts[1], labels)
    # For each valid depth below capacity there is exactly one writable
    # slot. A reused sign must be checked against the freshly computed range.
    block(stmts[2:-1], """
        if(d.opaque) fail(line,"proof-required","interval too wide in %s; supply a split or stronger contract",root->id.name);
        if(depth==MAX_FACTS) fail(line,"budget","too many independent conditions");
        int sign=depth<replay ? facts[depth].sign : sign64(d.lo);
        if(sign<sign64(d.lo) || sign>sign64(d.hi)) fail(line,"proof-required","inconsistent replay");
        facts[depth]=(Fact){d,sign,sign64(d.hi)};
        depth++;
        origin=origin && sign64(d.base)==sign;
    """, "comparison replay and origin")
    selected = cases(stmts[-1], labels+("EQ",))
    for i, relation in enumerate((lt, gt, le, ge, eq, ne)):
        branch = direct[min(4, i)]
        require(len(branch) == (2 if i < 4 else 1) and (i >= 4 or isinstance(branch[1], c.Break)),
                "comparison fallthrough")
        test = branch[0]
        require(isinstance(test, c.If) and test.iffalse is None and isinstance(test.iftrue, c.Return)
                and len(selected[i]) == 1 and isinstance(selected[i][0], c.Return), "comparison decision")
        # Two distinct negatives and positives represent all possible ties
        # and strict orders. The interior can see exactly the signs below.
        for lo, hi in combinations_with_replacement(range(-2, 3), 2):
            values = {"d.lo": lo, "d.hi": hi, "0": 0}
            answers = {relation(v, 0) for v in range(lo, hi+1)}
            known = predicate(test.cond, values)
            answer = predicate(test.iftrue.expr, values, relation is eq)
            require(known == (len(answers) == 1) and (not known or answer in answers),
                    "comparison certainty or answer")
        for sign in (-1, 0, 1):
            answer = predicate(selected[i][0].expr, {"sign": sign, "0": 0})
            require(answer == relation(sign, 0), "comparison sign decision")


def successor(body):
    stmts = body("advance", "bool", "void")
    require(len(stmts) == 2 and isinstance(stmts[0], c.While) and shape(stmts[0].cond) == operand("depth")
            and isinstance(stmts[0].stmt, c.Compound), "advance loop")
    block(stmts[1:], "return false;", "advance exhaustion")
    step = stmts[0].stmt.block_items
    require(len(step or []) == 3 and isinstance(step[1], c.If) and step[1].iffalse is None and
            isinstance(step[1].iftrue, c.Compound), "advance step")
    block([step[0], step[2]], "Fact *f=&facts[depth-1]; depth--;", "advance pop")
    block(step[1].iftrue.block_items, "f->sign++; return true;", "advance next sign")
    # At positive depth the last index is in bounds. Exhausted suffixes
    # are popped one slot at a time, so the first increment is rightmost.
    for sign, last in combinations_with_replacement((-1, 0, 1), 2):
        more = predicate(step[1].cond, {"f->sign": sign, "f->last": last})
        require(more == (sign+1 <= last), "advance skips or repeats a sign")


def truth_rule(expr, atoms, expected, label):
    # Each equality is an independent proposition. Check the full truth
    # table, including combinations that valid inputs might never reach.
    keys = [frozenset((operand(x), operand(y))) for x, y in atoms]

    def evaluate(node, bits):
        require(isinstance(node, c.BinaryOp), label)
        if node.op in ("&&", "||"):
            a, b = evaluate(node.left, bits), evaluate(node.right, bits)
            return a and b if node.op == "&&" else a or b
        key = frozenset((shape(node.left), shape(node.right)))
        require(node.op in ("==", "!=") and key in keys, label)
        return bits[keys.index(key)] == (node.op == "==")

    for bits in product((False, True), repeat=len(keys)):
        require(evaluate(expr, bits) == expected(*bits), label)


def expressions(body):
    # Induction on height. Both recursive calls use a direct child, and
    # the verified loop visits the prefix [0,count) with no other exits.
    def guard(item, result):
        require(isinstance(item, c.If) and item.iffalse is None, "expression guard")
        block([item.iftrue], "return " + result + ";", "expression decision")
        return item.cond

    scan = body("mentions", "bool", "Expr *e, int slot")
    require(len(scan) == 3, "mentions structure")
    truth_rule(guard(scan[0], "true"), [("e->op", "VAR"), ("e->slot", "slot")],
               lambda variable, target: variable and target, "mentions variable")
    block([loop(scan[1], "i", "e->count"), scan[2]],
          "if(mentions(e->child[i],slot)) return true; return false;", "mentions child search")

    same = body("identical", "bool", "Expr *a, Expr *b")
    require(len(same) == 5, "identical structure")
    truth_rule(guard(same[0], "false"), [("a->op", "b->op"), ("a->count", "b->count"), ("a->op", "CALL")],
               lambda op, count, call: not (op and count) or call, "identical shape")
    # At this point both widths agree, so indexing the second tree with
    # the first tree's counter is valid. A call is never an identity.
    block(same[1:3], """
        if(a->op==NUM) return a->value==b->value;
        if(a->op==VAR) return a->slot==b->slot;
    """, "identical leaves")
    block([loop(same[3], "i", "a->count"), same[4]],
          "if(!identical(a->child[i],b->child[i])) return false; return true;", "identical child pairs")

    definition = body("definition", "bool", "Fn *f")
    require(len(definition) == 4, "definition structure")
    block([definition[0], definition[1], definition[3]], """
        Expr *post=f->spec->post;
        if(post->op!=EQ) return false;
        return false;
    """, "definition equality")
    step = loop(definition[2], "i", "2")
    require(isinstance(step, c.Compound) and len(step.block_items or []) == 2, "definition sides")
    lhs, test = step.block_items
    block([lhs], "Expr *lhs=post->child[i];", "definition selected side")
    condition = guard(test, "true")
    require(isinstance(condition, c.BinaryOp) and condition.op == "&&", "definition conjunction")
    truth_rule(condition.left, [("lhs->op", "VAR"), ("lhs->slot", "f->spec->argc+f->count-1")],
               lambda variable, result: variable and result, "definition result slot")
    # For 1..MAX_VARS nodes the last index is valid, and the result slot
    # is at most MAX_ARGS+MAX_VARS-1. For i in {0,1}, 1-i selects its peer.
    require(shape(condition.right) == operand("identical(f->nodes[f->count-1].expr,post->child[1-i])"),
            "definition opposite side")


def definition(fn, name, result, args, *, external=False):
    linkage = "" if external else "static "
    signature = pattern(f"{linkage}{result} {name}({args});")[0]
    require(fn and not fn.param_decls and shape(fn.decl) == shape(signature)
            and isinstance(fn.body, c.Compound) and fn.body.block_items, "reference signature " + name)
    return fn.body.block_items


def proof_bodies(ast, assumptions):
    functions = {}
    for node in ast.ext:
        if isinstance(node, c.FuncDef) and node.decl.name in assumptions:
            require(node.decl.name not in functions, "duplicate reference definition")
            functions[node.decl.name] = node
    verified = {}

    def body(name, result, args, *, external=False):
        items = definition(functions.get(name), name, result, args, external=external)
        verified[name] = assumptions[name]
        return items

    return body, verified


def prove_same(ast):
    """C strcmp returns zero exactly on equal byte strings, with no fixed magnitude."""
    assumptions = {"same": ["readable NUL-terminated arguments and standard strcmp"]}
    body, checked = proof_bodies(ast, assumptions)
    items = body("same", "inline bool", "const char *a, const char *b")
    require(len(items) == 1 and isinstance(items[0], c.Return), "name comparison return")
    # predicate accepts only comparisons of the given operands and Boolean
    # combinations. Negative, zero and positive exhaust their order types.
    for sign in (-1, 0, 1):
        values = {"strcmp(a,b)": sign, "0": 0}
        require(predicate(items[0].expr, values) == (sign == 0), "name equality")
    return checked


PARSED = [
    "stable funcs/intents prefixes of 0..64 rows, 0..8 parameters, 1..32 nodes, final result, mandatory post",
    "disjoint writable syntax trees of height 1..64 with valid opcodes and arities, CALL width 0..8",
    "finite disjoint dependency lists with distinct entries, stable links, writable flags and terminated names",
    "initialized fields and diagnostic names, no outside writes, standard strcmp, valid operator_name",
    "sufficient stack for bounded traversal", FAIL,
]
BIND = [
    *PARSED, "unique functions linked bijectively to intents, distinct nonreserved visible names in this scope",
    "completed nodes exactly fill the ordered prefix, active nodes form the traversal path, others unseen",
    "dependency flags reflect prior marks and are clear on fresh nodes",
]


def bind_rules(ast, body):
    """Prove slot selection, dependency effects and the type returned on success."""
    from prove_runtime import POS, START
    modes = ("PRE", "POST", "BODY")
    tag = rules("enum Mode {PRE,POST,BODY};")[0]
    require(sum(shape(node) == shape(tag) for node in ast.ext if isinstance(node, c.Decl)
                and isinstance(node.type, c.Enum)) == 1, "reference binding modes")
    declarations(ast, pattern("static bool saw_result;"))
    items = body("bind_expr", "bool", "Fn *f, Node *node, Expr *e, enum Mode mode")
    require(len(items) == 10, "reference binding structure")
    block(items[:2], "Intent *s=f->spec; bool types[MAX_ARGS];", "binding frame")
    block([loop(items[2], "i", "e->count")],
          "types[i]=bind_expr(f,node,e->child[i],mode);", "binding child order and context")
    # Before child i the prefix [0,i) is initialized. Both later type
    # loops use the identical count. A fresh visit decreases the number
    # of unseen nodes even if its expression starts at maximum height.
    prefix = interval(N, 0, ARGS) + (ZERO - X, X + ONE - N)
    entails(prefix, (*interval(X, 0, ARGS - 1), X + ONE - N), "bind child and type index")
    unseen, height, child = POS, START, N
    descent = interval(unseen, 0, 32) + interval(height, 1, HEIGHT)
    rank = unseen.times(HEIGHT) + height
    entails(descent + (ONE - child, child + ONE - height),
            (unseen.times(HEIGHT) + child + ONE - rank,), "bind child rank")
    entails(descent + (ONE - unseen,), ((unseen - ONE).times(HEIGHT) + ONE.times(HEIGHT) + ONE - rank,),
            "bind visit rank")

    def guard(node, condition=None):
        require(isinstance(node, c.If) and node.iffalse is None and
                (condition is None or shape(node.cond) == operand(condition)), "reference binding guard")
        return node.iftrue

    def arm(node, condition, count):
        branch = guard(node, condition)
        require(isinstance(branch, c.Compound) and len(branch.block_items or []) == count,
                "reference binding arm")
        return branch.block_items

    block([guard(items[3], "e->op==NUM")], "return false;", "integer literal")
    var = arm(items[4], "e->op==VAR", 4)
    # Only POST can mark result. Other variable bindings leave the flag
    # unchanged, so a full POST traversal accumulates existential mention.
    block(var[:2], """
        if(mode==POST && same(e->id.name,"result")) {
            saw_result=true; e->slot=s->argc+f->count-1; return false;
        }
        int limit=s->argc+(mode==BODY ? f->count-1 : 0);
    """, "postcondition result and visible prefix")
    found = arm(loop(var[2], "i", "limit"), "same(slot_name(f,i),e->id.name)", 3)
    block([found[0], found[2], var[3]], """
        e->slot=i; return false; fail(e->line,"unknown-value","%s",e->id.name);
    """, "first match or exhausted scope")
    local = arm(found[1], "node", 2)
    block([local[0], guard(local[1])], """
        require_edge(node->deps,e->id,node->id.name); visit(f,i-s->argc);
    """, "local edge before following the producer")
    # The visit guard may compare only i and argc. Their three order
    # classes distinguish every possible input, including argc=0.
    for order in (-1, 0, 1):
        require(predicate(local[1].cond, {"i": order, "s->argc": 0}) == (order >= 0),
                "bind parameter versus producer")
    argc, count, i = Y, N, X
    bounds = interval(argc, 0, ARGS) + interval(count, 1, 32)
    result = argc + count - ONE
    for mode in modes:
        limit = result if mode == "BODY" else argc
        entails(bounds, (*interval(limit, 0, ARGS + 31), limit - result), "bind scope size")
        active = bounds + (ZERO - i, i + ONE - limit)
        entails(active, (i + ONE - result,), "bind excludes final slot")
        if mode == "POST":
            entails(bounds, (*interval(result, 0, ARGS + 31), argc - result), "bind result slot")
        if mode == "BODY":
            entails(active + (argc - i,), (i - argc + ONE - (count - ONE), *interval(i - argc, 0, 30)),
                    "bind visit only non-result nodes")
        else:
            entails(active, (i + ONE - argc,), "bind contract parameters only")

    # Each successful call marks the function spelling on this node
    # and the resolved intent spelling on the caller's spec. The two
    # namespaces and their diagnostic positions need not coincide.
    call = arm(items[5], "e->op==CALL", 9)
    block(call[:3], """
        if(!node) fail(e->line,"contract","calls are forbidden in contracts");
        Fn *g=find_fn(e->id.name);
        if(!g) fail(e->line,"unknown-function","%s",e->id.name);
    """, "body call and lookup")
    block(call[3:5], """
        require_edge(node->deps,e->id,node->id.name);
        require_edge(s->uses,(Id){g->spec->id.name,e->line},s->id.name);
    """, "function and intent edges")
    block([guard(call[5]), loop(call[6], "i", "e->count"), *call[7:]], """
        fail(e->line,"arity","%s",g->id.name);
        if(types[i]) fail(e->line,"type","expected integer argument");
        e->callee=g; return false;
    """, "check all argument types before publishing the callee")
    for order in (-1, 0, 1):
        require(predicate(call[5].cond, {"e->count": order, "g->spec->argc": 0}) == (order != 0),
                "bind call arity")

    # Evaluate only Boolean combinations of the specified, initialized
    # operands. Validate both subtrees even if one branch short-circuits.
    def truth(expr, atoms):
        key = shape(expr)
        if key in atoms:
            return atoms[key]
        if isinstance(expr, c.UnaryOp) and expr.op == "!":
            return not truth(expr.expr, atoms)
        require(isinstance(expr, c.BinaryOp) and expr.op in ("&&", "||", "==", "!="), "bind type test")
        a, b = truth(expr.left, atoms), truth(expr.right, atoms)
        return {"&&": a and b, "||": a or b, "==": a == b, "!=": a != b}[expr.op]

    select = arm(items[6], "e->op==SELECT", 2)
    block([guard(select[0])], 'fail(e->line,"type","?: expects a boolean guard and matching branches");',
          "conditional type failure")
    require(isinstance(select[1], c.Return) and select[1].expr is not None, "conditional return")
    for bits in product((False, True), repeat=3):
        types = {operand(f"types[{k}]"): bit for k, bit in enumerate(bits)}
        reject = truth(select[0].cond, types)
        require(reject == (not bits[0] or bits[1] != bits[2]) and
                (reject or truth(select[1].expr, types) == bits[1]), "conditional type")

    logical, check, answer = items[7:]
    require(isinstance(logical, c.Decl) and logical.name == "logical" and logical.init is not None and
            shape(logical.type) == shape(pattern("bool logical;")[0].type) and
            not logical.storage and not logical.funcspec and not logical.align and
            isinstance(answer, c.Return) and answer.expr is not None, "logical type declaration")
    mismatch = loop(check, "i", "e->count")
    block([guard(mismatch)], 'fail(e->line,"type","invalid operand of %s",operator_name(e->op));',
          "operand type failure")
    boolean = ("AND", "OR", "'!'")
    relations = ("EQ", "NE", "'<'", "'>'", "LE", "GE")
    codes = (*boolean, *relations, "NEG", "'+'", "'-'", "'*'", "'/'", "'%'")
    for op in codes:
        atoms = {operand("e->op==" + code): op == code for code in codes}
        requested = truth(logical.init, atoms)
        require(requested == (op in boolean), "bind operand class")
        for bit in (False, True):
            operands = {operand("types[i]"): bit, operand("logical"): requested}
            require(truth(mismatch.cond, operands) == (bit != requested), "bind operand type")
        atoms[operand("logical")] = requested
        require(truth(answer.expr, atoms) == (op in boolean or op in relations), "bind operator result")


def ordering_rules(body):
    """Induct on unseen vertices, sharing the invariant for both DFS tables."""
    def enter(items, owner, diagnostic, capacity):
        done, cycle, mark = items[:3]
        require(all(isinstance(test, c.If) and test.iffalse is None for test in (done, cycle)),
                "reference traversal guards")
        state = owner + "->state"
        for color in range(3):
            values = {state: color, "0": 0, "1": 1, "2": 2}
            require(predicate(done.cond, values) == (color == 2), "completed vertex")
            if color != 2:
                require(predicate(cycle.cond, values) == (color == 1), "active vertex")
        block([done.iftrue, cycle.iftrue, mark], "return;" + diagnostic + state + "=1;", "enter traversal")

        # X completed vertices form the output prefix, Y active vertices
        # form the call path. Initially X=Y=0. No other vertex has a slot.
        # 0 -> 1 consumes one unseen vertex before any outgoing edge.
        invariant = interval(N, 1, capacity) + (ZERO-X, ZERO-Y, X+Y-N)
        unseen = N-X-Y
        entails(invariant + (ONE-unseen,), (Y+ONE-N, X+Y+ONE-N, N-X-(Y+ONE)+ONE-unseen),
                "strictly decreasing unseen count")
        # Recursive continuations preserve this vertex on the path. Reuse
        # the invariant with arbitrary updated counts on return. 1 -> 2
        # and one postincrement are consecutive, with no intervening call.
        entails(invariant + (ONE-Y,), (*interval(X, 0, capacity-1), X+ONE-N,
                                      ONE-Y, X+ONE+(Y-ONE)-N), "unique bounded publication")

    node = body("visit", "void", "Fn *f, int i")
    require(len(node) == 8, "node traversal")
    block(node[:1], "Node *n=&f->nodes[i];", "node selection")
    enter(node[1:4], "n", 'fail(n->id.line,"cycle","%s.%s",f->id.name,n->id.name);', 32)
    # bind_expr traverses every local producer, including both arms of
    # a conditional. A returned producer is already in the prefix.
    block(node[4:], """
        if(bind_expr(f,n,n->expr,BODY)) fail(n->id.line,"type","%s must produce an integer",n->id.name);
        exact(n->deps,n->id.name);
        n->state=2;
        f->order[f->ordered++]=i;
    """, "node dependencies and publication")

    fn = body("order_fn", "void", "Fn *f")
    require(len(fn) == 6, "function traversal")
    enter(fn[:3], "f", 'fail(f->id.line,"cycle","recursive intent %s",f->spec->id.name);', 64)
    # Each used intent was marked by a bound call. Uniqueness and
    # coverage of implementations make this scan visit exactly its target.
    block(fn[3:], """
        for(Ref *r=f->spec->uses;r;r=r->next)
            for(int i=0;i<nfunc;i++) if(same(r->id.name,funcs[i].spec->id.name)) order_fn(&funcs[i]);
        schedule[scheduled++]=f;
        f->state=2;
    """, "function dependencies and publication")


def link_rules(body):
    """Connect the resolver phases on a successful first invocation."""
    items = body("resolve", "void", "void", external=True)
    require(len(items) == 5, "reference resolution phases")
    # All triangular scans compare each pair once. First-match lookup
    # must give back this row, excluding duplicate function identities.
    pairs = loop(loop(items[0], "i", "nintent"), "j", "i")
    block([pairs], """
        if(same(intents[i].id.name,intents[j].id.name))
            fail(intents[i].id.line,"duplicate","intent %s",intents[i].id.name);
    """, "unique intent names")
    link = loop(items[1], "i", "nfunc")
    require(isinstance(link, c.Compound) and len(link.block_items or []) == 6, "reference link structure")
    row = link.block_items
    block([*row[:2], loop(row[2], "j", "nintent")], """
        Fn *f=&funcs[i];
        if(find_fn(f->id.name)!=f) fail(f->id.line,"duplicate","fn %s",f->id.name);
        if(same(f->contract.name,intents[j].id.name)) f->spec=&intents[j];
    """, "resolve implementation names")
    # A null spec or an occupied inverse slot cannot pass. The coverage
    # scan establishes the other direction before binding even one call.
    block([*row[3:], loop(items[2], "i", "nintent")], """
        if(!f->spec) fail(f->contract.line,"unknown-intent","%s",f->contract.name);
        if(f->spec->impl) fail(f->id.line,"duplicate","implementation of %s",f->contract.name);
        f->spec->impl=f;
        if(!intents[i].impl) fail(intents[i].id.line,"missing-implementation","%s",intents[i].id.name);
    """, "one implementation per intent")

    scope = loop(items[3], "i", "nfunc")
    require(isinstance(scope, c.Compound) and len(scope.block_items or []) == 9, "reference scope structure")
    row = scope.block_items
    block(row[:2], "Fn *f=&funcs[i]; Intent *s=f->spec;", "resolve scope")
    names = loop(row[2], "k", "s->argc+f->count-1")
    require(isinstance(names, c.Compound) and len(names.block_items or []) == 3, "reference namespace")
    first, reserved, earlier = names.block_items
    block([first, reserved, loop(earlier, "j", "k")], """
        const char *name=slot_name(f,k);
        if(same(name,"result") || find_fn(name)) fail(f->id.line,"reserved","%s",name);
        if(same(name,slot_name(f,j))) fail(f->id.line,"duplicate","%s",name);
    """, "distinct visible value names")
    bounds = interval(Y, 0, ARGS) + interval(N, 1, 32)
    limit = Y+N-ONE
    entails(bounds, (*interval(limit, 0, ARGS+31), *interval(N-ONE, 0, 31)), "scope and root")
    entails(bounds + (ZERO-X, X+ONE-limit), (*interval(X, 0, ARGS+30), X+ONE-Y-N), "visible slot")

    # PRE sees parameters only. POST starts with a cleared marker and
    # must succeed before that marker is read. Only the result is a root.
    block(row[3:7], """
        if(s->pre && !bind_expr(f,NULL,s->pre,PRE)) fail(s->pre->line,"type","requires must be boolean");
        saw_result=false;
        if(!bind_expr(f,NULL,s->post,POST) || !saw_result)
            fail(s->post->line,"contract","ensures must be boolean and mention result");
        visit(f,f->count-1);
    """, "contract modes and result root")
    # After visit returns there are no active nodes. Rejecting all unseen
    # nodes makes the prefix a permutation. The final scan starts one DFS
    # at every function, so disconnected functions are also scheduled.
    block([loop(row[7], "j", "f->count"), row[8], loop(items[4], "i", "nfunc")], """
        if(!f->nodes[j].state) fail(f->nodes[j].id.line,"dead-node","%s",f->nodes[j].id.name);
        exact(s->uses,s->id.name);
        order_fn(&funcs[i]);
    """, "node coverage, exact call set and complete schedule")


def prove_run(ast):
    """Concrete execution on resolved trees. Does not prove the resolver or a postcondition."""
    functions, nodes, budget = 64, 32, 1000000
    program_layout(ast)
    check_limits(ast, {"MAX_FN": functions, "MAX_STEPS": budget})
    declarations(ast, pattern("""
        static size_t steps;
        static int32_t eval(Expr *e, int32_t *slots);
        int32_t lookup(Fn *fn, int32_t *args, int line);
        const char *operator_name(int op);
    """))
    # eval checks every statement, with the preincrement as the sole access.
    check_owners(ast, {"steps": {"eval"}})
    common = [
        "stable resolved program, 1..64 functions, 0..8 parameters, 1..32 nodes with result last",
        "order is a full dependency-first permutation, callees precede callers in a topological order",
        "initialized typed trees of height 1..64, correct opcode arities, slot bindings and call targets",
        "integer nodes and arguments, Boolean preconditions over parameters, readable terminated diagnostic names",
        "sequential run, stack for 4160 lookup/eval frames, int and long cover i32, size_t at least 32 bits",
        "standard INT32 limits, 8-bit bytes, operator_name returns a readable terminated spelling", FAIL,
    ]
    body, checked = proof_bodies(ast, {
        "lookup": [*common, "valid function and readable argc-element i32 argument prefix"],
        "eval": [*common, "current tree and frame with parameters and previously scheduled node values"],
    })

    # Mutual induction. Function rank r is zero based. lookup has rank
    # (r+1)*(H+1) and eval at height h has rank r*(H+1)+h. Only direct
    # children, roots in this frame and strictly earlier callees are used.
    rank = (X + ONE).times(HEIGHT + 1)
    expr = X.times(HEIGHT + 1) + Y
    tree = interval(X, 0, functions-1) + interval(Y, 1, HEIGHT)
    entails(tree, (*interval(rank, 1, functions*(HEIGHT+1)), ONE-expr, expr+ONE-rank), "run tree rank")
    entails((*tree, ONE-N, N+ONE-Y), (X.times(HEIGHT+1)+N+ONE-expr,), "run child rank")
    entails((*tree, ZERO-N, N+ONE-X), ((N+ONE).times(HEIGHT+1)+ONE-expr,), "run callee rank")

    frame = body("lookup", "int32_t", "Fn *fn, int32_t *args, int line", external=True)
    require(len(frame) == 6, "reference lookup structure")
    block(frame[:2], "int32_t slots[MAX_ARGS+MAX_VARS]; int a=fn->spec->argc;", "lookup frame")
    params = loop(frame[2], "i", "a")
    require(isinstance(params, c.Compound) and len(params.block_items or []) == 3, "lookup parameters")
    param, guard, save = params.block_items
    block([param], "Param p=fn->spec->params[i];", "lookup parameter selection")
    require(isinstance(guard, c.If) and guard.iffalse is None, "lookup parameter guard")
    # Three ranks realize every weak order, including singleton and empty domains.
    for value, lo, hi in product(range(3), repeat=3):
        outside = predicate(guard.cond, {"args[i]": value, "p.domain.lo": lo, "p.domain.hi": hi})
        require(outside == (not lo <= value <= hi), "lookup argument range")
    block([guard.iftrue, save, frame[3]], """
        fail(line,"argument-range","%s.%s=%ld outside %ld..%ld",fn->id.name,p.id.name,
             (long)args[i],(long)p.domain.lo,(long)p.domain.hi);
        slots[i]=args[i];
        if(fn->spec->pre && !eval(fn->spec->pre,slots))
            fail(line,"precondition","call violates %s.requires",fn->contract.name);
    """, "lookup validation order")
    block([loop(frame[4], "j", "fn->ordered"), frame[5]], """
        { int i=fn->order[j]; slots[a+i]=eval(fn->nodes[i].expr,slots); }
        return slots[a+fn->count-1];
    """, "lookup schedule")
    # Induction on the initialized prefix. The first pass fills [0,a).
    # Each scheduled i consumes only that prefix and earlier node slots,
    # then initializes one fresh slot. A permutation covers count-1.
    prefix = (*interval(X, 0, ARGS), ZERO-N, N+ONE-X)
    entails(prefix, (*interval(N, 0, ARGS-1), N+ONE-X), "run argument and call prefix")
    extent = interval(X, 0, ARGS) + interval(Y, 1, nodes)
    entails((*extent, ZERO-N, N+ONE-Y),
            (*interval(N, 0, nodes-1), X-(X+N), *interval(X+N, 0, ARGS+nodes-1)), "run node slot")
    entails(extent, (*interval(X+Y-ONE, 0, ARGS+nodes-1), X-(X+Y-ONE)), "run result slot")

    items = body("eval", "int32_t", "Expr *e, int32_t *slots")
    require(len(items) == 15, "reference eval structure")
    block(items[:3], """
        if(++steps>MAX_STEPS) fail(e->line,"budget","runtime exceeded %d expression steps",MAX_STEPS);
        if(e->op==NUM) return e->value;
        if(e->op==VAR) return slots[e->slot];
    """, "eval budget and leaves")
    entails(interval(X, 0, budget), interval(X+ONE, 1, (1 << 32)-1), "run step increment")
    entails(interval(X, 0, budget-1), interval(X+ONE, 1, budget), "run admitted step")
    call = items[3]
    require(isinstance(call, c.If) and shape(call.cond) == operand("e->op==CALL") and call.iffalse is None
            and isinstance(call.iftrue, c.Compound) and len(call.iftrue.block_items or []) == 3, "eval call")
    args, fill, invoke = call.iftrue.block_items
    block([args, loop(fill, "i", "e->count"), invoke], """
        int32_t args[MAX_ARGS]={0};
        args[i]=eval(e->child[i],slots);
        return lookup(e->callee,args,e->line);
    """, "eval ordered arguments")
    # After leaves and calls, every opcode has a first operand. SELECT
    # consumes exactly one other child. Binary logical RHSs are evaluated
    # only for true AND or false OR and are normalized by type induction.
    block([*items[4:8], items[10]], """
        int64_t x=eval(e->child[0],slots), y=0, z=0;
        if(e->op==SELECT) return eval(e->child[x?1:2],slots);
        if(e->count==2) y=eval(e->child[1],slots);
    """, "eval child selection")
    for decision, opcode in zip(items[8:10], ("AND", "OR")):
        require(isinstance(decision, c.If) and decision.iffalse is None and
                isinstance(decision.iftrue, c.Return) and isinstance(decision.cond, c.BinaryOp)
                and decision.cond.op == "&&" and shape(decision.cond.left) == operand("e->op==" + opcode),
                "eval logical guard")
        test = shape(decision.cond.right)
        require(test in (operand("x"), operand("!x")), "eval logical input")
        result = decimal(decision.iftrue.expr)
        for x, y in product((0, 1), repeat=2):
            skip = (test == operand("x")) == bool(x)
            expected = x and y if opcode == "AND" else x or y
            require(skip == (x == (opcode == "OR")) and (result if skip else y) == expected,
                    "eval short circuit " + opcode)
    div = items[11]
    require(isinstance(div, c.If) and div.iffalse is None, "eval division guard")
    truth_rule(div.cond, [("e->op", "'/'"), ("e->op", "'%'")],
               lambda quotient, remainder: quotient or remainder, "eval guarded opcodes")
    block([div.iftrue], """{
        if(!y){fail(e->line,"division-by-zero","i32");}
        if(x==INT32_MIN && y==-1){fail(e->line,"overflow","i32 division");}
    }""", "eval division exceptional pairs")

    # Exact arithmetic in int64_t before narrowing. Affine and bilinear
    # extrema on the closed i32 box occur at corners. Truncating division
    # by |y|>=1 gives |q|<=|x| and |r|<|y|. Only MIN/-1 can exceed i32.
    lo, hi = -(1 << 31), (1 << 31)-1
    arithmetic = {"NEG": "-x", "'+'": "x+y", "'-'": "x-y", "'*'": "x*y", "'/'": "x/y", "'%'": "x%y"}
    relations = {"'<'": lt, "'>'": gt, "LE": le, "GE": ge, "EQ": eq, "NE": ne}
    labels = ("NEG", "'!'", "'+'", "'-'", "'*'", "'/'", "'%'", *relations, "OR", "AND")
    switch = items[12]
    require(isinstance(switch, c.Switch) and shape(switch.cond) == operand("e->op")
            and isinstance(switch.stmt, c.Compound), "eval dispatch")
    branches = switch.stmt.block_items or []
    require(len(branches) == len(labels)+1 and isinstance(branches[-1], c.Default), "eval cases")
    for label, arm in zip(labels, branches):
        require(isinstance(arm, c.Case) and shape(arm.expr) == operand(label), "eval opcode " + label)
        code = arm.stmts or []
        if label in arithmetic:
            block(code, "z="+arithmetic[label]+"; break;", "eval arithmetic " + label)
        elif label in relations:
            require(len(code) == 1 and isinstance(code[0], c.Return), "eval comparison")
            for order in (-1, 0, 1):
                require(predicate(code[0].expr, {"x": order, "y": 0}) == relations[label](order, 0),
                        "eval relation " + label)
        elif label == "OR":
            require(not code, "eval logical fallthrough")
        else:
            block(code, "return !x;" if label == "'!'" else "return (int32_t)y;", "eval Boolean result")
    block(branches[-1].stmts, 'fail(e->line,"internal","bad opcode");', "eval unknown opcode")
    for x, y in product((lo, hi), repeat=2):
        require(all(MIN <= v <= MAX for v in (-x, x+y, x-y, x*y)), "eval widened arithmetic")
    # X=|x|, Y=|y|. A nonzero divisor gives |q|<=X by
    # X=|q|*Y+|r|. If Y>=2 then 2*|q|<=X. When Y=1,
    # division is x or -x and -MIN has already been excluded.
    entails((*interval(Y, 1, -lo), ZERO-N, N+ONE-Y), interval(N, 0, hi), "eval remainder")
    entails((*interval(X, 0, -lo), ZERO-N, N.times(2)-X), interval(N, 0, hi), "eval quotient")
    entails(interval(X, lo+1, hi), interval(ZERO-X, lo, hi), "eval negative unit divisor")
    guard = items[13]
    require(isinstance(guard, c.If) and guard.iffalse is None, "eval narrowing guard")
    for z in (lo-1, lo, 0, hi, hi+1):
        require(predicate(guard.cond, {"INT32_MIN": lo, "INT32_MAX": hi, "z": z}) ==
                (not lo <= z <= hi), "eval i32 result range")
    block([guard.iftrue, items[14]], """
        {fail(e->line,"overflow","i32 %s",operator_name(e->op));}
        return (int32_t)z;
    """, "eval checked conversion")
    return checked


def prove_resolver(ast):
    """Check identity, exact dependency sets and dependency-first permutations."""
    program_layout(ast)
    prove_same(ast)
    limits = {"MAX_FN": 64, "MAX_ARGS": ARGS, "MAX_VARS": 32}
    check_limits(ast, limits)
    declarations(ast, pattern("""
        extern Fn funcs[MAX_FN]; extern int nfunc;
        extern Intent intents[MAX_FN]; extern int nintent;
        static int scheduled;
        static void visit(Fn *, int); static void order_fn(Fn *);
        const char *operator_name(int op);
    """))
    check_owners(ast, {"scheduled": {"order_fn"}, "schedule": {"order_fn"},
                       "saw_result": {"bind_expr", "resolve"}})
    declarations(ast, pattern("extern Fn *schedule[MAX_FN]; Fn *schedule[MAX_FN];"))
    refs = "finite acyclic list of initialized Ref cells with stable links and readable NUL-terminated names"
    body, checked = proof_bodies(ast, {
        "resolve": [*PARSED, "first resolution, null spec/impl links, zero states, order counts and used flags"],
        "bind_expr": [*BIND, "current tree, null node for PRE/POST or active owner for BODY"],
        "visit": [*BIND, "valid function and node index in [0,count)"],
        "order_fn": [*PARSED, "linked program with exact bound calls, valid current function",
                     "scheduled prefix contains exactly completed functions, active path, others unseen"],
        "find_fn": ["0 <= nfunc <= 64 and stable funcs prefix with readable NUL-terminated names and query"],
        "require_edge": [refs, "writable used flags independent of names, readable terminated query and owner", FAIL],
        "exact": [refs, "readable NUL-terminated owner", FAIL],
        "slot_name": ["valid Fn and spec, 0 <= argc <= 8, 1 <= count <= 32, 0 <= i < argc + count, initialized names"],
    })

    # The only early return selects the current index on equality. On
    # continuation [0,i] has no hit, including when later names repeat.
    items = body("find_fn", "Fn *", "const char *name")
    require(len(items) == 2, "function lookup structure")
    block([loop(items[0], "i", "nfunc"), items[1]], """
        if (same(name,funcs[i].id.name)) return &funcs[i];
        return NULL;
    """, "function lookup")

    # Induction invariant 0 <= i <= nfunc. The increment remains within
    # the table's one-past index, and a failed guard exhausts the prefix.
    invariant = interval(N, 0, limits["MAX_FN"]) + (ZERO - X, X - N)
    for active, facts in compare(items[0].cond, invariant, {"i": X, "nfunc": N}):
        if active:
            entails(facts, [X + ONE - N, *interval(X, 0, limits["MAX_FN"] - 1)], "function slot")
        else:
            entails(facts, [N - X], "function lookup exhausted")

    # A null cursor checks no field. Otherwise the only continuation
    # follows one next link without mutating anything. Induct on the
    # remaining suffix, with a diagnostic or return as terminal actions.
    def scan(items, mark):
        require(len(items) == (2 if mark else 1) and isinstance(items[0], c.For), "dependency loop")
        walk = items[0]
        header = pattern("void scan(void){for(Ref *r=list;r;r=r->next);}")[0].body.block_items[0]
        require(all(shape(getattr(walk, k)) == shape(getattr(header, k)) for k in ("init", "cond", "next")),
                "dependency cursor")
        branch = walk.stmt
        require(isinstance(branch, c.If) and branch.iffalse is None, "dependency decision")
        atom = operand("same(id.name,r->id.name)" if mark else "r->used")
        condition = branch.cond
        inverted = False
        while isinstance(condition, c.UnaryOp) and condition.op == "!":
            inverted = not inverted
            condition = condition.expr
        require(shape(condition) == atom and inverted != mark, "dependency match or unused flag")
        if mark:
            block([branch.iftrue, items[1]], """
                { r->used = true; return; }
                fail(id.line,"missing-dependency","%s needs '%s'",owner,id.name);
            """, "first dependency mark and missing name")
        else:
            block([branch.iftrue], """
                fail(r->id.line,"unused-dependency","%s does not use '%s'",owner,r->id.name);
            """, "first unused dependency")

    scan(body("require_edge", "void", "Ref *list, Id id, const char *owner"), True)
    scan(body("exact", "void", "Ref *list, const char *owner"), False)

    # Caller supplies i < argc + count. In the node branch this gives
    # i-argc < count. Check the full physical bounds even for count=32.
    items = body("slot_name", "const char *", "Fn *f, int i")
    require(len(items) == 2 and isinstance(items[1], c.Return) and isinstance(items[1].expr, c.TernaryOp),
            "slot lookup structure")
    block(items[:1], "int a=f->spec->argc;", "slot argument count")
    select = items[1].expr
    require(shape(select.iftrue) == operand("f->spec->params[i].id.name")
            and shape(select.iffalse) == operand("f->nodes[i-a].id.name"), "slot name sources")
    bounds = interval(Y, 0, ARGS) + interval(N, 1, limits["MAX_VARS"]) + (ZERO - X, X - Y - N + ONE)
    for param, facts in compare(select.cond, bounds, {"i": X, "a": Y}):
        if param:
            entails(facts, [X - Y + ONE, *interval(X, 0, ARGS - 1)], "parameter slot")
        else:
            entails(facts, [X - Y - N + ONE, *interval(X - Y, 0, limits["MAX_VARS"] - 1)], "node slot")
    bind_rules(ast, body)
    ordering_rules(body)
    link_rules(body)
    return checked


def token_rules(ast, body):
    """Check one-token consumption, decimal narrowing and inclusive ranges."""
    prove_same(ast)
    declarations(ast, rules("""
        typedef int int32_t;
        typedef struct { int32_t lo, hi; } Range;
        static char token[66];
        static int line=1;
    """)[1:])

    def guard(node, effect):
        require(isinstance(node, c.If) and node.iffalse is None, "reference parser guard")
        block([node.iftrue], effect, "parser effect")
        return node.cond

    # The probe can consume input. Require one evaluation, on both the
    # match and mismatch paths, before any further side effect.
    def unless(node, probe, effect):
        test = guard(node, effect)
        inverted = False
        while isinstance(test, c.UnaryOp) and test.op == "!":
            test, inverted = test.expr, not inverted
        require(inverted and shape(test) == operand(probe), "reference token probe")

    take = body("take", "bool", "const char *s")
    require(len(take) == 3, "take length")
    unless(take[0], "same(token,s)", "return false;")
    block(take[1:], "next(); return true;", "advance on match")
    need = body("need", "void", "const char *s")
    require(len(need) == 1, "need length")
    unless(need[0], "take(s)", """fail(line,"syntax","expected '%s', got '%s'",s,token);""")
    block(body("field", "void", "const char *key"), 'need(key); need(":");', "graph field")

    number = body("number", "int32_t", "bool negative")
    require(len(number) == 7, "decimal length")
    unless(number[0], "isdigit((unsigned char)*token)", 'fail(line,"syntax","expected integer");')
    # A successful digit test establishes a nonempty terminated token,
    # so byte 1 is either the next digit or its NUL. Allow bare zero
    # only without a sign in a graph. Source accepts both spellings.
    spelling = guard(number[1], 'fail(line,"range","invalid graph integer");')
    atoms = [operand(term) for term in ("graph_mode", "*token=='0'", "negative", "token[1]")]
    def reads(expr, values):
        if shape(expr) in values:
            return values[shape(expr)]
        require(isinstance(expr, c.BinaryOp) and expr.op in ("&&", "||"), "graph integer operands")
        left, right = reads(expr.left, values), reads(expr.right, values)
        return (left and right) if expr.op == "&&" else (left or right)

    for bits in product((False, True), repeat=4):
        graph, zero, negative, more = bits
        require(reads(spelling, dict(zip(atoms, bits))) == (graph and zero and (negative or more)),
                "graph integer spelling")
    block(number[2:4], """
        long long v=strtoll(token,NULL,10);
        if (negative) v=-v;
    """, "decimal magnitude and sign")
    outside = guard(number[4], 'fail(line,"range","literal outside i32");')
    # For a decimal magnitude strtoll returns min(magnitude, LLONG_MAX).
    # Its negation fits. Even a saturated value is outside i32 for both
    # signs. Only order predicates on v and the endpoints are permitted.
    low, high = -(1 << 31), (1 << 31) - 1
    for v in (low - 1, low, 0, high, high + 1):
        values = {"v": v, "INT32_MIN": low, "INT32_MAX": high}
        require(predicate(outside, values) == (v < low or v > high), "decimal narrowing")
    block(number[5:], "next(); return (int32_t)v;", "advance after range check")

    for name, opening, separator, closing in (("bounds", "", "..", ""),
                                               ("graph_range", 'need("[");', ",", 'need("]");')):
        items = body(name, "Range", "void")
        require(len(items) == (6 if name == "bounds" else 8), "range length")
        block(items[:-2], f"""
            Range r;
            {opening}
            r.lo=number(take("-"));
            need("{separator}");
            r.hi=number(take("-"));
            {closing}
        """, "ordered range endpoints")
        empty = guard(items[-2], 'fail(line,"range","empty range");')
        for order in (-1, 0, 1):
            require(predicate(empty, {"r.lo": order, "r.hi": 0}) == (order > 0), "inclusive range")
        block(items[-1:], "return r;", "checked range")


def next_rules(ast, body):
    """A successful scan returns one terminated token, empty only at EOF."""
    from prove_runtime import LEN, START, POS, LAST

    capacity = 1 << 18
    declarations(ast, pattern(f"""
        static char source[{capacity + 1}];
        static char *p=source;
        static bool graph_mode;
    """))
    # The file path rejects embedded NUL. A direct parse_text call need
    # only supply a first NUL at or before n. A BOM skips three nonzeros.
    prefix = body("parse_text", "void", "const char *data,size_t n", external=True)
    block(body("parse", "void", "FILE *file", external=True), """
        size_t n=fread(source,1,sizeof source,file);
        if (ferror(file) || n==sizeof source || memchr(source,0,n))
            fail(1,"input","expected text up to 256 KiB without NUL");
        parse_text(source,n);
    """, "file read bound")
    block(prefix[:6], r"""
        if (n>=sizeof source) fail(1,"limit","source");
        if (data!=source) memcpy(source,data,n);
        source[n]=0;
        if (n>=3 && memcmp(source,"\xef\xbb\xbf",3)==0) p+=3;
        graph_mode=p[strspn(p," \t\r\n")]=='{';
        next();
    """, "first token initialization")
    # fread initializes exactly N bytes. On the nonfull path memchr
    # examines only the initialized prefix. parse_text also checks the
    # bound for direct input before writing the terminator.
    read = interval(N, 0, capacity + 1)
    data = read + (N + ONE - ONE.times(capacity + 1),)
    entails(data, (*interval(N, 0, capacity), N + ONE - ONE.times(capacity + 1)), "source terminator")
    entails(data + (ONE.times(3) - N,), (ONE.times(2) + ONE - N, ONE.times(3) - ONE.times(capacity)),
            "BOM span and cursor")

    # After the optional BOM, strspn counts only nonzero whitespace
    # before the first NUL. The probe may be at that NUL, even when
    # the whole input is whitespace. next still sees and counts each LF.
    for skip in (ZERO, ONE.times(3)):
        spaces = (*interval(LEN, 0, capacity), skip-LEN, ZERO-POS, skip+POS-LEN)
        entails(spaces, (*interval(skip+POS, 0, capacity), POS-LEN), "document mode lookahead")

    document_rules(prefix[6:])

    items = body("next", "void", "void")
    require(len(items) == 7, "reference next structure")
    skip, begin, branch, length, limit, copy, terminate = items
    require(isinstance(skip, c.For) and skip.init is skip.cond is skip.next is None
            and isinstance(skip.stmt, c.Compound), "reference trivia loop")
    block(skip.stmt.block_items or [], r"""
        while (*p==' ' || *p=='\t' || *p=='\r' || *p=='\n') if (*p++=='\n') line++;
        if (graph_mode || *p!='/' || p[1]!='/') break;
        while (*p && *p!='\n') p++;
    """, "line counting and guarded lookahead")
    block([begin], "char *start=p;", "token start after trivia")
    # POS is the offset before any probe, LAST is the line counter. A
    # slash before p[1], a space and a comment byte must all be nonzero.
    # A comment advances at least through its first slash. Only whitespace
    # consumes LF, exactly once. The same step applies to each token byte.
    head = (*interval(LEN, 0, capacity), ZERO - POS, POS - LEN, ONE - LAST, LAST - POS - ONE)
    entails(head, (*interval(POS, 0, capacity), *interval(LAST, 1, capacity + 1)), "next probe")
    step = head + (POS + ONE - LEN,)
    entails(step, (*interval(POS + ONE, 0, capacity), POS + ONE - LEN,
                   LAST + ONE - (POS + ONE) - ONE, LAST + ONE - ONE.times(capacity + 1),
                   LEN - (POS + ONE) + ONE - (LEN - POS)), "next lookahead and progress")

    # Each entry test establishes that its first increment consumes a
    # nonzero byte. The remaining tests use short circuiting or ctype
    # predicates false at zero. Neither quote delimiter is part of the payload.
    def arm(test, code):
        nonlocal branch
        require(isinstance(branch, c.If) and shape(branch.cond) == operand(test)
                and isinstance(branch.iftrue, c.Compound), "reference token class")
        block(branch.iftrue.block_items or [], code, "token step " + test)
        branch = branch.iffalse

    arm("""graph_mode && *p=='"'""", r"""
        p++;
        while (*p && *p!='"') {
            if (*p=='\\' || (unsigned char)*p<32) fail(line,"graph","expected unescaped ASCII");
            p++;
        }
        if (!*p) fail(line,"graph","unterminated string");
        p++;
    """)
    arm("isalpha((unsigned char)*p) || *p=='_'",
        "do { p++; } while (isalnum((unsigned char)*p) || *p=='_');")
    arm("isdigit((unsigned char)*p)", "do { p++; } while (isdigit((unsigned char)*p));")
    arm("*p", """
        char c=*p++;
        if (graph_mode && c=='-' && !isdigit((unsigned char)*p)) fail(line,"syntax","graph punctuation");
        if ((strchr("=!<>",c) && *p=='=') || (c=='-' && *p=='>')
            || (strchr(".&|",c) && *p==c)) p++;
        if (!strchr("(){}[],:;.+-*/%!?=<>&|",c)) fail(line,"syntax","invalid character");
    """)
    require(branch is None, "reference EOF does not advance")
    block([length], "size_t n=(size_t)(p-start);", "token pointer difference")
    require(isinstance(limit, c.If) and limit.iffalse is None, "reference token limit")
    block([limit.iftrue], 'fail(line,"limit","token exceeds 63 bytes");', "token length failure")
    # Both operands are size_t. Check all order classes, allowing a
    # reversed comparison. The only successful leading quote is a pair.
    threshold = """63+2*(size_t)(*start=='"')"""
    for order in (-1, 0, 1):
        require(predicate(limit.cond, {"n": order, threshold: 0}) == (order > 0), "next token limit")
    block([copy, terminate], "memcpy(token,start,n); token[n]=0;", "token copy and terminator")
    n = POS - START
    span = head + (ZERO - START, START - POS)
    entails(span, (*interval(n, 0, capacity), START + n - LEN), "next pointer difference and copy span")
    for quotes in (0, 2):
        accepted = span + (ONE.times(quotes) - n, n - ONE.times(63 + quotes))
        entails(accepted, (*interval(n - ONE.times(quotes), 0, 63), *interval(n, 0, 65)),
                "next payload and termination index")


def name_rules(ast, body, full):
    """Prove append-only names and ordered, duplicate-free dependency lists."""
    declarations(ast, rules("""
        typedef int bool;
        typedef struct { const char *name; int line; } Id;
        typedef struct Ref { Id id; struct Ref *next; bool used; } Ref;
        static char words[262145];
        static int used, nr;
        static Ref refs[MAX_EXPR];
    """)[1:])
    items = body("ident", "Id", "void")
    require(len(items) == 9 and isinstance(items[0], c.If) and items[0].iffalse is None
            and shape(items[0].cond) == operand("graph_mode")
            and isinstance(items[0].iftrue, c.Compound) and items[0].iftrue.block_items,
            "reference identifier mode")
    quoted = items[0].iftrue.block_items
    block(quoted, """
        if (*token!='"') fail(line,"graph","expected quoted name");
        size_t len=strlen(token)-2;
        memmove(token,token+1,len);
        token[len]=0;
        for (size_t i=0;i<len;i++) if (!isalnum((unsigned char)token[i]) && token[i]!='_')
            fail(line,"graph","invalid identifier");
    """, "quoted identifier and byte validation")
    # next supplies both quotes. For N bytes excluding NUL, the moved
    # source [1,N-1) omits both, even for "". Its destination ends at
    # len, where the new NUL is written. Overlap requires memmove.
    length = N - ONE.times(2)
    pair = interval(N, 2, 65)
    entails(pair, (*interval(length, 0, 63), *interval(ONE + length, 1, 65)), "identifier unquote")
    walk = pair + (ZERO - X, X + ONE - length)
    entails(walk, (*interval(X, 0, 62), X + ONE - length, X + ONE - N), "identifier byte and successor")
    block(items[1:3], """
        if (!isalpha((unsigned char)*token) && *token!='_')
            fail(line,"syntax","expected identifier, got '%s'",token);
        int n=(int)strlen(token)+1;
    """, "identifier initial and NUL size")
    # Both paths now have 1..63 bytes. The guard sum itself must fit
    # before applying its upper bound. Equality consumes the final byte.
    cap = 262145
    size, end = N + ONE, X + N + ONE
    pool = interval(X, 0, cap) + interval(N, 1, 63)
    entails(pool, (*interval(size, 2, 64), *interval(end, 2, (1 << 31) - 1)), "identifier sum")
    guard = items[3]
    require(isinstance(guard, c.If) and guard.iffalse is None, "reference identifier capacity")
    block([guard.iftrue], 'fail(line,"limit","identifier pool exhausted");', "identifier capacity error")
    for order in (-1, 0, 1):
        require(predicate(guard.cond, {"used+n": order, "(int)sizeof words": 0}) == (order > 0),
                "reference identifier capacity guard")
    copied = pool + (end - ONE.times(cap),)
    entails(copied, (*interval(X, 0, cap - 1), *interval(end - ONE, 0, cap - 1),
                     X + ONE - end), "identifier destination and progress")
    block(items[4:], """
        Id id={words+used,line};
        memcpy(words+used,token,n);
        used+=n;
        next();
        return id;
    """, "identifier full copy and publication")

    items = body("list", "Ref *", "void")
    require(len(items) == 7 and isinstance(items[4], c.DoWhile) and isinstance(items[4].stmt, c.Compound)
            and shape(items[4].cond) == operand('take(",")'), "reference dependency repetition")
    block(items[:4], """
        Ref *head=NULL, **tail=&head;
        need("[");
        if (take("]")) return NULL;
    """, "dependency empty prefix")
    step = items[4].stmt.block_items
    require(step and len(step) == 6, "reference dependency step")
    full(step[0], "nr", "MAX_EXPR", "line", "too many dependencies")
    block(step[1:], """
        Ref *r=&refs[nr++];
        r->id=ident();
        for (Ref *q=head;q;q=q->next)
            if (same(q->id.name,r->id.name)) fail(r->id.line,"duplicate","%s",r->id.name);
        *tail=r;
        tail=&r->next;
    """, "duplicate scan and ordered tail append")
    block(items[5:], 'need("]"); return head;', "dependency termination")
    # At entry X=nr and [Y,X) is this list in input order. Its terminal
    # null slot is head if empty, else refs[X-1].next. Only list uses nr,
    # so ident cannot allocate a Ref. Static initialization gives the
    # fresh row a null successor and a false used flag.
    live = interval(X, 0, POOL - 1) + (ZERO - Y, Y - X)
    entails(live, interval(X + ONE, 1, POOL), "dependency allocation")
    entails(live + (Y + ONE - X,), interval(X - ONE, 0, POOL - 1), "dependency previous tail")
    # The q scan visits [Y,X) before linking r. Every continuation has
    # excluded one more equal name by prove_same. The remaining suffix
    # loses one row, and appending X preserves order without a back edge.
    cursor = live + (Y - N, N + ONE - X)
    entails(cursor, (*interval(N, 0, POOL - 2), N + ONE - X,
                     *interval(X - N - ONE, 0, POOL - 1)), "dependency prefix and successor")


def operator_rules(ast, body):
    """The first matching row supplies the spelling. Only the sentinel falls through."""
    # expression_layout fixes the distinct codes starting at 256. Subtraction
    # and negation share text, never the key that drives this lookup.
    table = rules("""
        typedef struct { const char *text; int op, prec; } Operator;
        static const Operator ops[]={
            {"||",OR,2},{"&&",AND,3},{"==",EQ,4},{"!=",NE,4},
            {"<",'<',5},{">",'>',5},{"<=",LE,5},{">=",GE,5},
            {"+",'+',6},{"-",'-',6},{"*",'*',7},{"/",'/',7},{"%",'%',7},
            {"!",'!',0},{"-",NEG,0},{"?:",SELECT,0},{NULL,0,0}
        };
    """)
    declarations(ast, table)
    items = body("operator_name", "const char *", "int op", external=True)
    require(len(items) == 2 and isinstance(items[0], c.For), "reference operator lookup")
    loop = items[0]
    header = pattern("void lookup(void){for(const Operator *o=ops;o->text;o++);}")[0].body.block_items[0]
    require(all(shape(getattr(loop, key)) == shape(getattr(header, key)) for key in ("init", "cond", "next"))
            and isinstance(loop.stmt, c.If) and loop.stmt.iffalse is None, "reference operator scan")
    block([loop.stmt.iftrue, items[1]], 'return o->text; return "?";', "operator spelling")
    # Only comparisons of the two signed keys are admitted. A miss advances
    # by one row, so the first null text stops the loop inside the table.
    for sign in (-1, 0, 1):
        require(predicate(loop.stmt.cond, {"o->op": sign, "op": 0}) == (sign == 0),
                "reference operator match")


def expression_operators(ast, capacity):
    """Read the checked operator table in lookup order, including duplicate '-'."""
    rows = next(d.init.exprs for d in ast.ext if isinstance(d, c.Decl) and d.name == "ops")
    stop = len(rows)-1
    require(shape(rows[stop].exprs[0]) == operand("NULL") and decimal(rows[stop].exprs[2]) == 0,
            "expression sentinel")
    # Only a nonnull spelling can advance either cursor. A failed match
    # decreases stop-i by one. The last miss still leaves *o in the array.
    entails(interval(X, 0, stop-1), interval(X+ONE, 1, stop), "expression operator cursor")
    first = {}
    for row in rows[:stop]:
        text, code, prec = row.exprs
        # operator_rules pins unescaped ASCII literals. Both surrounding
        # quotes and the NUL must fit, so no truncated prefix can match.
        name = text.value[1:-1]
        require(len(name)+3 <= capacity, "quoted operator capacity")
        first.setdefault(name, (shape(code), decimal(prec)))
    require(first["-"] == (operand("'-'"), 6) and
            {p for _, p in first.values()} == {0, 2, 3, 4, 5, 6, 7}, "expression priorities")
    return first


def graph_arity(items, first):
    """Only unary minus retags an operator. CALL has its own 0..MAX_ARGS loop."""
    hyphen, width, reject, result = items
    require(all(isinstance(s, c.If) and s.iffalse is None for s in (hyphen, reject)), "graph arity guards")
    block([hyphen.iftrue, reject.iftrue, result],
          """e->op=NEG; fail(at,"arity","%s",o->text); return e;""", "graph operator finish")
    truth_rule(hyphen.cond, [("e->op", "'-'"), ("e->count", "1")], lambda minus, one: minus and one,
               "graph unary minus")
    require(isinstance(width, c.Decl) and isinstance(width.init, c.TernaryOp)
            and isinstance(width.init.iffalse, c.TernaryOp), "graph width selection")
    block([c.Decl(width.name, width.quals, width.align, width.storage, width.funcspec,
                  width.type, None, width.bitsize)], "int arity;", "graph signed width")
    unary, other = width.init, width.init.iffalse
    truth_rule(unary.cond, [("e->op", "NEG"), ("e->op", "'!'")], lambda neg, inv: neg or inv,
               "graph unary class")
    truth_rule(other.cond, [("e->op", "SELECT")], lambda select: select, "graph select class")
    # On the finite post-append domain compare the actual rejection
    # predicate with the grammar for every reachable spelling and count.
    for text, (code, _) in first.items():
        for n in range(ARGS+1):
            op = operand("NEG") if code == operand("'-'") and n == 1 else code
            required = decimal(unary.iftrue if op in (operand("NEG"), operand("'!'")) else
                               other.iftrue if op == operand("SELECT") else other.iffalse)
            expected = 3 if text == "?:" else 1 if text == "!" or text == "-" and n == 1 else 2
            require(predicate(reject.cond, {"arity": required, "e->count": n}) == (n != expected),
                    "graph operator arity")


def expression_rules(ast, body):
    """On success consume one expression and return its fresh, ordered, bounded tree."""
    source = body("expression", "Expr *", "int min, int depth")
    graph = body("graph_expr", "Expr *", "int depth")
    require(len(source) == 7 and len(graph) == 15, "reference expression structure")
    # All recursive calls below pass depth+1. The first excess frame
    # terminates before allocation. Parentheses spend depth, not nodes.
    for (guard, at), bound, limit in ((source[:2], "2*MAX_DEPTH", 2*HEIGHT),
                                      (graph[:2], "MAX_DEPTH", HEIGHT)):
        require(isinstance(guard, c.If) and guard.iffalse is None, "expression depth guard")
        block([guard.iftrue, at], 'fail(line,"limit","expression nesting"); int at=line;', "expression entry")
        for order in (-1, 0, 1):
            require(predicate(guard.cond, {"depth": order, bound: 0}) == (order > 0),
                    "expression nesting")
        entails(interval(X, 0, limit), interval(X+ONE, 1, limit+1), "expression descent")
    # make starts with no children. Each successful append claims one
    # fresh child, leaves count <= 8 and raises the parent's height to
    # max(previous, child+1). The ninth child may be parsed but not stored.
    entails(interval(X, 0, ARGS-1) + interval(Y, 1, HEIGHT-1),
            (*interval(X+ONE, 1, ARGS), *interval(Y+ONE, 2, HEIGHT)), "expression append induction")
    # In either argument loop and the infix loop a successful iteration
    # consumes a delimiter or operator, then a child with Y >= 1 tokens.
    # X counts remaining tokens including lookahead but excluding EOF.
    rest = X-ONE-Y
    entails(interval(X, 1, 1 << 18) + (ONE-Y, ZERO-rest),
            (*interval(rest, 0, 1 << 18), rest-X+ONE), "expression loop progress")

    # Each successful primary consumes a token. The minus probe precedes
    # number(true), so INT32_MIN need never be represented as a positive i32.
    block(source[2:3], "Expr *lhs;", "source expression root")
    branch = source[3]
    digit = "isdigit((unsigned char)*token)"
    for test, action in (
        ('take("(")', 'lhs=expression(1,depth+1); need(")");'),
        ('take("!")', "lhs=make('!',at); append(lhs,expression(8,depth+1));"),
        ('take("-")', f"""if ({digit}) {{ lhs=make(NUM,at); lhs->value=number(true); }}
                          else {{ lhs=make(NEG,at); append(lhs,expression(8,depth+1)); }}"""),
        (digit, "lhs=make(NUM,at); lhs->value=number(false);"),
    ):
        require(isinstance(branch, c.If) and shape(branch.cond) == operand(test)
                and isinstance(branch.iftrue, c.Compound), "source primary probe")
        block(branch.iftrue.block_items or [], action, "source primary")
        branch = branch.iffalse
    block([branch], """{
        lhs=make(VAR,at); lhs->id=ident();
        if (take("(")) { lhs->op=CALL;
            if (!take(")")) { do { append(lhs,expression(1,depth+1)); } while (take(",")); need(")"); }
        }
    }""", "source variable or call")

    # Graph leaves, call tag and operators are disjoint. Each additional
    # operand consumes its comma and recursively yields a disjoint tree.
    block(graph[2:5], r"""
        if (*token=='"') { Expr *e=make(VAR,at); e->id=ident(); return e; }
        if (!take("[")) { Expr *e=make(NUM,at); e->value=number(take("-")); return e; }
        if (take("\"call\"")) {
            Expr *e=make(CALL,at); need(","); e->id=ident();
            while (take(",")) append(e,graph_expr(depth+1));
            need("]"); return e;
        }
    """, "graph leaves and call")
    scan = graph[6]
    require(isinstance(scan, c.For) and isinstance(scan.stmt, c.Compound)
            and scan.stmt.block_items and isinstance(scan.stmt.block_items[0], c.Decl)
            and isinstance(scan.stmt.block_items[0].type, c.ArrayDecl), "graph key storage")
    capacity = decimal(scan.stmt.block_items[0].type.dim)
    first = expression_operators(ast, capacity)
    block(graph[5:8], r"""
        const Operator *o=ops;
        for (;o->text;o++) {
            char key[%d]; snprintf(key,sizeof key,"\"%%s\"",o->text);
            if (take(key)) break;
        }
        if (!o->text) fail(at,"graph","expected operator");
    """ % capacity, "graph operator scan")
    block(graph[8:11], """Expr *e=make(o->op,at);
        while (take(",")) append(e,graph_expr(depth+1)); need("]");""", "graph operands")
    graph_arity(graph[11:], first)

    # The consumed left tree precedes the fresh binary root. Its right
    # tree is allocated after that root. No parser step rewrites a child.
    loop = source[4]
    require(isinstance(loop, c.For) and loop.init is loop.cond is loop.next is None
            and isinstance(loop.stmt, c.Compound) and len(loop.stmt.block_items or []) == 8,
            "source operator loop")
    items = loop.stmt.block_items
    block(items[:2], """const Operator *o=ops; while (o->text && !same(o->text,token)) o++;""",
          "source operator scan")
    stop = items[2]
    require(isinstance(stop, c.If) and stop.iffalse is None and isinstance(stop.iftrue, c.Break),
            "source operator stop")
    # min in 1..8 excludes every sentinel or prefix-only priority.
    # An accepted p consumes an operator. Precisely q > p can extend
    # the right child. Equal priority resumes at this loop (left fold).
    def stops(p, minimum):
        return predicate(stop.cond, {"o->prec": p, "min": minimum})

    priorities = {p for _, p in first.values()}
    for p, minimum in product(priorities, range(1, 9)):
        require(stops(p, minimum) == (p < minimum), "source binding threshold")
    block(items[3:], """Expr *e=make(o->op,line); next(); append(e,lhs);
          append(e,expression(o->prec+1,depth+1)); lhs=e;""", "source binary fold")
    entails(interval(X, 2, 7), interval(X+ONE, 3, 8), "source right threshold")
    for p, q in product(priorities - {0}, priorities):
        require(stops(q, p+1) == (q <= p), "source left association")
    # Only the weakest root consumes '?'. Both arms restart at 1, so
    # the third child can itself own a conditional (right association).
    block(source[5:], """
        if (min==1 && take("?")) {
            Expr *e=make(SELECT,at); append(e,lhs); append(e,expression(1,depth+1));
            need(":"); append(e,expression(1,depth+1)); lhs=e;
        }
        return lhs;
    """, "source conditional arms")


def declaration_rules(ast, body):
    """Prove fresh declaration prefixes and the ordered reads into each record."""
    limits = {"MAX_FN": 64, "MAX_ARGS": ARGS, "MAX_VARS": 32}
    check_limits(ast, limits)
    # Exact writes below preserve C static defaults on the untouched
    # suffixes, including argc/count, optional pre/split/cut, links,
    # ordering, visit states and path counts. A failed parse never resumes.
    tables = {
        "intents": ("Intent *s", "nintent", "MAX_FN", "intents"),
        "funcs": ("Fn *f", "nfunc", "MAX_FN", "functions"),
        "s->params": ("Param *a", "s->argc", "MAX_ARGS", "parameters"),
        "f->nodes": ("Node *n", "f->count", "MAX_VARS", "nodes"),
    }

    def claim(rows, table):
        decl, index, limit, what = tables[table]
        test = rows[0]
        require(isinstance(test, c.If) and test.iffalse is None, "reference " + what + " guard")
        block([test.iftrue], f'fail(line,"limit","too many {what}");', what + " diagnostic")
        # At entry the counter can equal capacity. The guard must stop
        # exactly then, before either the address or increment is evaluated.
        for order in (-1, 0):
            require(predicate(test.cond, {index: order, limit: 0}) == (order == 0),
                    "reference " + what + " capacity")
        block(rows[1:2], f"{decl}=&{table}[{index}++];", what + " cursor")
        cap = limits[limit]
        entails((*interval(X, 0, cap), X+ONE-ONE.times(cap)),
                (*interval(X, 0, cap-1), *interval(X+ONE, 1, cap)), what + " fresh slot")

    def fields(rows, *parts):
        # Each delimiter or named graph field advances the token cursor
        # once through its reader. A tuple transfers one reader result to
        # its destinations. No skipped, duplicated or extra writes.
        require(len(rows) == len(parts), "reference declaration field count")
        for stmt, part in zip(rows, parts):
            if isinstance(part, str):
                read = f'field("\\"{part[1:]}\\"")' if part.startswith("@") else f'need("{part}")'
            else:
                *targets, read = part
                remaining = {operand(name) for name in targets}
                for _ in targets:
                    require(isinstance(stmt, c.Assignment) and stmt.op == "=" and
                            shape(stmt.lvalue) in remaining, "reference declaration target " + targets[0])
                    remaining.remove(shape(stmt.lvalue))
                    stmt = stmt.rvalue
            require(shape(stmt) == operand(read), "reference declaration reader " + read)

    def optional(stmt, cond):
        require(isinstance(stmt, c.If) and stmt.iffalse is None and shape(stmt.cond) == operand(cond),
                "reference declaration choice " + cond)
        arm = stmt.iftrue
        return (arm.block_items or []) if isinstance(arm, c.Compound) else [arm]

    def sequence(stmt):
        require(isinstance(stmt, c.DoWhile) and shape(stmt.cond) == operand('take(",")') and
                isinstance(stmt.stmt, c.Compound) and stmt.stmt.block_items, "reference declaration list")
        return stmt.stmt.block_items

    def parameters(stmt, graph):
        # Empty leaves argc zero. Otherwise each comma requires one
        # additional checked append, with both fields filled before the next.
        end = "]" if graph else ")"
        rows = optional(stmt, f'!take("{end}")')
        require(len(rows) == 2, "reference parameter sequence")
        item = sequence(rows[0])
        claim(item, "s->params")
        name = ("a->id", "ident()")
        if graph:
            fields(item[2:], "[", name, ",", ("a->domain", "graph_range()"), "]")
        else:
            fields(item[2:], name, ":", ("a->domain", "bounds()"))
        fields(rows[1:], end)

    def split_fields(stmt, graph):
        name, cut = ("f->split", "ident()"), ("f->cut", 'number(take("-"))')
        if graph:
            fields(optional(stmt, 'take(",")'), "@split", "[", name, ",", cut, "]")
        else:
            fields(optional(stmt, 'take("proof")'), "{", "split", name, "at", cut, ";", "}")

    spec = body("spec", "void", "void")
    require(len(spec) == 16, "reference spec structure")
    claim(spec, "intents")
    fields(spec[2:4], ("s->id", "ident()"), "(")
    parameters(spec[4], False)
    uses = ("s->uses", "list()")
    fields(spec[5:11], "->", ("s->output", "bounds()"), "{", "uses", uses, ";")
    fields(optional(spec[11], 'take("requires")'), ("s->pre", "expression(1,0)"), ";")
    fields(spec[12:], "ensures", ("s->post", "expression(1,0)"), ";", "}")

    fn = body("function", "void", "void")
    require(len(fn) == 11, "reference function structure")
    claim(fn, "funcs")
    name, deps = ("f->id", "ident()"), ("n->deps", "list()")
    fields(fn[2:8], ("f->unverified", 'take("unverified")'), "fn", name,
           "implements", ("f->contract", "ident()"), "{")
    scan = fn[8]
    require(isinstance(scan, c.For) and scan.init is None and scan.cond is None and scan.next is None
            and isinstance(scan.stmt, c.Compound) and len(scan.stmt.block_items or []) == 9,
            "reference function nodes")
    item = scan.stmt.block_items
    claim(item, "f->nodes")
    # No earlier exit. The very same flag must synthesize the result
    # name before advancing and stop only after its dependencies and RHS.
    block(item[2:4], """
        bool last=same(token,"return");
        if(last){n->id=(Id){"result",line};next();}
        else {need("let");n->id=ident();}
    """, "function node identity")
    fields(item[4:8], deps, "=", ("n->expr", "expression(1,0)"), ";")
    block(item[8:], "if(last) break;", "function final result")
    split_fields(fn[9], False)
    fields(fn[10:], "}")

    graph = body("graph_function", "void", "void")
    require(len(graph) == 37, "reference graph function structure")
    claim(graph, "funcs")
    block(graph[2:3], "Intent *s=&intents[nintent++];", "graph intent cursor")
    # parse_text starts both cursors at zero and never mixes modes. Let X,Y
    # be the two old counts. Only X was checked. Y names the same fresh row
    # and the paired increments restore equality before any field reader.
    size = limits["MAX_FN"]
    pair = (*interval(X, 0, size), X-Y, Y-X, X+ONE-ONE.times(size))
    entails(pair, (*interval(Y, 0, size-1), *interval(Y+ONE, 1, size),
                   (X+ONE)-(Y+ONE), (Y+ONE)-(X+ONE)), "graph paired declaration")
    fields(graph[3:12], "{", "@fn", name, ",", "@intent", ("s->id", "f->contract", "ident()"),
           ",", "@unverified", ("f->unverified", 'take("true")'))
    fields(optional(graph[12], "!f->unverified"), "false")
    fields(graph[13:19], ",", "@uses", uses, ",", "@inputs", "[")
    parameters(graph[19], True)
    fields(graph[20:25], ",", "@output", ("s->output", "graph_range()"), ",", "@requires")
    fields(optional(graph[25], '!take("null")'), ("s->pre", "graph_expr(1)"))
    fields(graph[26:32], ",", "@ensures", ("s->post", "graph_expr(1)"), ",", "@nodes", "[")
    item = sequence(graph[32])
    claim(item, "f->nodes")
    fields(item[2:], "{", "@id", ("n->id", "ident()"), ",", "@depends", deps,
           ",", "@expr", ("n->expr", "graph_expr(1)"), "}")
    # Both loops execute at least once. A successful final claim leaves
    # exactly count initialized nodes. Earlier reserved names are checked
    # by resolve, not by these declaration readers.
    capacity = limits["MAX_VARS"]
    last = (*interval(X, 0, capacity-1), N-(X+ONE), (X+ONE)-N)
    entails(last, (*interval(N, 1, capacity), *interval(N-ONE, 0, capacity-1),
                   N-ONE-X, X-(N-ONE)), "declaration final slot")
    block(graph[33:34], """
        if(!same(f->nodes[f->count-1].id.name,"result")) fail(line,"graph","missing final result");
    """, "graph final result")
    fields(graph[34:35], "]")
    split_fields(graph[35], True)
    fields(graph[36:], "}")


def parser_layout(ast):
    """Check the parser-to-resolver handoff, including both declarations of shared tables."""
    program_layout(ast)
    declarations(ast, pattern("""
        void parse(FILE *file);
        void parse_text(const char *data,size_t n);
        static int ne;
        static Expr pool[MAX_EXPR];
        extern Fn funcs[MAX_FN]; extern Intent intents[MAX_FN];
        extern int nfunc, nintent;
        Fn funcs[MAX_FN]; Intent intents[MAX_FN];
        int nfunc, nintent;
    """))
    # The allocation proofs start with the static zero state. No other
    # top-level declaration or code may repurpose a counter or a table.
    check_owners(ast, {
        "ne": {"make"}, "pool": {"make"}, "used": {"ident"}, "words": {"ident"},
        "nr": {"list"}, "refs": {"list"}, "funcs": {"function", "graph_function"},
        "intents": {"spec", "graph_function"}, "nfunc": {"function", "graph_function"},
        "nintent": {"spec", "graph_function", "parse_text"}, "p": {"next", "parse_text"},
        "graph_mode": {"parse_text", "next", "ident", "number"},
    })


def document_rules(items):
    """Induct from the single first token through one complete grammar."""
    require(len(items) == 3, "document dispatch and final check")
    graph, source, missing = items
    require(isinstance(graph, c.If) and graph.iffalse is None and
            shape(graph.cond) == operand("graph_mode") and isinstance(graph.iftrue, c.Compound),
            "graph dispatch")
    rows = graph.iftrue.block_items or []
    require(len(rows) == 11, "graph envelope")
    # A leading source comment cannot be erased before deciding the grammar.
    block(rows[:6], r"""
        need("{"); field("\"version\""); need("1");
        need(","); field("\"functions\""); need("[");
    """, "version and functions envelope")
    step = rows[6]
    require(isinstance(step, c.DoWhile) and shape(step.cond) == operand('take(",")'),
            "nonempty graph traversal")
    block([step.stmt, *rows[7:9], rows[-1]], """
        {graph_function();}
        need("]"); need("}");
        return;
    """, "one graph row per delimiter and no source fallback")
    extra = rows[9]
    require(isinstance(source, c.While) and all(isinstance(test, c.If) and test.iffalse is None
            for test in (extra, missing)), "document termination tests")
    block([extra.iftrue, source.stmt, missing.iftrue], """
        fail(line,"graph","unexpected trailing data");
        {if(take("intent")) spec(); else function();}
        fail(1,"syntax","missing intent");
    """, "source declaration dispatch and document failures")

    # Only the token byte or the nonnegative intent count and zero
    # participate in these guards. Include both signs of plain char.
    def decision(node, atom, value):
        if shape(node) == operand(atom):
            return value != 0
        if isinstance(node, c.UnaryOp) and node.op == "!":
            return not decision(node.expr, atom, value)
        return predicate(node, {atom: value, "0": 0})

    for sign in (-1, 0, 1):
        for guard in (extra.cond, source.cond):
            require(decision(guard, "*token", sign) == (sign != 0), "document EOF")
    for sign in (0, 1):
        require(decision(missing.cond, "nintent", sign) == (sign == 0), "document needs an intent")

    # X=nfunc, Y=nintent start at zero. The graph path has no source
    # calls. Each successful graph_function advances both by one, so its
    # single fullness guard protects both writes on every iteration.
    limits = interval(X, 0, 64) + interval(Y, 0, 64)
    remaining = ONE.times(128) - X - Y
    for dx, dy in ((ONE, ONE), (ONE, ZERO), (ZERO, ONE)):
        if dx == dy:
            active = limits + (X-Y, Y-X, X+ONE-ONE.times(64))
            entails(active, (*interval(Y, 0, 63), X+dx-(Y+dy), Y+dy-(X+dx)), "paired graph prefixes")
        else:
            active = limits + ((X if dx == ONE else Y) + ONE - ONE.times(64),)
        # A source iteration increments only the chosen table. The
        # combined remaining capacity strictly decreases in either mode,
        # even if a malformed final token cannot advance past EOF.
        after = ONE.times(128) - (X+dx) - (Y+dy)
        entails(active, (*interval(X+dx, 0, 64), *interval(Y+dy, 0, 64),
                         ZERO-after, after+ONE-remaining), "bounded declaration progress")


def prove_parser(ast):
    parser_layout(ast)
    body, verified = proof_bodies(ast, PARSER)
    token_rules(ast, body)
    next_rules(ast, body)
    operator_rules(ast, body)

    def full(test, field, limit, line, message):
        require(isinstance(test, c.If) and test.iffalse is None, "reference limit guard")
        block([test.iftrue], f'fail({line},"limit","{message}");', message)
        # predicate permits only order tests on these two signed values
        # and boolean combinations. Below and equal cover the domain.
        for order in (-1, 0):
            require(predicate(test.cond, {field: order, limit: 0}) == (order == 0), message)

    name_rules(ast, body, full)
    make = body("make", "Expr *", "int op, int at")
    require(len(make) == 6, "make structure")
    full(make[0], "ne", "MAX_EXPR", "at", "too many expressions")
    # The old cursor is the index. Each success claims one fresh slot,
    # leaving count zero, and the next cursor never exceeds MAX_EXPR.
    block(make[1:], """
        Expr *e=&pool[ne++];
        e->op=op;
        e->line=at;
        e->depth=1;
        return e;
    """, "make allocation")

    append = body("append", "void", "Expr *e, Expr *arg")
    require(len(append) == 4, "append structure")
    full(append[0], "e->count", "MAX_ARGS", "e->line", "too many arguments")
    full(append[1], "arg->depth", "MAX_DEPTH", "e->line", "expression too deep")
    update = append[2]
    require(isinstance(update, c.If) and update.iffalse is None, "append height")
    block([update.iftrue, append[3]], """
        e->depth=arg->depth+1;
        e->child[e->count++]=arg;
    """, "append write")
    # The three orders partition all possible pairs of depths. A child's
    # successor fits because the full-height path already terminated.
    for order, relation in ((-1, (X - Y + ONE,)), (0, (X - Y, Y - X)), (1, (Y - X + ONE,))):
        path = interval(X, 1, HEIGHT - 1) + interval(Y, 1, HEIGHT) + relation
        grow = predicate(update.cond, {"arg->depth": order, "e->depth": 0})
        height = X + ONE if grow else Y
        entails(path, (*interval(height, 1, HEIGHT), X + ONE - height, Y - height), "append maximum")
    expression_rules(ast, body)
    declaration_rules(ast, body)
    require(verified.keys() == PARSER.keys(), "missing reference parser proof")
    return verified


def output_sequence(stmt):
    return stmt.block_items or [] if isinstance(stmt, c.Compound) else [stmt]


def output_branch(stmt, cond, both=False):
    require(isinstance(stmt, c.If) and shape(stmt.cond) == operand(cond)
            and (stmt.iffalse is not None) == both, "writer guard " + cond)
    return output_sequence(stmt.iftrue)


def output_rule(items, expected, label, fields, calls):
    """Compare a straight-line output stream. @key@ is a typed value or a checked subwriter."""
    import json
    import re

    helpers = [(operand(expr), key) for key, expr in calls.items()]
    stream = []
    for stmt in items if isinstance(items, (list, tuple)) else (items,):
        call = shape(stmt)
        sub = next((key for target, key in helpers if target == call), None)
        if sub is not None:
            stream.append("@" + sub + "@")
            continue
        require(isinstance(stmt, c.FuncCall) and isinstance(stmt.name, c.ID)
                and isinstance(stmt.args, c.ExprList) and stmt.args.exprs, label + " output call")
        name = stmt.name.name
        literal, *args = stmt.args.exprs
        # A literal cannot forge a substitution. Permit only the shared
        # C/JSON escapes used here. In particular reject NUL, hex, octal,
        # non-ASCII bytes and prefixed literals before decoding.
        require(isinstance(literal, c.Constant) and "@" not in literal.value, label + " literal")
        if name == "putchar":
            require(not args and literal.type == "char" and re.fullmatch(r"'[ -~]'", literal.value),
                    label + " punctuation")
            stream.append(literal.value[1])
            continue
        require(name in ("printf", "puts") and literal.type == "string"
                and literal.value.isascii() and literal.value.isprintable()
                and re.fullmatch(r'"(?:[^"\\]|\\["\\n])*"', literal.value), label + " string")
        text = json.loads(literal.value)
        if name == "puts":
            require(not args, label + " puts arity")
            stream.append(text + "\n")
            continue
        # A conversion must consume the next operand with the matching
        # promoted type. %% is literal and consumes no operand.
        while "%" in text:
            before, _, text = text.partition("%")
            stream.append(before)
            if text.startswith("%"):
                stream.append("%")
                text = text[1:]
                continue
            conv = re.match(r"ld|td|d|s", text)
            require(conv and args, label + " conversion")
            arg = shape(args.pop(0))
            key = next((key for key, expr in fields.get(conv[0], {}).items() if operand(expr) == arg), None)
            require(key is not None, label + " argument")
            stream.append("@" + key + "@")
            text = text[conv.end():]
        require(not args, label + " extra argument")
        stream.append(text)
    require("".join(stream) == expected, label + " stream")


WRITE_ENV = [
    "resolved stable records, 1..64 functions in funcs, schedule a callee-first permutation",
    "0..8 parameters, 1..32 nodes, ordered == count, order a dependency-first permutation ending in result",
    "initialized fields, ASCII identifiers, valid optional split, finite lists and well-typed expressions",
    "trees of height 1..64, valid arities, operator_name spelling, resolved slots and call targets, sufficient stack",
    "successful C11 output in the C locale, long covers i32, ptrdiff_t covers function indices",
]
WRITERS = {
    "graph": WRITE_ENV,
    "print_source": WRITE_ENV,
    "emit_c": [*WRITE_ENV, "entry belongs to the active funcs prefix",
               "generated execution assumes valid hosted argv, standard strtoll and successful output",
               "body calls satisfy contracts and reachable integer operations are defined and fit i32"],
}


def writer_rules(ast, body):
    """Prove the logical output of one scheduled row, then lift over its checked loops."""
    check_limits(ast, {"MAX_FN": 64, "MAX_ARGS": ARGS, "MAX_VARS": 32})
    fields = {
        "s": {"fn": "f->id.name", "intent": "s->id.name", "param": "a.id.name", "node": "n->id.name",
              "split": "f->split.name", "flag": 'f->unverified?"true":"false"',
              "skip": 'f->unverified?"unverified ":""', "note": 'f->unverified?" (unverified)":""',
              "between": 'i+1<nfunc?",":""', "comma": 'j?",":""',
              "sep": 'j?", ":""', "argsep": 'i?", ":""'},
        "ld": {"lo": "(long)a.domain.lo", "hi": "(long)a.domain.hi", "cut": "(long)f->cut",
               "min": "(long)s->output.lo", "max": "(long)s->output.hi",
               "floor": "(long)r.lo", "ceiling": "(long)r.hi"},
        "td": {"index": "f-funcs", "entry": "entry-funcs"},
        "d": {"var": "j", "local": "s->argc+idx", "result": "s->argc+f->count-1",
              "argc": "s->argc+1", "arg": "i", "argv": "i+1"},
    }
    calls = {
        "uses": "names(s->uses,true)", "deps": "names(n->deps,true)",
        "pre": "tree(s->pre)", "post": "tree(s->post)", "expr": "tree(n->expr)",
        "usesSrc": "names(s->uses,false)", "depsSrc": "names(n->deps,false)",
        "preSrc": "source_expr(s->pre,false)", "postSrc": "source_expr(s->post,false)",
        "exprSrc": "source_expr(n->expr,false)", "preC": "source_expr(s->pre,true)",
        "exprC": "source_expr(f->nodes[idx].expr,true)",
    }

    def emit(rows, expected, label):
        output_rule(rows, expected, "reference " + label, fields, calls)

    def choice(stmt, cond, yes, label, no=None):
        emit(output_branch(stmt, cond, no is not None), yes, label)
        if no is not None:
            emit(output_sequence(stmt.iffalse), no, label)

    def scheduled(stmt, index, size):
        rows = output_sequence(loop(stmt, index, "nfunc"))
        require(len(rows) == size, "reference scheduled record")
        block(rows[:2], f"Fn *f=schedule[{index}]; Intent *s=f->spec;", "scheduled function")
        return rows

    # Each loop visits [0,count) in order. Its successor fits int even
    # on the last iteration. Thus a prefix separator is absent just for
    # index zero and a suffix separator is absent just for the last row.
    for cap in (64, ARGS, 32):
        active = (*interval(X, 0, cap), ZERO-Y, Y+ONE-X)
        entails(active, (*interval(Y, 0, cap-1), *interval(Y+ONE, 1, cap)), "writer loop bounds")
        entails((*active, X-(Y+ONE)), (Y-(X-ONE), X-ONE-Y), "writer final row")

    graph = body("graph", "void", "void", external=True)
    source = body("print_source", "void", "void", external=True)
    require(len(graph) == 3 and len(source) == 1, "reference writer envelopes")
    emit(graph[0], '{"version":1,"functions":[\n', "graph header")
    emit(graph[2], "]}\n", "graph trailer")
    for wire, step in ((True, graph[1]), (False, source[0])):
        rows = scheduled(step, "i", 15)
        param = output_sequence(loop(rows[5 if wire else 3], "j", "s->argc"))
        node = output_sequence(loop(rows[11 if wire else 12], "j", "f->ordered"))
        block(param[:1], "Param a=s->params[j];", "writer parameter")
        block(node[:1], "Node *n=&f->nodes[f->order[j]];", "writer node")
        if wire:
            emit(rows[2:5], '{"fn":"@fn@","intent":"@intent@","unverified":@flag@,"uses":@uses@,"inputs":[',
                 "graph identity")
            emit(param[1:], '@comma@["@param@",[@lo@,@hi@]]', "graph input")
            emit(rows[6:11], '],"output":[@min@,@max@],"requires":@pre@,"ensures":@post@,"nodes":[',
                 "graph contract")
            emit(node[1:], '@comma@{"id":"@node@","depends":@deps@,"expr":@expr@}', "graph node")
            emit(rows[12], "]", "graph nodes")
            choice(rows[13], "f->split.name", ',"split":["@split@",@cut@]', "graph split")
            emit(rows[14], "}@between@\n", "graph record")
        else:
            emit(rows[2], "intent @intent@(", "source identity")
            emit(param[1:], "@sep@@param@: @lo@..@hi@", "source input")
            emit(rows[4:7], ") -> @min@..@max@ {\n    uses @usesSrc@;\n", "source output")
            choice(rows[7], "s->pre", "    requires @preSrc@;\n", "source precondition")
            emit(rows[8:12], "    ensures @postSrc@;\n}\n@skip@fn @fn@ implements @intent@ {\n",
                 "source implementation")
            require(len(node) >= 2, "reference source node")
            choice(node[1], "j+1==f->ordered", "    return ", "source result", "    let @node@ ")
            emit(node[2:], "@depsSrc@ = @exprSrc@;\n", "source node")
            choice(rows[13], "f->split.name", "    proof { split @split@ at @cut@; }\n", "source split")
            emit(rows[14], "}\n\n", "source record")

    # The pointer difference names the declaration, not its schedule
    # position. Similarly the initialized local is argc + order[j], so
    # the dependency permutation never changes the identity of a slot.
    frame = interval(X, 0, ARGS) + interval(Y, 1, 32)
    entails((*frame, ZERO-N, N+ONE-Y), (*interval(X+N, 0, ARGS+31), X-(X+N)), "C writer local")
    entails(frame, (*interval(X+Y-ONE, 0, ARGS+31), X-(X+Y-ONE)), "C writer result")
    entails((*frame, ZERO-N, N+ONE-X), (N+ONE-(X+Y-ONE),), "C result disjoint from formals")
    code = body("emit_c", "void", "Fn *entry", external=True)
    require(len(code) == 11, "reference C envelope")
    emit(code[0], "/* Generated by clc 0.2. Only main checks external inputs. */\n"
         "#include <stdio.h>\n#include <stdlib.h>\n#include <errno.h>\n\n", "C prelude")
    rows = scheduled(code[1], "k", 8)
    emit(rows[2], "/* @fn@ implements @intent@@note@ */\nstatic long long f@index@(", "C identity")
    choice(rows[3], "!s->argc", "void", "C empty signature")
    emit(loop(rows[4], "j", "s->argc"), "@sep@long long v@var@", "C parameter")
    emit(rows[5], ") {\n", "C body")
    node = output_sequence(loop(rows[6], "j", "f->ordered"))
    block(node[:1], "int idx=f->order[j];", "C local index")
    emit(node[1:], "    long long v@local@ = @exprC@;\n", "C definition")
    emit(rows[7], "    return v@result@;\n}\n\n", "C result")

    # After the arity check argc=X+1. Each i consumes exactly argv[i+1].
    # End, trailing bytes and conversion errors must be checked before
    # testing the precondition, even when the interval includes zero.
    args = interval(X, 0, ARGS)
    entails(args, interval(X+ONE, 1, ARGS+1), "C writer argc")
    entails((*args, ZERO-N, N+ONE-X), (*interval(N+ONE, 1, ARGS), N+ONE-X), "C writer argv")
    # X and Y are the printed signed endpoints. The emitted conversion
    # compares the long long value N before entering the user's function.
    i32 = (-(1 << 31), (1 << 31)-1)
    entails((*interval(X, *i32), *interval(Y, *i32), X-N, N-Y), interval(N, *i32), "C admitted input")
    block(code[2:3], "Intent *s=entry->spec;", "C entry intent")
    emit(code[3:5], "int main(int argc, char **argv) {\n    if (argc != @argc@) return 2;\n", "C main")
    choice(code[5], "s->argc", "    char *end;\n", "C input state", "    (void)argv;\n")
    arg = output_sequence(loop(code[6], "i", "s->argc"))
    block(arg[:1], "Range r=s->params[i].domain;", "C input domain")
    emit(arg[1:], "    errno = 0;\n    long long v@arg@ = strtoll(argv[@argv@], &end, 10);\n"
         "    if (errno || end == argv[@argv@] || *end || v@arg@ < @floor@LL || v@arg@ > @ceiling@LL) return 2;\n",
         "C input validation")
    choice(code[7], "s->pre", "    if (!@preC@) return 2;\n", "C precondition")
    emit(code[8], '    printf("%lld\\n", f@entry@(', "C entry")
    emit(loop(code[9], "i", "s->argc"), "@argsep@v@arg@", "C entry argument")
    emit(code[10], "));\n    return 0;\n}\n", "C completion")


def expression_writers(body):
    # Each step consumes exactly one name and emits the comma only
    # before a nonempty suffix. Identifiers need no JSON escaping.
    names = body("names", "void", "Ref *r, bool json")
    block(names, r"""putchar('[');
        for (;r;r=r->next) printf(json?"\"%s\"%s":"%s%s",r->id.name,r->next?",":"");
        putchar(']');""", "ordered name list")

    fields = {
        "s": {"name": "e->id.name", "op": "operator_name(e->op)",
              "infix": 'e->op==SELECT?"?":operator_name(e->op)'},
        "ld": {"value": "(long)e->value"}, "td": {"fn": "e->callee-funcs"}, "d": {"slot": "e->slot"},
    }
    calls = {i: f"source_expr(e->child[{i}],as_c)" for i in ("0", "1", "2", "i")}
    calls["edge"] = "tree(e->child[i])"

    def emit(items, stream):
        output_rule(items, stream, "expression", fields, calls)

    def leaf(stmt, cond):
        rows = output_branch(stmt, cond)
        require(len(rows) == 2, "writer leaf")
        block(rows[1:], "return;", "writer leaf exit")
        return rows[0]

    def modes(stmt, native, source):
        emit(output_branch(stmt, "as_c", True), native)
        emit(output_sequence(stmt.iffalse), source)

    def formats(stmt, native, source):
        # Inspect both argument lists without editing the original AST.
        require(isinstance(stmt, c.FuncCall) and shape(stmt.name) == operand("printf")
                and isinstance(stmt.args, c.ExprList) and len(stmt.args.exprs) == 2, "writer format pair")
        fmt, arg = stmt.args.exprs
        require(isinstance(fmt, c.TernaryOp) and shape(fmt.cond) == operand("as_c"), "writer format mode")
        for literal, expected in ((fmt.iftrue, native), (fmt.iffalse, source)):
            emit(c.FuncCall(stmt.name, c.ExprList([literal, arg])), expected)

    tree = body("tree", "void", "Expr *e")
    require(len(tree) == 6, "graph expression")
    emit(leaf(tree[0], "!e"), "null")
    emit(leaf(tree[1], "e->op==NUM"), "@value@")
    emit(leaf(tree[2], "e->op==VAR"), '"@name@"')
    emit(output_branch(tree[3], "e->op==CALL", True), '["call","@name@"')
    emit(output_sequence(tree[3].iffalse), '["@op@"')
    emit(output_sequence(loop(tree[4], "i", "e->count")), ",@edge@")
    emit(tree[5], "]")

    items = body("source_expr", "void", "Expr *e, bool as_c")
    require(len(items) == 8, "source expression")
    formats(leaf(items[0], "e->op==NUM"), "(@value@LL)", "@value@")
    modes(leaf(items[1], "e->op==VAR"), "v@slot@", "@name@")
    call = output_branch(items[2], "e->op==CALL")
    require(len(call) == 4, "writer call")
    modes(call[0], "f@fn@(", "@name@(")
    arg = output_sequence(loop(call[1], "i", "e->count"))
    require(len(arg) == 2, "writer argument")
    emit(output_branch(arg[0], "i"), ", ")
    emit(arg[1], "@i@")
    emit(call[2], ")")
    block(call[3:], "return;", "writer call exit")

    # Both loops recurse on [0,count). Non-call operators have exactly
    # 1, 2 or 3 children. Source -(1) must stay distinct from literal -1.
    entails((*interval(X, 0, ARGS), ZERO-Y, Y+ONE-X),
            (*interval(Y, 0, ARGS-1), *interval(Y+ONE, 1, ARGS)), "expression writer child")
    unary = output_branch(items[3], "e->count==1", True)
    require(len(unary) == 1, "unary prefix")
    formats(unary[0], "(@op@ ", "@op@(")
    emit(output_sequence(items[3].iffalse), "(")
    emit(items[4], "@0@")
    for guard, width, expected in ((items[5], 2, " @infix@ @1@"), (items[6], 3, " : @2@")):
        require(isinstance(guard, c.If) and guard.iffalse is None, "operator width guard")
        for count in (1, 2, 3):
            require(predicate(guard.cond, {"e->count": count, "1": 1, "2": 2, "3": 3})
                    == (count >= width), "operator child coverage")
        emit(output_sequence(guard.iftrue), expected)
    emit(items[7], ")")
    # One descent reduces tree height. Source adds at most two parser
    # calls per edge (operator and parentheses), starting at depth zero.
    entails(interval(X, 1, HEIGHT), interval((X-ONE).times(2), 0, 2*HEIGHT), "printed nesting")


def prove_emit(ast):
    program_layout(ast)
    declarations(ast, pattern("""
        extern Fn funcs[MAX_FN], *schedule[MAX_FN]; extern int nfunc;
        const char *operator_name(int op);
        void graph(void); void print_source(void); void emit_c(Fn *entry);
    """))
    assumptions = {
        "names": ["finite stable Ref list, terminated ASCII identifiers, successful standard output"],
        "tree": [*WRITE_ENV, "optional expression root"],
        "source_expr": [*WRITE_ENV, "non-null root, resolved slots and callees within funcs"],
        **WRITERS,
    }
    body, checked = proof_bodies(ast, assumptions)
    expression_writers(body)
    writer_rules(ast, body)
    require(checked.keys() == assumptions.keys(), "missing writer proof")
    return checked


CLI = {
    "usage": ["standard fputs on writable byte-oriented stderr, status independent of write success"],
    "main": [
        "hosted first invocation, argc nonnegative, stable terminated argv strings, 32-bit int, long covers i32",
        "standard NULL, INT32 limits, C locale strcmp and strtoll, errno, byte-oriented stdio and normal process cleanup",
        "parse consumes but does not close input, resolve and verify leave a stable linked program on success",
        "0..64 distinct named functions, complete schedule, initialized names, split, path counts and 0..8 parameters",
        "graph, print_source, emit_c and lookup honor their interfaces, callees return or terminate", FAIL,
    ],
}
DIAGNOSTIC = {
    "fail": [
        "readable terminated path and code, valid vfprintf format and matching promoted arguments",
        "standard stdarg, byte-oriented stderr, formatted counts fit int, exit may be called on this path",
        "diagnostic writes may fail, standard exit terminates the process",
    ],
}


def prove_diagnostic(ast):
    declarations(ast, pattern("""
        extern const char *path; const char *path;
        _Noreturn void fail(int line, const char *code, const char *fmt, ...);
    """))
    body, verified = proof_bodies(ast, DIAGNOSTIC)
    items = body("fail", "_Noreturn void", "int line, const char *code, const char *fmt, ...", external=True)
    require(len(items) == 7, "reference diagnostic sequence")
    block(items[:1], 'fprintf(stderr,"%s:%d: %s: ",path,line,code);', "diagnostic prefix")
    # fmt is the last fixed argument. Its pointer type is unchanged by
    # default promotions. Only va_end follows the consuming vfprintf.
    decl = rules("typedef int va_list; va_list args;")[1]
    require(shape(items[1]) == shape(decl), "reference diagnostic list")
    block(items[2:5], "va_start(args,fmt); vfprintf(stderr,fmt,args); va_end(args);", "diagnostic arguments")
    block(items[5:], r"fputc('\n',stderr); exit(1);", "diagnostic termination")
    return verified


def boolean_condition(node, flags, values):
    """Pure Boolean combinations of fixed probes and order comparisons."""
    if isinstance(node, c.UnaryOp) and node.op == "!":
        return not boolean_condition(node.expr, flags, values)
    if isinstance(node, c.BinaryOp) and node.op in ("&&", "||"):
        a = boolean_condition(node.left, flags, values)
        b = boolean_condition(node.right, flags, values)
        return a and b if node.op == "&&" else a or b
    for expr, truth in flags.items():
        if shape(node) == operand(expr):
            return truth
    return predicate(node, values)


def cli_arguments(items):
    require(len(items) == 4, "reference run arguments")
    block(items[:2], """if(argc-4!=entry->spec->argc) return usage();
        int32_t args[MAX_ARGS]={0};""", "run arity before conversion")
    # X is argc and Y the matched arity. Each i in [0,Y) writes
    # precisely the next argument and reads a non-sentinel argv entry.
    size = X-ONE.times(4)
    path = (*interval(X, 4, (1 << 31)-1), *interval(Y, 0, ARGS), size-Y, Y-size, ZERO-N, N+ONE-size)
    index = ONE.times(4)+N
    entails(path, (*interval(N, 0, ARGS-1), N+ONE-Y, ONE.times(4)-index, index+ONE-X),
            "reference argv and i32 argument prefix")
    step = loop(items[2], "i", "argc-4")
    require(isinstance(step, c.Compound) and len(step.block_items or []) == 5, "reference input conversion")
    actions = step.block_items
    block(actions[:3], """char *end; errno=0; long long n=strtoll(argv[4+i],&end,10);""", "run decimal input")
    test = actions[3]
    require(isinstance(test, c.If) and test.iffalse is None, "reference i32 guard")
    # strtoll leaves end inside this terminated argument even when no
    # digits were converted. No conversion, errno and a remaining suffix
    # each reject. Five order classes exhaust n relative to both limits.
    lo, hi = -(1 << 31), (1 << 31)-1
    for bits in product((False, True), repeat=3):
        flags = dict(zip(("errno", "end==argv[4+i]", "*end"), bits))
        for n in (lo-1, lo, 0, hi, hi+1):
            bad = boolean_condition(test.cond, flags, {"n": n, "INT32_MIN": lo, "INT32_MAX": hi})
            require(bad == (any(bits) or not lo <= n <= hi), "reference complete i32 conversion")
    block([test.iftrue, actions[4], items[3]], r"""
        fail(1,"input","expected i32, got '%s'",argv[4+i]);
        args[i]=(int32_t)n;
        printf("%ld\n",(long)lookup(entry,args,entry->id.line));
    """, "run argument order, cast and result")


def prove_main(ast):
    prove_same(ast)
    program_layout(ast)
    declarations(ast, pattern("""
        extern Fn funcs[MAX_FN], *schedule[MAX_FN]; extern int nfunc; extern const char *path;
        void parse(FILE *file); void resolve(void); void verify(void);
        void graph(void); void print_source(void); void emit_c(Fn *entry);
        int32_t lookup(Fn *fn, int32_t *args, int line);
    """))
    body, verified = proof_bodies(ast, CLI)
    block(body("usage", "int", "void"), r"""
        fputs("Pure function reference checker. Checks relations without proving result uniqueness.\n"
              "clc-reference check|graph|source FILE\nclc-reference run FILE FUNCTION [INTEGER ...]\n"
              "clc-reference emit-c FILE FUNCTION > program.c\n",stderr); return 2;
    """, "usage and proof scope")
    items = body("main", "int", "int argc, char **argv", external=True)
    require(len(items) == 16, "reference main length")
    first, gate = items[0], items[6]
    for guard in (first, gate):
        require(isinstance(guard, c.If) and guard.iffalse is None, "reference command guard")
        block([guard.iftrue], "return usage();", "usage exit")
    commands = {"check": "check", "json": "graph", "run": "run", "emit": "emit-c", "source": "source"}
    for item, (flag, name) in zip(items[1:6], commands.items()):
        block([item], f'bool {flag}=same(argv[1],"{name}");', "command")
    # Only argc, 3 and 4 occur in comparisons. The four order classes
    # and each distinct command plus "other" partition all invocations.
    for count in (0, 3, 4, 5):
        values = {"argc": count, "3": 3, "4": 4}
        require(predicate(first.cond, values) == (count < 3), "reference first argv guard")
        if count < 3:
            continue
        for mode in (*commands, None):
            valid = (mode in ("check", "json", "source") and count == 3 or
                     mode == "run" and count >= 4 or mode == "emit" and count == 4)
            flags = {key: key == mode for key in commands}
            require(boolean_condition(gate.cond, flags, values) == (not valid), "reference command arity")
    # argv[2] is present. No read or close after a failed open. On
    # return from parse the stream is closed once. A failed close cannot reach resolution.
    block(items[7:14], """path=argv[2]; FILE *input=fopen(path,"rb");
        if (!input) { perror(path); return 2; }
        parse(input); if (fclose(input)!=0) { perror(path); return 2; }
        resolve(); verify();""", "input lifetime")
    branch = items[14]
    for flag in ("check", "json", "source"):
        require(isinstance(branch, c.If) and shape(branch.cond) == operand(flag), "reference dispatch")
        if flag == "check":
            report = branch.iftrue
        else:
            block([branch.iftrue], "graph();" if flag == "json" else "print_source();", "output")
        branch = branch.iffalse
    require(isinstance(report, c.Compound) and len(report.block_items or []) == 1 and
            isinstance(branch, c.Compound) and len(branch.block_items or []) == 4, "reference action layout")
    # Both scans use [0,nfunc). The entry scan keeps NULL exactly
    # until the unique matching row. Only run and emit can reach argv[3].
    entails((*interval(X, 0, 64), ZERO-N, N+ONE-X), (*interval(N, 0, 63), N+ONE-X), "reference function scan")
    block([loop(report.block_items[0], "i", "nfunc")], r"""{
        Fn *f=schedule[i];
        printf("%s %s implements %s (%d symbolic path%s%s)\n",
               f->unverified?"EXEMPT":"REFERENCE-RELATION",f->id.name,f->spec->id.name,
               f->paths,f->paths==1?"":"s",f->split.name?", checked split":"");
    }""", "relation disclosure")
    entry, scan, missing, emit = branch.block_items
    block([entry, loop(scan, "i", "nfunc"), missing], """
        Fn *entry=NULL;
        if (same(argv[3],funcs[i].id.name)) entry=&funcs[i];
        if (!entry) fail(1,"entry","unknown function %s",argv[3]);
    """, "entry lookup")
    require(isinstance(emit, c.If) and shape(emit.cond) == operand("emit") and
            isinstance(emit.iffalse, c.Compound), "reference emit or run")
    block([emit.iftrue], "emit_c(entry);", "C emission")
    cli_arguments(emit.iffalse.block_items or [])
    block(items[15:], "return (fflush(stdout) || ferror(stdout)) ? 2 : 0;", "output status")
    return verified


CALL_STATE = [
    "well-typed resolved CALL to an earlier scheduled function, arity matches 0..8 integer arguments",
    "initialized caller values, readable names and trees, stack for arguments and call-free contracts",
    "contract variables are parameters or (in the postcondition) result, 1..32 nodes with result last",
    "callee respects its output interval, nonexempt callee satisfies its postcondition on admitted inputs",
    "expr preserves feasible values on the current path, Boolean results are exact, or evaluation terminates",
    ROOT_NAME, *PREMISES,
]


def check_containment(test, actual, allowed, label):
    # Four ranks cover all weak orders of both closed intervals. The
    # grammar permits only comparisons and Boolean combinations of them.
    keys = [record+"."+end for record in (actual, allowed) for end in ("lo", "hi")]
    for (a, b), (lo, hi) in product(combinations_with_replacement(range(4), 2), repeat=2):
        outside = predicate(test, dict(zip(keys, (a, b, lo, hi))))
        require(outside == (a < lo or b > hi), label)


def call_rules(body):
    """Transport an established public relation to a call without expanding the callee body."""
    items = body("call", "Value", "Expr *e, Value *env")
    require(len(items) == 9, "symbolic call")
    block(items[:3], "Fn *f=e->callee; Intent *s=f->spec; Value args[MAX_ARGS];", "callee frame")
    step = loop(items[3], "i", "s->argc")
    require(isinstance(step, c.Compound) and len(step.block_items or []) == 3, "symbolic argument")
    read, domain, reject = step.block_items
    block([read, domain], "args[i]=expr(e->child[i],env); Range r=s->params[i].domain;", "argument source")
    require(isinstance(reject, c.If) and reject.iffalse is None, "argument guard")
    block([reject.iftrue], 'fail(e->line,"argument-range","cannot prove %s.%s",f->id.name,s->params[i].id.name);',
          "argument failure")
    check_containment(reject.cond, "args[i]", "r", "symbolic argument inclusion")
    # Each step consumes one child in the caller environment. The precondition
    # may read the completed argument prefix only. No local slots are copied.
    arity = interval(X, 0, ARGS)
    entails((*arity, ZERO-Y, Y+ONE-X), (*interval(Y, 0, ARGS-1), Y+ONE-X), "symbolic argument slot")
    block(items[4:7], """
        if (s->pre && !expr(s->pre,args).lo)
            fail(e->line,"precondition","cannot prove %s.requires",s->id.name);
        Value out=interval(s->output.lo,s->output.hi);
        int slot=s->argc+f->count-1;
    """, "call precondition and output interval")
    # The result slot is outside the initialized arguments. Import only
    # a checked equality with a result-free opposite side. mentions proves
    # this for every descendant including the unchosen arm of a SELECT.
    entails((*arity, *interval(Y, 1, 32)), (X-(X+Y-ONE), *interval(X+Y-ONE, 0, ARGS+31)), "call result slot")
    gate = items[7]
    require(isinstance(gate, c.If) and gate.iffalse is None and isinstance(gate.iftrue, c.Compound)
            and len(gate.iftrue.block_items or []) == 1, "contract import")
    for skip, equality in product((False, True), repeat=2):
        flags = {"f->unverified": skip, "s->post->op==EQ": equality}
        require(boolean_condition(gate.cond, flags, {}) == (not skip and equality), "trusted equality only")
    pair = loop(gate.iftrue.block_items[0], "i", "2")
    require(isinstance(pair, c.Compound) and len(pair.block_items or []) == 3, "call equality sides")
    block(pair.block_items[:2], "Expr *lhs=s->post->child[i], *rhs=s->post->child[1-i];", "opposite operands")
    test = pair.block_items[2]
    require(isinstance(test, c.If) and test.iffalse is None and isinstance(test.cond, c.BinaryOp)
            and test.cond.op == "&&" and shape(test.cond.right) == operand("!mentions(rhs,slot)"),
            "call excludes result on opposite side")
    truth_rule(test.cond.left, [("lhs->op", "VAR"), ("lhs->slot", "slot")],
               lambda variable, result: variable and result, "call equality result")
    block([test.iftrue, items[8]], """{
        out=expr(rhs,args); narrow(&out,s->output.lo,s->output.hi); break;
    } return checked(out,e->line);""", "contract substitution and intersection")


SYMBOLIC = [
    *TREES, "well-typed operators with grammar arities, immutable bindings, calls absent from contracts",
    "each referenced slot is initialized, enclosing its i32 value on the active path",
    "all bases and nonopaque slopes have magnitude <= 2^54, nonopaque forms exact at the same coordinates",
    "0 <= replay <= 32 with initialized choices, Boolean tests select one truth value per path",
    "0 <= steps <= 1000000, int at least 32 bits, standard signed division and llabs",
    ROOT_NAME, *PREMISES,
]


def corner_bounds(statement, corners, label):
    """Every corner must contribute to both extrema, in any evaluation order."""
    require(isinstance(statement, c.Return), label + " interval result")
    for expr, op in zip(call_args(statement.expr, "interval", 2), ("min64", "max64")):
        pending, leaves = [expr], []
        while pending:
            node = pending.pop()
            if isinstance(node, c.ID):
                leaves.append(node.name)
            else:
                pending.extend(call_args(node, op, 2))
        require(sorted(leaves) == sorted(corners), label + " incomplete extremum")


def symbolic_rules(body):
    """On a returning path each child gives a checked integer or a singleton Boolean."""
    def guard(stmt, *codes):
        require(isinstance(stmt, c.If) and stmt.iffalse is None, "symbolic guard")
        if codes:
            truth_rule(stmt.cond, [("op", key) for key in codes], lambda *bits: any(bits),
                       "symbolic dispatch " + codes[0])
        return stmt.iftrue

    rows = body("expr", "Value", "Expr *e, Value *env")
    require(len(rows) == 15, "symbolic structure")
    block(rows[:2], """
        if (++steps>MAX_STEPS) fail(e->line,"budget","symbolic step limit");
        int op=e->op;
    """, "symbolic budget")
    entails(interval(X, 0, 1000000), interval(X+ONE, 1, (1 << 31)-1), "symbolic increment")
    # Direct children have smaller height. A call can also transfer to
    # a fresh contract root, but that removes the ability to make calls.
    # Rank is height + HEIGHT for bodies and just height for contracts.
    height = interval(X, 1, HEIGHT)
    entails((*height, ONE-Y, Y+ONE-X), interval(Y, 1, HEIGHT-1), "symbolic child descent")
    entails((*height, *interval(Y, 1, HEIGHT)), (Y+ONE-X-ONE.times(HEIGHT),), "symbolic contract descent")
    block([guard(rows[2], "NUM"), guard(rows[3], "VAR"), guard(rows[4], "CALL"), rows[5]], """
        return constant(e->value);
        return checked(refine(env[e->slot],e->line),e->line);
        return call(e,env);
        Value x=expr(e->child[0],env);
    """, "symbolic leaves and first child")
    block([guard(rows[6], "SELECT")], "return expr(e->child[x.lo?1:2],env);", "symbolic select")
    logic = guard(rows[7], "AND", "OR")
    require(isinstance(logic, c.Return) and isinstance(logic.expr, c.TernaryOp)
            and isinstance(logic.expr.cond, c.TernaryOp)
            and shape(logic.expr.iftrue) == operand("expr(e->child[1],env)")
            and shape(logic.expr.iffalse) == operand("x"), "symbolic lazy child")
    # Only the selected arm may spend steps or append facts.
    cond = logic.expr.cond
    for is_and, x, y in product((0, 1), repeat=3):
        # The checked enum declares AND immediately before OR.
        first = predicate(cond.cond, {"op": 1-is_and, "AND": 0, "OR": 1})
        test = shape(cond.iftrue if first else cond.iffalse)
        require(test in (operand("x.lo"), operand("!x.lo")), "symbolic logical operand")
        visit = x if test == operand("x.lo") else not x
        require(visit == (x == is_and) and (y if visit else x) == ((x and y) if is_and else (x or y)),
                "symbolic short circuit")
    block([guard(rows[8], "'!'"), guard(rows[9], "NEG"), rows[10],
           guard(rows[11], "'+'", "'-'"), guard(rows[12], "'*'"), rows[14]], """
        return constant(!x.lo);
        return checked(add(constant(0),x,-1,e->line),e->line);
        Value y=expr(e->child[1],env);
        return checked(add(x,y,op=='+'?1:-1,e->line),e->line);
        return checked(multiply(x,y,e->line),e->line);
        return constant(compare(add(x,y,-1,e->line),op,e->line));
    """, "symbolic unary, arithmetic and comparison")

    branch = guard(rows[13], "'/'", "'%'")
    require(isinstance(branch, c.Compound) and len(branch.block_items or []) == 13, "symbolic division")
    div = branch.block_items
    block([guard(div[0]), guard(div[1]), guard(div[2]), guard(div[4])], """
        fail(e->line,"division-by-zero","cannot prove nonzero divisor");
        fail(e->line,"overflow","i32 division");
        return constant(op=='/'?x.lo/y.lo:x.lo%y.lo);
        return x;
    """, "symbolic division exceptions and exact values")
    truth_rule(div[2].cond, [("x.lo", "x.hi"), ("y.lo", "y.hi")],
               lambda x, y: x and y, "symbolic singleton pair")
    # The guards can observe only order. Three distinct values between
    # successive constants cover all ties and orders of the three endpoints.
    lo, hi = -(1 << 31), (1 << 31)-1
    ranks = (lo, lo+1, -3, -2, -1, 0, 1, 2, hi)
    for a, b in combinations_with_replacement(ranks, 2):
        ends = {"y.lo": a, "y.hi": b}
        zero = predicate(div[0].cond, {**ends, "0": 0})
        require(zero == (a <= 0 <= b), "symbolic zero divisor")
        require(predicate(div[4].cond, {**ends, "1": 1}) == (a == b == 1), "symbolic unit divisor")
        for x in ranks:
            overflow = predicate(div[1].cond, {**ends, "x.lo": x, "INT32_MIN": lo, "-1": -1})
            require(overflow == (x == lo and a <= -1 <= b), "symbolic division overflow")

    remainder = guard(div[3], "'%'")
    require(isinstance(remainder, c.Compound) and len(remainder.block_items or []) == 2,
            "symbolic remainder")
    block(remainder.block_items, """
        int64_t m=max64(llabs(y.lo),llabs(y.hi))-1;
        return interval(x.lo<0?-m:0,x.hi>0?m:0);
    """, "symbolic remainder signs")
    # X is the largest absolute divisor endpoint and Y=|divisor|.
    # Truncation gives -Y < N < Y for residue N, with the dividend's
    # sign or zero. Thus each absent sign can be clipped exactly at 0.
    entails((*interval(X, 1, -lo), ONE-Y, Y-X, N+ONE-Y, ONE-N-Y),
            (*interval(X-ONE, 0, hi), N-(X-ONE), ONE-X-N), "symbolic residue magnitude")

    # (v*v)/v: the checked multiplication and both divisor guards precede
    # this branch. Ordered conjunction is essential: only a product has
    # both readable children. Slot identities must be checked on VARs.
    block(div[5:7], "Expr *mul=e->child[0], *v=e->child[1];", "symbolic quotient operands")
    block([guard(div[7])], "return y;", "symbolic cancelled factor")
    atoms = [("mul->op", "'*'"), ("v->op", "VAR")]
    atoms += [(f"mul->child[{i}]->op", "VAR") for i in (0, 1)]
    atoms += [(f"mul->child[{i}]->slot", "v->slot") for i in (0, 1)]
    keys = [frozenset((operand(a), operand(b))) for a, b in atoms]
    ready = (set(), set(), {0}, {0}, {1, 2}, {1, 3})
    pending, seen = [div[7].cond], set()
    while pending:
        node = pending.pop()
        require(isinstance(node, c.BinaryOp) and node.op in ("&&", "=="), "symbolic factor conjunction")
        if node.op == "&&":
            pending.extend((node.right, node.left))
            continue
        key = frozenset((shape(node.left), shape(node.right)))
        require(key in keys, "symbolic factor identity")
        index = keys.index(key)
        require(index not in seen and ready[index] <= seen, "symbolic factor access order")
        seen.add(index)
    require(len(seen) == len(keys), "symbolic missing factor premise")

    # No denominator interval crosses zero. For fixed y, trunc(x/y)
    # is monotone in x. For fixed x, x/a - x/b = x*(b-a)/(a*b),
    # with a*b positive, so reducing over y also needs just its endpoints.
    # Truncation toward zero preserves both (possibly reversed) orders.
    # For |y|>=2, 2*|quotient|<=|x|. For -1 the guard excludes INT32_MIN.
    entails((*interval(X, 0, -lo), ZERO-N, N.times(2)-X), interval(N, 0, hi), "symbolic quotient size")
    entails(interval(X, lo+1, hi), interval(ZERO-X, lo, hi), "symbolic negated quotient")
    corners = dict(zip("abcd", product(("lo", "hi"), repeat=2)))
    block(div[8:12], "int64_t " + ",".join(f"{v}=x.{a}/y.{b}" for v, (a,b) in corners.items()) + ";",
          "symbolic division corners")
    corner_bounds(div[12], corners, "division")


WITNESS = [
    "0..8 inputs, immutable independent i32 intervals, env[i] nonopaque with base=lo and diagonal delta=hi-lo",
    "0..32 stable affine facts on these axes, unused deltas zero, abs(base) and abs(delta[i]) <= 2^54, signs in {-1,0,1}",
    "0..1000000 steps, 32-bit int, C11 signed division, no writes through aliases", FAIL,
]


def witness_rules(body):
    """True certifies one common integer point. False need not mean infeasibility."""
    from prove_runtime import LAST, POS

    def scan(node, index, stop, length):
        part = loop(node, index, stop)
        require(isinstance(part, c.Compound) and len(part.block_items or []) == length, "witness loop")
        return part.block_items

    def guard(node, effect):
        require(isinstance(node, c.If) and node.iffalse is None, "witness guard")
        block([node.iftrue], effect, "witness guard effect")
        return node.cond

    def accumulate(node, dst, a, b):
        # Neither factor has side effects. Accept either product order.
        require(isinstance(node, c.Assignment) and node.op == "+=" and shape(node.lvalue) == operand(dst)
                and isinstance(node.rvalue, c.BinaryOp) and node.rvalue.op == "*"
                and {shape(node.rvalue.left), shape(node.rvalue.right)} == {operand(a), operand(b)},
                "witness " + dst + " product")

    items = body("entry_witness", "bool", "const Value *env, int argc, int line")
    require(len(items) == 8, "witness structure")
    block(items[:4], """int64_t lo[MAX_ARGS], hi[MAX_ARGS], offset[MAX_ARGS];
          steps+=3*depth*argc;""", "witness storage and debit")
    budget = guard(items[4], 'fail(line,"budget","symbolic step limit");')
    initial = scan(items[5], "i", "argc", 5)
    block(initial[:1], "Value a=refine(env[i],line);", "witness input")
    empty = guard(initial[1], "return false;")
    # Two evaluations and at most one adjustment loop per fact. The
    # debit occurs before all early exits, even for an empty projection.
    require(1000000 + 3*FACTS*ARGS < 1 << 31, "witness debit fits int")
    for order in (-1, 0, 1):
        require(predicate(budget, {"steps": order, "MAX_STEPS": 0}) == (order > 0), "witness budget")
        require(predicate(empty, {"a.lo": order, "a.hi": 0}) == (order > 0), "witness empty input")
    block(initial[2:], """
        lo[i]=a.lo-env[i].base; hi[i]=a.hi-env[i].base; offset[i]=lo[i];
    """, "witness first point")
    # refine intersects even on an infeasible path. On continuation
    # X=base <= Y=a.lo <= N=a.hi <= LAST=original upper bound.
    width = (1 << 32)-1
    box = (ONE.times(-(1 << 31))-X, X-Y, Y-N, N-LAST, LAST-ONE.times((1 << 31)-1))
    entails(box, (*interval(LAST-X, 0, width), ZERO-(Y-X), (Y-X)-(N-X), (N-X)-(LAST-X)),
            "witness refined offsets")

    # Only the first pass can adjust a coordinate. The next fact always
    # starts from its own base and the current vector, not a stale sum.
    passes = scan(items[6], "pass", "2", 1)
    fact = scan(passes[0], "j", "depth", 8)
    block(fact[:3], "const Value *a=&facts[j].expr; int64_t value=a->base, slope[MAX_ARGS]={0};",
          "witness fresh coefficients")
    terms = scan(fact[3], "i", "argc", 5)
    block(terms[:4], """
        if (!a->delta[i]) continue;
        int64_t width=env[i].delta[i];
        if (!width || a->delta[i]%width) return false;
        slope[i]=a->delta[i]/width;
    """, "witness exact quotient")
    accumulate(terms[4], "value", "slope[i]", "offset[i]")
    block(fact[4:5], "int target=facts[j].sign;", "witness requested sign")
    match = guard(fact[5], "continue;")
    final = guard(fact[6], "return false;")
    for phase, actual, target in product((0, 1), (-1, 0, 1), (-1, 0, 1)):
        same = predicate(match, {"sign64(value)": actual, "target": target})
        reject = bool(phase) if shape(final) == operand("pass") else predicate(final, {"pass": phase, "1": 1})
        require(same == (actual == target) and reject == bool(phase), "witness immutable final pass")
    block(items[7:], "return true;", "witness all signs checked")

    adjust = scan(fact[7], "i", "argc && sign64(value)!=target", 7)
    block(adjust[:3], """if (!slope[i]) continue;
          int64_t gap=target-value, move=gap/slope[i];""", "witness signed movement")
    rounding = adjust[3]
    require(isinstance(rounding, c.If) and rounding.iffalse is None and
            shape(rounding.cond) == operand("target && gap%slope[i]"), "witness strict sign rounding")
    accumulate(rounding.iftrue, "move", "sign64(gap)", "sign64(slope[i])")
    block(adjust[4:5], "int64_t next=max64(lo[i],min64(hi[i],offset[i]+move));", "witness clamp")
    accumulate(adjust[5], "value", "next-offset[i]", "slope[i]")
    block(adjust[6:], "offset[i]=next;", "witness commit after difference")

    # X=lo, Y=hi. Check both min and max routes for any proposed POS.
    # Thus every subsequent position is still in the original box.
    for small in (False, True):
        cut = POS if small else Y
        route = (ZERO-X, X-Y, Y-ONE.times(width), POS-Y if small else Y-POS)
        for raised in (False, True):
            nxt = X if raised else cut
            entails((*route, cut-X if raised else X-cut), (X-nxt, nxt-Y, *interval(nxt, 0, width)),
                    "witness clamped coordinate")

    # A nonzero delta D passed W>0 and D%W==0, hence |s|*W=|D|
    # for s=D/W. Multiplying 0<=old,next<=W by |s| bounds both
    # contributions Y,N by LIMIT. Zero coefficients never divide.
    # X holds the base and the other <=7 contributions (or any prefix).
    bound = (ARGS+1)*LIMIT
    rest = interval(X, -ARGS*LIMIT, ARGS*LIMIT) + interval(Y, 0, LIMIT) + interval(N, 0, LIMIT)
    for sign in (-1, 1):
        prior = X+Y.times(sign)
        delta = (N-Y).times(sign)
        require(prior+delta == X+N.times(sign), "witness replaces exactly one coordinate")
        entails(rest, (*interval(prior, -bound, bound), *interval(delta, -LIMIT, LIMIT),
                       *interval(prior+delta, -bound, bound)), "witness evaluation and adjustment")
    # |gap|<=bound+1, so neither quotient nor remainder can hit MIN/-1.
    # A nonzero divisor cannot enlarge the truncated magnitude. The
    # one-unit correction and the unclamped sum also fit in int64_t.
    require(bound+2+width <= MAX and MIN < -bound-2-width, "witness move range")
    # With equality, truncation leaves -remainder for the next axis.
    # For a mismatched strict sign t the gap has sign t. If the remainder
    # is nonzero, X=|s|, 1<=Y=|remainder|<X. Before clamping, truncation
    # gives value=t-tY. The correction contributes (t*sign(s))*s.
    for t, sign in product((-1, 1), repeat=2):
        entails((*interval(N, -bound, bound), N.times(t)), (ONE-(ONE.times(t)-N).times(t),),
                "witness gap direction")
        crossed = (ONE-Y).times(t)+X.times(sign).times(t*sign)
        entails((*interval(X, 1, LIMIT), ONE-Y, Y+ONE-X), (ONE-crossed.times(t),),
                "witness strict crossing before clamp")


BOX_STATE = [
    "resolved stable records, 0..8 distinct parameters with nonempty i32 domains, 1..32 nodes",
    "ordered == count, order a dependency-first permutation, result in final declaration slot",
    "valid typed trees and diagnostic names, prior callees checked, terminating calls or rejection",
    "expr reads only resolved slots, returns enclosing i32 bounds and exact Boolean decisions on its path",
    "expr uses compare for uncertain choices, deterministic on replayed prefixes, origin implies the low corner follows the path",
    "entry_witness success certifies a legal input on the current prefix, no witness becomes a premise",
    "no alias writes to the frame, records or verifier state, int and long cover i32, standard stderr", FAIL,
]
BOXES = {
    "check_box": [*BOX_STATE, "root == f, valid nonempty subbox, depth zero, 0..1024 prior paths",
                  "admitted and nonempty summarize any completed subboxes of this function"],
    "verify": [*BOX_STATE, "first invocation, zero-initialized verifier state and path counts",
               "schedule is a callee-first permutation of the 0..64 live functions"],
}


def box_rules(body):
    """Check one path, lift over replay, then over each partition and scheduled function."""
    def arm(stmt):
        require(isinstance(stmt, c.If) and stmt.iffalse is None, "reference box guard")
        return stmt.iftrue

    def decision(stmt, atoms, expected, label):
        # The final probe has effects. Check its evaluation as well as the
        # result for every truth assignment. Inspect even skipped subtrees.
        action = arm(stmt)
        keys = tuple(map(operand, atoms))
        for bits in product((False, True), repeat=len(keys)):
            reads = []

            def evaluate(node, live):
                if isinstance(node, c.UnaryOp) and node.op == "!":
                    return not evaluate(node.expr, live)
                if isinstance(node, c.BinaryOp) and node.op in ("&&", "||"):
                    left = evaluate(node.left, live)
                    right = evaluate(node.right, live and left == (node.op == "&&"))
                    return left and right if node.op == "&&" else left or right
                key = shape(node)
                require(key in keys, label)
                reads.append((key, live))
                return bits[keys.index(key)]

            result = evaluate(stmt.cond, True)
            require(tuple(key for key, _ in reads) == keys and
                    (result, reads[-1][1]) == expected(*bits), label)
        return action

    # On a true advance the initialized prefix has 1..MAX_FACTS signs.
    # False exhausts it and leaves depth zero for the next check_box.
    # A skipped precondition takes the do-while test, never a fresh root.
    check = body("check_box", "void", "Fn *f")
    require(len(check) == 3 and isinstance(check[2], c.DoWhile)
            and shape(check[2].cond) == operand("advance()")
            and isinstance(check[2].stmt, c.Compound), "box path replay")
    block(check[:2], "Intent *s=f->spec; bool by_definition=definition(f);", "box definition")
    path = check[2].stmt.block_items or []
    require(len(path) == 13, "box path phases")
    block(path[:5], """
        if(++f->paths>MAX_PATHS) fail(f->id.line,"budget","symbolic path limit");
        replay=depth; depth=0; origin=true; Value env[MAX_ARGS+MAX_VARS];
    """, "box path budget and replay prefix")
    # An attempted 1025th iteration stops before any evaluation. A split
    # never resets paths. The remaining budget decreases on every backedge.
    entails(interval(X, 0, 1024), interval(X+ONE, 1, (1 << 31)-1), "box path increment")
    remaining = ONE.times(1024)-X
    entails(interval(X, 0, 1023), interval(remaining-ONE, 0, 1023), "box replay termination")

    block([loop(path[5], "i", "s->argc")], """{
        env[i]=constant(box[i].lo); env[i].hi=box[i].hi;
        env[i].delta[i]=(int64_t)box[i].hi-box[i].lo;
    }""", "box affine inputs")
    # Each input starts with one nonzero-width axis at most. The cast
    # precedes subtraction, including the full signed 32-bit interval.
    lo, hi = -(1 << 31), (1 << 31)-1
    domain = (*interval(X, lo, hi), *interval(Y, lo, hi), X-Y)
    entails(domain, interval(Y-X, 0, min(LIMIT, MAX)), "box full width")
    pre = decision(path[6], ("s->pre", "expr(s->pre,env).lo"),
                   lambda present, ok: (present and not ok, present), "box precondition")
    witness = decision(path[8], ("nonempty", "origin", "entry_witness(env,s->argc,s->id.line)"),
                       lambda prior, corner, found: (not prior and (corner or found), not prior and not corner),
                       "box witness demand")
    # A feasible symbolic branch sets admitted. Only a concrete witness
    # sets nonempty. Neither success skips the body on a later replay.
    block([pre, path[7], witness], "continue; admitted=true; nonempty=true;", "box admission flags")
    block([loop(path[9], "j", "f->ordered"), path[10]], """
        {int k=f->order[j]; env[s->argc+k]=expr(f->nodes[k].expr,env);}
        Value out=env[s->argc+f->count-1];
    """, "box dependency order and result slot")
    # A schedule prefix initializes exactly its image under k -> argc+k.
    # It cannot overlap the inputs and the complete permutation covers result.
    for size in (ARGS, 32, 64):
        active = (*interval(X, 0, size), ZERO-N, N+ONE-X)
        entails(active, (*interval(N, 0, size-1), *interval(N+ONE, 1, size)), "box loop bounds")
    frame = (*interval(X, 0, ARGS), *interval(Y, 1, 32))
    entails((*frame, ZERO-N, N+ONE-Y), (*interval(X+N, 0, ARGS+31), X-(X+N)), "box node slot")
    entails(frame, (*interval(X+Y-ONE, 0, ARGS+31), X-(X+Y-ONE)), "box result slot")

    block([arm(path[11])], """
        fail(f->id.line,"output-range","proof required for %s: inferred [%lld,%lld], expected [%ld,%ld]",
             s->id.name,(long long)out.lo,(long long)out.hi,(long)s->output.lo,(long)s->output.hi);
    """, "box output diagnostic")
    check_containment(path[11].cond, "out", "s->output", "box output containment")

    failure = decision(path[12], ("f->unverified", "by_definition", "expr(s->post,env).lo"),
                       lambda skip, known, ok: (not (skip or known or ok), not (skip or known)),
                       "box postcondition demand")
    # Use origin after the postcondition's own comparisons. A witness for
    # the entry prefix alone does not justify printing a counterexample.
    block([failure], r"""{
        if(origin) {
            fprintf(stderr,"counterexample: %s(",f->id.name);
            for(int i=0;i<s->argc;i++) fprintf(stderr,"%s%s=%ld",i?", ":"",s->params[i].id.name,(long)box[i].lo);
            fprintf(stderr,")\n");
        }
        fail(s->post->line,origin?"postcondition":"proof-required","%s.ensures not established",s->id.name);
    }""", "box counterexample and failure")

    verify = body("verify", "void", "void", external=True)
    require(len(verify) == 1, "box schedule")
    step = loop(verify[0], "k", "nfunc")
    require(isinstance(step, c.Compound) and len(step.block_items or []) == 11, "box scheduled phases")
    row = step.block_items
    block([*row[:5], loop(row[5], "i", "s->argc"), row[6]], r"""
        Fn *f=root=schedule[k]; Intent *s=f->spec;
        admitted=false; nonempty=false; int idx=-1;
        {box[i]=s->params[i].domain;
         if(f->split.name && same(s->params[i].id.name,f->split.name)) idx=i;}
        if(f->unverified) fprintf(stderr,"warning: unverified %s skips %s.ensures\n",f->id.name,s->id.name);
    """, "box schedule, domain and flag reset")
    branch = arm(row[7])
    require(shape(row[7].cond) == operand("f->split.name") and isinstance(branch, c.Compound)
            and len(branch.block_items or []) == 5, "box optional split")
    invalid, save, lower, first, upper = branch.block_items
    block([arm(invalid)], """fail(f->split.line,"invalid-proof",
          "split must partition an input into two nonempty ranges");""", "box split diagnostic")
    # idx is -1 or a visited parameter. The first disjunct must reject
    # -1 before any access to box[idx]. Three ranks cover cut, lo and hi.
    test = invalid.cond
    require(isinstance(test, c.BinaryOp) and test.op == "||" and
            isinstance(test.left, c.BinaryOp) and test.left.op == "||", "box split short circuit")
    for index in (-1, 0, 1):
        require(predicate(test.left.left, {"idx": index, "0": 0}) == (index < 0), "box split index")
    for l, h in combinations_with_replacement(range(3), 2):
        for cut in range(3):
            values = {"box[idx].lo": l, "box[idx].hi": h, "f->cut": cut}
            low, high = predicate(test.left.right, values), predicate(test.right, values)
            require((low or high) == (cut <= l or cut > h), "box split endpoints")
    require(isinstance(lower, c.Assignment) and isinstance(lower.rvalue, c.BinaryOp), "box split decrement")
    amount = decimal(lower.rvalue.right)
    block([save, lower, first, upper], """
        int32_t hi=box[idx].hi; box[idx].hi=f->cut-%d;
        check_box(f); box[idx]=(Range){f->cut,hi};
    """ % amount, "box partition order")
    # X < N <= Y. Both parts are nonempty, the subtraction fits i32
    # and the successor of the first endpoint is exactly the second start.
    end = N-ONE.times(amount)
    entails((*domain, X+ONE-N, N-Y), (*interval(end, lo, hi), X-end, N-Y, end+ONE-N, N-end-ONE),
            "box disjoint exhaustive partition")
    block(row[8:], """
        check_box(f);
        if(!admitted) fail(s->id.line,"empty-domain","no legal input for %s",s->id.name);
        if(!nonempty) fail(s->id.line,"domain-unproved","no proven legal input for %s",s->id.name);
    """, "box final partition and domain checks")

def prove(ast):
    layout(ast)
    scope = {**ASSUMPTIONS, "call": CALL_STATE, "expr": SYMBOLIC, "entry_witness": WITNESS, **BOXES}
    body, verified = proof_bodies(ast, scope)
    order_rules(body)
    # C11 initializes each omitted member to zero. Thus all slopes vanish,
    # a constant is exact and only a nonsingleton interval is opaque.
    block(body("constant", "Value", "int64_t x"),
          "return (Value){.base=x,.lo=x,.hi=x};", "constant")
    block(body("interval", "Value", "int64_t lo, int64_t hi"),
          "return (Value){.base=lo,.lo=lo,.hi=hi,.opaque=lo!=hi};", "interval")
    block(body("narrow", "void", "Value *a, int64_t lo, int64_t hi"),
          "a->lo=max64(a->lo,lo); a->hi=min64(a->hi,hi);", "intersection")
    coefficient_rules(body)
    projections(body)
    sums(body)
    products(body)
    ranges(body)
    comparisons(body)
    successor(body)
    expressions(body)
    call_rules(body)
    symbolic_rules(body)
    witness_rules(body)
    box_rules(body)
    require(verified.keys() == scope.keys(), "missing reference proof")
    return verified
