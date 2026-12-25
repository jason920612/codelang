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
TOKEN = ["initialized line and NUL-terminated token, next preserves these and advances or terminates", FAIL]
DECIMAL = [*TOKEN, "tokens beginning with a digit are decimal magnitudes, C locale isdigit and strtoll"]
PARSER = {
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
                 "typedef int int32_t; typedef int Range;" + code)[10:]


def block(items, code, label):
    wanted = pattern("void rule(void) {" + code + "}")[0].body.block_items
    require(list(map(shape, items)) == list(map(shape, wanted)), "reference " + label)


def declarations(ast, expected):
    for decl in expected:
        found = [item for item in ast.ext if getattr(item, "name", None) == decl.name]
        require(len(found) == 1 and shape(found[0]) == shape(decl), "reference declaration " + decl.name)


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


def expression_layout(ast, *, facts=False):
    limits = {"MAX_ARGS": ARGS, "MAX_VARS": 32, "MAX_DEPTH": HEIGHT, "MAX_EXPR": POOL}
    if facts:
        limits["MAX_FACTS"] = FACTS
    check_limits(ast, limits)
    # The expression rules access only these fields. Check their signed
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


def layout(ast):
    expression_layout(ast, facts=True)
    # Elaboration of unlisted members in (Value){...} depends on this
    # precise, nonoverlapping set of fields and their declared types.
    expected = rules("""
        typedef long long int64_t;
        typedef int bool;
        typedef struct { int64_t base, delta[MAX_ARGS], lo, hi; bool opaque; } Value;
        typedef struct { Value expr; int sign, last; } Fact;
        static Fact facts[MAX_FACTS];
        static int depth, replay;
        static bool origin;
        static const int64_t limit = INT64_C(1) << 54;
    """)
    expected.extend(rules("typedef int Fn; static Fn *root;")[1:])
    declarations(ast, expected)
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
    require(isinstance(stmts[6], c.Return), "multiply interval result")
    for expr, op in zip(call_args(stmts[6].expr, "interval", 2), ("min64", "max64")):
        # Each internal node takes the proved extremum of its children.
        # Every corner must occur once, in any evaluation order.
        pending, leaves = [expr], []
        while pending:
            node = pending.pop()
            if isinstance(node, c.ID):
                leaves.append(node.name)
            else:
                pending.extend(call_args(node, op, 2))
        require(sorted(leaves) == sorted(corners), "multiply incomplete extremum")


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


def proof_bodies(ast, assumptions):
    functions = {}
    for node in ast.ext:
        if isinstance(node, c.FuncDef) and node.decl.name in assumptions:
            require(node.decl.name not in functions, "duplicate reference definition")
            functions[node.decl.name] = node
    verified = {}

    def body(name, result, args):
        fn = functions.get(name)
        signature = pattern(f"static {result} {name}({args});")[0]
        require(fn and not fn.param_decls and shape(fn.decl) == shape(signature)
                and isinstance(fn.body, c.Compound) and fn.body.block_items, "reference signature " + name)
        verified[name] = assumptions[name]
        return fn.body.block_items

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


def prove_resolver(ast):
    """Prove first-match lookup, dependency accounting and parameter/node selection."""
    prove_same(ast)
    limits = {"MAX_FN": 64, "MAX_ARGS": ARGS, "MAX_VARS": 32}
    check_limits(ast, limits)
    declarations(ast, pattern("""
        extern Fn funcs[MAX_FN]; extern int nfunc;
        _Noreturn void fail(int line, const char *code, const char *fmt, ...);
    """))
    fields = rules("""
        typedef int bool; typedef int Id; typedef int Param; typedef int Node; typedef int Intent;
        struct Id { const char *name; int line; };
        struct Ref { Id id; struct Ref *next; bool used; };
        struct Param { Id id; };
        struct Intent { Param params[MAX_ARGS]; int argc; };
        struct Node { Id id; };
        struct Fn { Id id; Intent *spec; Node nodes[MAX_VARS]; };
    """)[5:]
    check_fields(ast, fields, {"Id", "Param", "Node"})

    refs = "finite acyclic list of initialized Ref cells with stable links and readable NUL-terminated names"
    body, checked = proof_bodies(ast, {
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
    require(len(number) == 6, "decimal length")
    unless(number[0], "isdigit((unsigned char)*token)", 'fail(line,"syntax","expected integer");')
    block(number[1:3], """
        long long v=strtoll(token,NULL,10);
        if (negative) v=-v;
    """, "decimal magnitude and sign")
    outside = guard(number[3], 'fail(line,"range","literal outside i32");')
    # For a decimal magnitude strtoll returns min(magnitude, LLONG_MAX).
    # Its negation fits. Even a saturated value is outside i32 for both
    # signs. Only order predicates on v and the endpoints are permitted.
    low, high = -(1 << 31), (1 << 31) - 1
    for v in (low - 1, low, 0, high, high + 1):
        values = {"v": v, "INT32_MIN": low, "INT32_MAX": high}
        require(predicate(outside, values) == (v < low or v > high), "decimal narrowing")
    block(number[4:], "next(); return (int32_t)v;", "advance after range check")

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


def prove_parser(ast):
    expression_layout(ast)
    declarations(ast, pattern("""
        static int ne;
        static Expr pool[MAX_EXPR];
    """))
    body, verified = proof_bodies(ast, PARSER)
    token_rules(ast, body)
    # Static zero initialization starts the cursor at zero. Only make
    # names either object. The remaining premise excludes writes through
    # aliases into the unused suffix of the array.
    class PrivatePool(c.NodeVisitor):
        def visit_ID(self, node):
            require(node.name not in ("ne", "pool"), "reference private pool")

    private = PrivatePool()
    for node in ast.ext:
        if not (isinstance(node, c.FuncDef) and node.decl.name == "make"):
            private.visit(node)

    def full(test, field, limit, line, message):
        require(isinstance(test, c.If) and test.iffalse is None, "reference limit guard")
        block([test.iftrue], f'fail({line},"limit","{message}");', message)
        # predicate permits only order tests on these two signed values
        # and boolean combinations. Below and equal cover the domain.
        for order in (-1, 0):
            require(predicate(test.cond, {field: order, limit: 0}) == (order == 0), message)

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
    require(verified.keys() == PARSER.keys(), "missing reference parser proof")
    return verified


def prove(ast):
    layout(ast)
    body, verified = proof_bodies(ast, ASSUMPTIONS)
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
    require(verified.keys() == ASSUMPTIONS.keys(), "missing reference proof")
    return verified
