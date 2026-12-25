"""Local arithmetic proofs for the independent C reference verifier.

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
from prove_runtime import ID as X, LEN as Y, MIN, MAX, ONE, call_args, entails, require, split, decimal

ARGS, FACTS, LIMIT = 8, 32, 1 << 54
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
}


@lru_cache(maxsize=None)
def pattern(code):
    # Typedefs only guide the parser. Check the concrete layouts below.
    return rules("typedef long long int64_t; typedef int bool; typedef int Value; typedef int Fact;" + code)[4:]


def block(items, code, label):
    wanted = pattern("void rule(void) {" + code + "}")[0].body.block_items
    require(list(map(shape, items)) == list(map(shape, wanted)), "reference " + label)


def layout(ast):
    # Elaboration of unlisted members in (Value){...} depends on this
    # precise, nonoverlapping set of fields and their declared types.
    values = {}
    for n in ast.ext:
        if isinstance(n, c.Decl) and isinstance(n.type, c.Enum) and n.type.values:
            for v in n.type.values.enumerators:
                if v.name in ("MAX_ARGS", "MAX_FACTS"):
                    require(v.name not in values, "duplicate reference limit")
                    values[v.name] = decimal(v.value)
    require(values == {"MAX_ARGS": ARGS, "MAX_FACTS": FACTS}, "reference table sizes")
    expected = rules("""
        typedef long long int64_t;
        typedef int bool;
        typedef struct { int64_t base, delta[MAX_ARGS], lo, hi; bool opaque; } Value;
        typedef struct { Value expr; int sign, last; } Fact;
        static Fact facts[MAX_FACTS];
        static int depth, replay;
        static bool origin;
        static const int64_t limit = INT64_C(1) << 54;
        _Noreturn void fail(int line, const char *code, const char *fmt, ...);
    """)
    expected.extend(rules("typedef int Fn; static Fn *root;")[1:])
    for decl in expected:
        found = [item for item in ast.ext if getattr(item, "name", None) == decl.name]
        require(len(found) == 1 and shape(found[0]) == shape(decl), "reference declaration " + decl.name)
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


def prove(ast):
    layout(ast)
    functions = {}
    for node in ast.ext:
        if isinstance(node, c.FuncDef) and node.decl.name in ASSUMPTIONS:
            require(node.decl.name not in functions, "duplicate reference definition")
            functions[node.decl.name] = node
    verified = {}

    def body(name, result, args):
        fn = functions.get(name)
        signature = pattern(f"static {result} {name}({args});")[0]
        require(fn and not fn.param_decls and shape(fn.decl) == shape(signature)
                and isinstance(fn.body, c.Compound) and fn.body.block_items, "reference signature " + name)
        verified[name] = ASSUMPTIONS[name]
        return fn.body.block_items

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
    require(verified.keys() == ASSUMPTIONS.keys(), "missing reference proof")
    return verified
