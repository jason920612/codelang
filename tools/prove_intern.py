"""Verify the append-only native text table against its preprocessed C AST.

Induction over completed sequential calls. Zero denotes the empty string,
the occupied buckets are in bijection with handles 1..last, and each maps
one distinct nonempty NUL-free byte sequence. Every bucket on the walk
from an entry's home through its slot is occupied. Each entry, including
its final zero byte, lies in the immutable prefix [0,used). Static zero
initialization with last=0, used=1 gives the base case.

The small structural rules here model the scan, byte equality, linear
probing and append. They depend on C library semantics, not a computation
of all strings or a bound on the number of collisions.
"""
import re
from pycparser import c_ast as c
from prove_runtime import (ONE, ID, LAST, OFF, LEN, POS, START, N, decimal, entails,
                           impossible, require, text_signature, text_type, trap_guard)

ZERO = ONE.times(0)
USED = START
INT_MAX = ONE.times((1 << 31) - 1)


def term(node):
    """Only side-effect-free expressions and explicitly matched calls."""
    if isinstance(node, c.ID):
        return node.name
    if isinstance(node, c.Constant):
        if node.type == "unsigned int":
            require(re.fullmatch(r"(0|[1-9][0-9]*)[uU]", node.value)
                    and int(node.value[:-1]) <= 65535, "unsigned hash multiplier")
            return ("uint", int(node.value[:-1]))
        return decimal(node)
    if isinstance(node, c.UnaryOp):
        return (node.op, term(node.expr))
    if isinstance(node, c.BinaryOp):
        return (node.op, term(node.left), term(node.right))
    if isinstance(node, c.ArrayRef):
        return ("at", term(node.name), term(node.subscript))
    if isinstance(node, c.Cast):
        return ("cast", text_type(node.to_type.type), term(node.expr))
    if isinstance(node, c.FuncCall) and isinstance(node.args, c.ExprList):
        return ("call", term(node.name), *(term(x) for x in node.args.exprs))
    raise ValueError("C proof failed: unexpected text expression")


def decl(node, name, kind="int"):
    require(isinstance(node, c.Decl) and node.name == name and not node.storage
            and text_type(node.type) == kind, "local " + name)
    return term(node.init)


def store(node, target, op="="):
    require(isinstance(node, c.Assignment) and node.op == op and term(node.lvalue) == target,
            "text assignment to " + str(target))
    return term(node.rvalue)


def returns(node, result):
    require(isinstance(node, c.Return) and term(node.expr) == result, "text return")


def early(node, condition, result):
    require(isinstance(node, c.If) and not node.iffalse and term(node.cond) == condition,
            "text match condition")
    returns(node.iftrue, result)


def block(node, size):
    require(isinstance(node, c.Compound) and node.block_items and len(node.block_items) == size,
            "text control flow")
    return node.block_items


def scan(body):
    early(body[0], ("!", "n"), 0)
    loop = body[2]
    require(decl(body[1], "h", "unsigned") == 0 and isinstance(loop, c.For)
            and isinstance(loop.init, c.DeclList) and len(loop.init.decls) == 1
            and decl(loop.init.decls[0], "i", "size_t") == 0
            and term(loop.cond) == ("<", "i", "n") and term(loop.next) == ("p++", "i"),
            "complete unsigned byte scan")
    byte, check, step = block(loop.stmt, 3)
    require(decl(byte, "c", "unsigned char") == ("cast", "unsigned char", ("at", "s", "i"))
            and term(trap_guard(check, True)) == ("!", "c"), "nonzero byte")
    # The next byte is in bounds and i+1 fits size_t even when n=SIZE_MAX.
    # Each accepted step extends the NUL-free prefix and decreases n-i.
    i, left = POS, LEN
    active = (ZERO - i, i + ONE - N, left + i - N, N - i - left)
    entails(active, (i + ONE - N, ONE - left, ZERO - (N - i - ONE),
            (N - i - ONE) + ONE - left), "scan bounds and progress")
    # Unsigned recurrence: equal prefixes start at zero and take identical
    # steps modulo UINT_MAX+1. Equal bytes imply equal homes, not vice versa.
    h = store(step, "h")
    require(isinstance(h, tuple) and len(h) == 3 and h[0] == "+" and h[2] == "c"
            and isinstance(h[1], tuple) and len(h[1]) == 3 and h[1][:2] == ("*", "h")
            and isinstance(h[1][2], tuple) and h[1][2][0] == "uint"
            and store(body[3], "h", "%=") == "STR_BUCKETS", "deterministic unsigned home")


def wrap(x, buckets):
    # x is nonnegative and less than 2*buckets on the paths below.
    return ((x + ONE - buckets, x), (buckets - x, x - buckets))


def probe_bounds(count, capacity, buckets):
    home, t, prior = POS, ID, OFF
    table = (ZERO - LAST, LAST + ONE - count)
    path = table + (ZERO - home, home + ONE - buckets, ZERO - t, t - LAST)
    # t preceding occupied nonmatches. No two distances up to last
    # address the same bucket, including across the wrap at the end.
    for cond, slot in wrap(home + t, buckets):
        at = path + (cond,)
        entails(at, (ZERO - slot, slot + ONE - buckets, slot + ONE - INT_MAX), "probe bounds")
        for branch, old in wrap(home + prior, buckets):
            require(impossible(at + (ZERO - prior, prior + ONE - t, branch,
                                     slot - old, old - slot)), "repeated bucket")
        # An occupied current slot gives t+1 distinct occupied slots.
        # By bijection there are exactly last, so this step requires t<last.
        remaining = START
        advance = at + (t + ONE - LAST, LAST - t - remaining, remaining - LAST + t)
        for step, actual in wrap(slot + ONE, buckets):
            for branch, expected in wrap(home + t + ONE, buckets):
                entails(advance + (step, branch), (actual - expected, expected - actual,
                        ZERO - (LAST - t - ONE), LAST - t - ONE + ONE - remaining),
                        "probe successor or remaining distance")
    # If an equal entry is at distance d, no hole can occur through d.
    # The complete comparison at t=d returns its handle. Inductively,
    # a mismatch with t<=d rules out t=d, preserving t+1<=d.
    d = LEN
    candidate = path + (ZERO - d, d - LAST, t - d)
    for step, slot in wrap(home + t, buckets):
        for branch, target in wrap(home + d, buckets):
            entails(candidate + (d - t, step, branch), (slot - target, target - slot),
                    "equal text not compared at its stored distance")
    for mismatch in (d + ONE - t, t + ONE - d):
        entails(candidate + (mismatch,), (t + ONE - d, t + ONE - LAST),
                "probe skipped a possible hit")
    entry = table + (ONE - ID, ID - LAST, ONE - OFF, ONE - LEN,
                     OFF + LEN + ONE - USED, USED - capacity)
    entails(entry, (ID + ONE - count, LEN - capacity), "occupied bucket metadata")
    entails(entry + (N - LEN, LEN - N), (ONE - N, OFF + N + ONE - USED,
            OFF + N + ONE - capacity), "memcmp beyond stored payload")


def probe(loop):
    bucket = ("at", "cl_map", "h")
    require(isinstance(loop, c.While) and term(loop.cond) == bucket, "probe occupancy")
    handle, match, step = block(loop.stmt, 3)
    require(decl(handle, "j") == bucket, "occupied handle")
    length = ("cast", "size_t", ("at", "cl_len", "j"))
    address = ("+", "cl_pool", ("at", "cl_off", "j"))
    early(match, ("&&", ("==", "n", length), ("!", ("call", "memcmp", address, "s", "n"))), "j")
    require(store(step, "h") == ("%", ("+", "h", 1), "STR_BUCKETS"), "unit probe step")


def signed(expr, names, path):
    """Check each intermediate int before using its mathematical value."""
    if expr in names:
        return names[expr]
    if isinstance(expr, int):
        return ONE.times(expr)
    require(isinstance(expr, tuple) and len(expr) == 3 and expr[0] in ("+", "-"),
            "unsupported signed append expression")
    a, b = (signed(e, names, path) for e in expr[1:])
    value = a + b if expr[0] == "+" else a - b
    entails(path, (ZERO - value, value - INT_MAX), "append arithmetic outside nonnegative int")
    return value


def append(body, count, capacity):
    # The unsigned input length is not narrowed even on rejected requests.
    path = (ZERO - LAST, LAST + ONE - count, ONE - USED, USED - capacity, ONE - N)
    guard = term(trap_guard(body[5], True))
    require(guard == ("||", (">=", ("+", "cl_last", 1), "STR_COUNT"),
                      (">=", "n", ("cast", "size_t", ("-", "STR_BYTES", "cl_used")))),
            "exact handle and payload guard")
    names = {"cl_last": LAST, "cl_used": USED, "STR_BYTES": capacity}
    next_id = signed(guard[1][1], names, path)
    remaining = signed(guard[2][2][2], names, path)
    # The pool is a real C array, so its entire length fits size_t.
    entails(path, (remaining - capacity,), "remaining capacity conversion")
    allowed = path + (next_id + ONE - count, N + ONE - remaining)
    fits = (LAST + ONE + ONE - count, USED + N + ONE - capacity)
    entails(allowed, (*fits, N - INT_MAX), "handle, length or terminator out of bounds")
    entails(path + fits, allowed, "request with enough space rejected")

    new = names["id"] = signed(decl(body[6], "id"), names, allowed)
    require(decl(body[7], "width") == ("cast", "int", "n"), "checked length cast")
    names["width"] = N
    end = names["end"] = signed(decl(body[8], "end"), names, allowed)
    entails(allowed, (new - next_id, next_id - new, ONE - new, new + ONE - count,
            end - USED - N, USED + N - end, USED + ONE - end, end + ONE - capacity),
            "new id or payload bounds")
    # Quantify over any old entry (including handle zero). Neither the new
    # row nor the copied payload and its terminator can overwrite it.
    old = allowed + (ZERO - ID, ID - LAST, ZERO - OFF, ZERO - LEN, OFF + LEN + ONE - USED)
    entails(old, (ID + ONE - new, OFF + LEN + ONE - USED, OFF + LEN + ONE - end),
            "existing entry overwritten")
    require(term(body[9]) == ("call", "memmove", ("+", "cl_pool", "cl_used"), "s", "n")
            and store(body[10], ("at", "cl_pool", "end")) == 0
            and store(body[11], ("at", "cl_off", "id")) == "cl_used"
            and store(body[12], ("at", "cl_len", "id")) == "width", "copy and entry metadata")
    used = signed(store(body[13], "cl_used"), names, allowed)
    entails(allowed, (used - end - ONE, end + ONE - used, used - capacity, USED + ONE - used),
            "new immutable prefix")
    # The probe found no match. Filling just its first empty slot adds one
    # distinct entry and cannot open a gap on any earlier probe chain.
    require(store(body[14], ("at", "cl_map", "h")) == "id"
            and store(body[15], "cl_last") == "id", "publish completed entry")
    returns(body[16], "id")


def prove_intern(functions, count, capacity, buckets):
    writer, adapter = functions["cl_intern"], functions["cl_s"]
    text_signature(writer, "V", [("s", "const char *"), ("n", "size_t")])
    text_signature(adapter, "V", [("s", "const char *")])
    body = block(writer.body, 17)
    scan(body)
    probe(body[4])
    probe_bounds(count, capacity, buckets)
    append(body, count, capacity)
    returns(block(adapter.body, 1)[0], ("call", "cl_intern", "s", ("call", "strlen", "s")))
    # Cell invariant: zero or the immutable table handle of this literal.
    # cl_s establishes the second case. Further appends preserve it.
    literal = functions["cl_literal"]
    text_signature(literal, "V", [("slot", "V *"), ("s", "const char *")])
    branch, result = block(literal.body, 2)
    cached = ("*", "slot")
    require(isinstance(branch, c.If) and not branch.iffalse and term(branch.cond) == ("!", cached)
            and store(branch.iftrue, cached) == ("call", "cl_s", "s"), "literal first use")
    returns(result, cached)
