"""Check the two native literal transducers on their actual C syntax trees.

Every transition is decided on the full byte alphabet. Linear induction
then covers all prefix lengths, including a zero byte after a final backslash.
The decoder receives the contents between delimiters. Only its output,
not the number of input bytes, is limited to 4096.
"""
from functools import lru_cache
from operator import eq, ne, lt, le, gt, ge


_COMMON = ["immutable NUL-terminated cl_ptr payload in the private table",
           "ASCII execution characters and 8-bit unsigned or two's-complement char"]
STRING_ASSUMPTIONS = {
    "z_quote": [*_COMMON, "capture storage disjoint from literals and the text pool",
                "cl_write consumes the specified bytes in order or terminates"],
    "z_decode": [*_COMMON, "sequential cl_intern on the initialized buffer prefix"],
}

# Exact spelling of the five escapes in a quoted payload.
ESCAPES = {9: b"\\t", 10: b"\\n", 13: b"\\r", 34: b'\\"', 92: b"\\\\"}
LIMIT = 4096
ALPHABET = frozenset(range(256))


def literal(node, kind):
    """Read only narrow ASCII C literals with unambiguous one-byte escapes."""
    from pycparser import c_ast as c
    from prove_runtime import require
    mark = "'" if kind == "char" else '"'
    require(isinstance(node, c.Constant) and node.type == kind and len(node.value) >= 2
            and node.value[0] == node.value[-1] == mark, "narrow C literal")
    text = node.value[1:-1]
    out = bytearray()
    i = 0
    while i < len(text):
        ch = text[i]
        if ch == "\\":
            i += 1
            codes = {"n": 10, "r": 13, "t": 9, '"': 34, "\\": 92}
            require(i < len(text) and text[i] in codes, "C literal escape")
            out.append(codes[text[i]])
        else:
            require(ch != mark and 32 <= ord(ch) < 127, "unexpected C literal byte")
            out.append(ord(ch))
        i += 1
    require(kind != "char" or len(out) == 1, "single-byte character")
    return bytes(out)


def predicate(node, current):
    """Set of bytes satisfying a side-effect-free C branch condition."""
    from pycparser import c_ast as c
    from prove_intern import term
    from prove_runtime import decimal, require
    require(isinstance(node, c.BinaryOp), "byte comparison")
    if node.op in ("&&", "||"):
        a, b = predicate(node.left, current), predicate(node.right, current)
        return a & b if node.op == "&&" else a | b
    comparisons = {"==": eq, "!=": ne, "<": lt, "<=": le, ">": gt, ">=": ge}
    require(node.op in comparisons and term(node.left) == current
            and isinstance(node.right, c.Constant), "compare the current byte")
    value = decimal(node.right) if node.right.type == "int" else literal(node.right, "char")[0]
    return {b for b in ALPHABET if comparisons[node.op](b, value)}


def write(node):
    """A fixed span of literal bytes or one byte at the current cursor."""
    from pycparser import c_ast as c
    from prove_intern import term
    from prove_runtime import call_args, decimal, require
    data, width = call_args(node, "cl_write", 2)
    if isinstance(data, c.Cast):
        require(term(data) == ("cast", "const char *", "s") and decimal(width) == 1,
                "quote must copy only the current byte")
        return None
    value = literal(data, "string")
    require(decimal(width) == len(value) and len(value) in (1, 2), "quote literal span")
    return value


def dispatch(node, states, quoting):
    """Map each input byte to emitted bytes or the decoded integer.

    An absent byte denotes a nonreturning trap. Comparisons read the
    original cursor in the emitter and the current value of c in the decoder.
    """
    from pycparser import c_ast as c
    from prove_runtime import call_args, identifier, require
    if isinstance(node, c.Compound):
        for stmt in node.block_items or ():
            states = dispatch(stmt, states, quoting)
        return states
    if isinstance(node, c.If):
        test = predicate(node.cond, ("*", "s") if quoting else "c")
        yes, no = {}, {}
        for key, value in states.items():
            current = key if quoting else value
            branch = yes if current in test else no
            branch[key] = value
        yes = dispatch(node.iftrue, yes, quoting)
        if node.iffalse is not None:
            no = dispatch(node.iffalse, no, quoting)
        return {**yes, **no}
    if isinstance(node, c.Return):
        message, = call_args(node.expr, "cl_stop", 1)
        expected = b"invalid text character" if quoting else b"invalid escape"
        require(literal(message, "string") == expected and (not quoting or not any(states.values())),
                "trap before emitting an invalid byte")
        return {}
    if quoting:
        chunk = write(node)
        return {b: prefix + (bytes([b]) if chunk is None else chunk) for b, prefix in states.items()}
    require(isinstance(node, c.Assignment) and node.op == "=" and identifier(node.lvalue, "c"),
            "escape assignment")
    decoded = literal(node.rvalue, "char")[0]
    return dict.fromkeys(states, decoded)


def quote(fn):
    from pycparser import c_ast as c
    from prove_intern import block, decl, term
    from prove_runtime import require, text_signature
    text_signature(fn, "V", [("x", "V")])
    pointer, opening, loop, closing = block(fn.body, 4)
    require(decl(pointer, "s", "const unsigned char *") ==
            ("cast", "const unsigned char *", ("call", "cl_ptr", "x")), "quote input")
    require(write(opening) == b'"' and isinstance(closing, c.Return)
            and write(closing.expr) == b'"', "quote delimiters and result")
    require(isinstance(loop, c.For) and loop.init is None and term(loop.cond) == ("*", "s")
            and term(loop.next) == ("p++", "s"), "quote cursor")
    emitted = dispatch(loop.stmt, dict.fromkeys(range(1, 256), b""), True)
    expected = {b: ESCAPES.get(b, bytes([b])) for b in range(1, 256) if b >= 32 or b in ESCAPES}
    require(emitted == expected, "quote byte mapping or rejection")


def decode(fn):
    from pycparser import c_ast as c
    from prove_intern import block, decl, returns, store, term
    from prove_runtime import decimal, require, text_signature, text_type, trap_guard
    text_signature(fn, "V", [("raw", "V")])
    pointer, buf, length, loop, result = block(fn.body, 5)
    require(decl(pointer, "s", "const char *") == ("call", "cl_ptr", "raw"), "decode input")
    require(isinstance(buf, c.Decl) and buf.name == "buf" and not buf.storage and buf.init is None
            and isinstance(buf.type, c.ArrayDecl) and text_type(buf.type.type) == "unsigned char"
            and decimal(buf.type.dim) == LIMIT and decl(length, "n", "size_t") == 0,
            "decode buffer or initial length")
    require(isinstance(loop, c.While) and term(loop.cond) == ("*", "s"), "decode cursor")
    first, guard, slash, append = block(loop.stmt, 4)
    read = ("cast", "unsigned char", ("*", ("p++", "s")))
    require(decl(first, "c") == read, "decode first byte")
    require(term(trap_guard(guard, True)) == ("||", ("<", "c", 32), (">=", "n", ("sizeof", "buf"))),
            "reject control bytes or exhausted decoder before any store")
    require(literal(guard.iftrue.expr.args.exprs[0], "string") == b"invalid string literal",
            "decoder failure message")
    require(isinstance(slash, c.If) and slash.iffalse is None and predicate(slash.cond, "c") == {92},
            "escape prefix")
    second, cases = block(slash.iftrue, 2)
    require(store(second, "c") == read, "decode escape byte")
    decoded = dispatch(cases, {b: b for b in ALPHABET}, False)
    require(decoded == {pair[1]: b for b, pair in ESCAPES.items()}, "escape mapping or rejection")
    # In particular NUL after a trailing backslash cannot reach the store.
    # The unescaped branch copies c in [32,255] without signed narrowing.
    require(store(append, ("at", "buf", ("p++", "n"))) == ("cast", "unsigned char", "c"),
            "append one decoded byte")
    returns(result, ("call", "cl_intern", ("cast", "const char *", "buf"), "n"))


@lru_cache(maxsize=1)
def induction(capacity):
    """i bytes consumed, n produced, and input length L excluding its NUL."""
    from prove_runtime import ONE, OFF, LEN, POS, N, entails
    zero, cap, limit = ONE.times(0), ONE.times(capacity), ONE.times(LIMIT)
    size_max = ONE.times((1 << 32) - 1)
    table = (zero - OFF, zero - LEN, OFF + LEN + ONE - cap)
    for quoting in (True, False):
        def invariant(i, n):
            cursor = (zero - i, i - LEN)
            if quoting:
                return (*cursor, i + ONE - n, n - i.times(2) - ONE)
            return (*cursor, zero - n, n - limit, n - i, i - n.times(2))

        entails(table, invariant(zero, ONE if quoting else zero), "initial text prefix")
        head = table + invariant(POS, N)
        entails(head, (zero - OFF - POS, OFF + POS + ONE - cap), "loop condition reads through NUL")
        active = head + (POS + ONE - LEN,)
        if quoting:
            # Opening and closing delimiters each use one byte. cl_write
            # may fail, but each successful write extends the exact prefix.
            steps = ((1, 1), (1, 2))
            entails(head + (LEN - POS,), (LEN + ONE + ONE - (N + ONE),
                    N + ONE - (LEN + ONE).times(2), N + ONE - size_max), "quoted length")
        else:
            # *s++ after a backslash can read the NUL. The resulting pointer
            # may be one past the pool, but that case traps immediately.
            entails(active, (OFF + POS + ONE + ONE - cap,), "escape read and post-increment")
            # A terminator exits before the capacity test, so a full valid
            # prefix is accepted. A further token cannot fit another byte.
            entails(active + (limit - N,), (N - limit,), "trap only at the end of the buffer")
            active += (N + ONE - limit,)
            steps = ((1, 1), (2, 1))
            entails(active, (zero - N, N + ONE - limit, N + ONE - size_max), "decoder store and increment")
            entails(head + (LEN - POS,), (zero - N, N - limit, N - LEN), "initialized intern span")
        for consumed, produced in steps:
            after = POS + ONE.times(consumed)
            # A successful escape required a nonzero second byte.
            path = active + ((after - LEN,) if consumed == 2 else ())
            entails(path, (*invariant(after, N + ONE.times(produced)), LEN - after + ONE - (LEN - POS)),
                    "preserve the text prefix bounds and decrease the unread length")


def prove_strings(functions, capacity):
    from prove_runtime import require, text_signature
    require(isinstance(capacity, int) and 2 <= capacity < 1 << 31, "string pool extent")
    for name in ("cl_write", "cl_intern"):
        text_signature(functions[name], "V", [("s", "const char *"), ("n", "size_t")])
    text_signature(functions["cl_ptr"], "const char *", [("id", "V")])
    quote(functions["z_quote"])
    decode(functions["z_decode"])
    induction(capacity)
