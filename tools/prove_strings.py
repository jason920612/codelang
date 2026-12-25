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



# Checked C strings occupy one fixed object. The caller proves that
# the payloads fit before calling this helper, including nested joins.
TEXT_HEADER = """#ifndef CL_STRING_DEFINED
#define CL_STRING_DEFINED
struct cl_string { char data[4097]; };
#endif
"""
JOIN_PREFIX = TEXT_HEADER + "#ifndef CL_JOIN_DEFINED\n#define CL_JOIN_DEFINED\n"


def join_induction():
    """A and B exclude the first zero. POS is the active source cursor."""
    from prove_runtime import ONE, LEN as A, LAST as B, POS, N, entails

    zero, cap = ONE.times(0), ONE.times(LIMIT)
    allowed = (zero - A, zero - B, A + B - cap)
    # Each step copies source[i] to out[base+i]. Earlier destinations
    # remain untouched because n is the first unwritten position.
    for base, length in ((zero, A), (A, B)):
        def prefix(i, n):
            return (zero - i, i - length, n - (base + i), base + i - n,
                    zero - n, n - cap)

        entails(allowed, prefix(zero, base), "initial joined prefix")
        head = allowed + prefix(POS, N)
        entails(head, (zero - POS, POS - length, N - cap), "read through the input terminator")
        # If a source byte remains, short-circuiting on capacity cannot
        # terminate this loop. Character values are copied without a cast.
        step = head + (POS + ONE - length,)
        entails(step, (N + ONE - cap, POS + ONE - length, N + ONE - ONE.times(32767)),
                "join store and both postincrements")
        entails(step, (*prefix(POS + ONE, N + ONE), length - (POS + ONE) + ONE - (length - POS)),
                "append exactly one byte and decrease the unread suffix")
        for exit_case in (cap - N, length - POS):
            entails(head + (exit_case,), (length - POS, base + length - N, N - (base + length)),
                    "complete the source on either loop exit")
    entails(allowed, (zero - (A + B), A + B + ONE - ONE.times(4097)), "join terminator")


@lru_cache(maxsize=2)
def prove_join(source, module):
    """Recognize the two source-stable copies and prove both loops for all legal lengths."""
    import re
    from pycparser import c_ast as c, c_parser
    from prove_intern import decl, term
    from prove_runtime import decimal, identifier, require, text_type

    require(isinstance(source, str) and source.startswith(JOIN_PREFIX) and source.endswith("\n#endif\n"),
            "join helper layout or preprocessor guards")
    code = source[len(JOIN_PREFIX):-len("#endif\n")]
    # No other directives, comments, escape sequences or preprocessing tokens.
    require(re.fullmatch(r"[A-Za-z0-9 *,_=;+<().\[\]{}&|\n]+", code) is not None, "unexpected join tokens")
    unit = c_parser.CParser().parse(code)
    require(len(unit.ext) == 1 and isinstance(unit.ext[0], c.FuncDef), "one join definition")
    fn = unit.ext[0]

    def value(t):
        return (isinstance(t, c.TypeDecl) and not t.quals and not t.align
                and isinstance(t.type, c.Struct) and t.type.name == "cl_string" and t.type.decls is None)

    sig = fn.decl
    require(sig.name == "cl_text_join" and sig.storage == ["static"] and sig.funcspec == ["inline"]
            and not sig.quals and not sig.align and not fn.param_decls
            and isinstance(sig.type, c.FuncDecl) and value(sig.type.type) and sig.type.args
            and all(isinstance(x, c.Decl) and not x.storage and not x.funcspec and not x.align
                    for x in sig.type.args.params)
            and [(x.name, text_type(x.type)) for x in sig.type.args.params]
            == [("a", "const char *"), ("b", "const char *")], "join value signature")

    body = fn.body.block_items
    require(body and len(body) == (6 if module else 7), "join control flow")
    dest, count, left, right = body[:4]
    require(isinstance(dest, c.Decl) and dest.name == "out" and value(dest.type)
            and not dest.storage and not dest.quals and not dest.funcspec and not dest.align,
            "join output must be a fresh local value")
    init = dest.init
    for _ in range(2):
        require(isinstance(init, c.InitList) and len(init.exprs) == 1, "join initialization")
        init = init.exprs[0]
    require(decimal(init) == 0 and decl(count, "n") == 0, "empty join prefix")

    def write(stmt, index):
        require(isinstance(stmt, c.Assignment) and stmt.op == "=" and isinstance(stmt.lvalue, c.ArrayRef)
                and term(stmt.lvalue.subscript) == index, "join output cursor")
        data = stmt.lvalue.name
        require(isinstance(data, c.StructRef) and data.type == "." and identifier(data.name, "out")
                and identifier(data.field, "data"), "join destination")
        return term(stmt.rvalue)

    for loop, name in ((left, "a"), (right, "b")):
        require(isinstance(loop, c.While) and term(loop.cond) == ("&&", ("<", "n", LIMIT), ("*", name))
                and write(loop.stmt, ("p++", "n")) == ("*", ("p++", name)), "join copy order or extent")
    if not module:
        guard = body[4]
        require(isinstance(guard, c.If) and not guard.iffalse
                and term(guard.cond) == ("||", ("*", "a"), ("*", "b"))
                and isinstance(guard.iftrue, c.FuncCall) and identifier(guard.iftrue.name, "abort")
                and guard.iftrue.args is None, "join overflow guard")
    require(write(body[-2], "n") == 0 and isinstance(body[-1], c.Return)
            and identifier(body[-1].expr, "out"), "joined result and terminator")
    join_induction()


@lru_cache(maxsize=1)
def prove_name_scan():
    """Cursor induction for the three callers of the checked NameStep rule."""
    from prove_runtime import ONE, START, LEN, N, POS, entails

    zero, bound = ONE.times(0), ONE.times(63)
    # START is the absolute offset of the name, N counts accepted bytes.
    # The byte at LEN is the zero sentinel. Source inputs may be 1 MiB.
    stream = (zero - START, START - LEN, LEN - ONE.times(1048576))

    def prefix(n):
        return zero - n, n - bound, START + n - LEN

    entails(stream, prefix(zero), "empty identifier prefix")
    # scanKind selects the source name branch after consuming its first
    # byte. The graph and unit readers start with the empty prefix.
    entails(stream + (START + ONE - LEN,), prefix(ONE), "first source letter")
    head = stream + prefix(N)
    entails(head, (zero - (START + N), START + N - ONE.times(1048576)), "bounded identifier probe")
    # The pinned contract advances only on a nonzero name byte with
    # room remaining. The distance to the 63-byte limit strictly decreases.
    more = head + (START + N + ONE - LEN, N + ONE - bound)
    entails(more, (*prefix(N + ONE), bound - (N + ONE) + ONE - (bound - N)),
            "identifier progress and next probe")
    # A successful stop (-1) requires a nonempty prefix. For a whole
    # graph name only the zero sentinel can stop it successfully.
    done = head + (ONE - N,)
    entails(done, (START + ONE - (START + N), START + N - LEN, N - bound), "nonempty identifier extent")
    entails(done + (LEN - (START + N),), (LEN - START - N, START + N - LEN), "whole quoted identifier")

    # An initial reciprocal skips exactly two bytes. A nonzero factor
    # sign after a name consumes one delimiter and may reach the end,
    # where the next empty name must fail before a slice is taken.
    unit = (zero - LEN, LEN - ONE.times(LIMIT))
    entails(unit + (ONE.times(2) - LEN,), (ONE.times(2) - ONE.times(LIMIT), ONE - LEN),
            "reciprocal prefix reads and initial offset")
    sep = done + unit + (POS - (START + N), START + N - POS, POS + ONE - LEN)
    entails(sep, (ONE - POS, POS + ONE - LEN, POS + ONE - ONE.times(LIMIT),
                  LEN - (POS + ONE) + ONE - (LEN - START)), "unit factor progress")


@lru_cache(maxsize=1)
def prove_member_scan():
    """Induction over the two path cursors, independent of actual path lengths."""
    from prove_runtime import ONE, LEN, N, POS, START, LAST, entails
    zero = ONE.times(0)
    # A bad suffix selects n=0. Otherwise n is the entire decoded length.
    # Invalid bytes leave first=-1 and no subsequent iteration is possible.
    # LAST is the bound returned by memberLength, N is the scan cursor.
    limit = (zero - LEN, LEN - ONE.times(LIMIT), zero - LAST, LAST - LEN)
    head = limit + (zero - N, N - LAST)
    more = head + (N + ONE - LAST,)
    entails(more, (zero - N, N + ONE - LEN, N + ONE - ONE.times(LIMIT), N + ONE - LAST,
                   LAST - (N + ONE) + ONE - (LAST - N)), "member read and progress")
    # On a valid suffix LAST=LEN. A normal loop exit reaches exactly LEN.
    done = head + (LEN - LAST, LAST - N)
    entails(done, (LEN - N, N - LEN), "consumed whole member")
    entails(head + (LAST,), (N,), "bad extension leaves the cursor at zero")
    # POS walks back from the command-line path length, without applying
    # the language's string limit. Both slash tests read the same byte.
    prefix = (zero - START, zero - POS, POS - START)
    prev = POS - ONE
    entails(prefix + (ONE - POS,), (zero - prev, prev + ONE - START, prev - START,
            prev + ONE - POS), "directory read and progress")
    # A successful separator probe at LAST returns precisely LAST+1
    # bytes, keeping the separator and dropping all bytes after it.
    entails(prefix + (ONE - POS, LAST - prev, prev - LAST),
            (zero - LAST, LAST + ONE - START, POS - LAST - ONE, LAST + ONE - POS),
            "directory prefix includes the final separator")


@lru_cache(maxsize=1)
def prove_adjacent():
    """Two spans of one byte sequence meeting at POS form the outer span."""
    from prove_runtime import ONE, LEN, START, LAST, POS, N, entails

    zero, cap = ONE.times(0), ONE.times(LIMIT)
    valid = (zero - START, START - POS, POS - LAST, LAST - LEN, LEN - cap)
    left, right, total = POS - START, LAST - POS, LAST - START
    entails(valid, (zero - left, zero - right, total - cap, left + right - total, total - (left + right)),
            "adjacent span lengths and capacity")
    # For any output byte N, select its local index in the appropriate
    # operand. Equal sources give the same byte at identical coordinates.
    output = valid + (zero - N, N + ONE - total)
    for condition, base, index, size in ((N + ONE - left, START, N, left),
                                         (left - N, POS, N - left, right)):
        src = base + index
        dst = START + N
        entails(output + (condition,), (zero - index, index + ONE - size, zero - src,
                src + ONE - LEN, src - dst, dst - src), "exact adjacent span byte")
    entails(valid + (POS + ONE - LAST,), (left + ONE - total,), "proper prefix with a nonempty suffix")
    entails(valid + (LAST - POS,), (total - left, left - total), "empty suffix preserves equality")


@lru_cache(maxsize=1)
def prove_width_grouping():
    """Regroup checked lengths with a bounded offset, preserving both enclosures."""
    from prove_runtime import ONE, START, LAST, POS, N, LEN, OFF, entails

    zero, cap = ONE.times(0), ONE.times(LIMIT)
    # START and LAST represent byte counts. POS is the fixed operand.
    domain = (zero - START, START - cap, zero - LAST, LAST - cap, ONE - POS, POS - cap)
    subtotal = START + LAST
    grouped = subtotal + POS
    for original in ((START + POS) + LAST, (POS + START) + LAST,
                     LAST + (START + POS), LAST + (POS + START)):
        entails(domain, (zero - subtotal, subtotal - cap.times(2),
                         zero - grouped, grouped - cap.times(3), grouped - ONE.times(2147483647),
                         original - grouped, grouped - original), "bounded regrouping of lengths")
        # Either order may have obtained a sharper upper bound. N is
        # the original upper bound and LEN is the regrouped upper bound.
        limits = domain + (original - N, grouped - LEN)
        for bound in (N, LEN):
            entails(limits + (bound - OFF,), (original - OFF, START + POS - OFF,
                    LAST + POS - OFF, subtotal - (OFF - POS)), "combined length and partial sums")


@lru_cache(maxsize=1)
def prove_join_parts():
    """Transport an absolute half-open interval down one checked join."""
    from prove_runtime import ONE, START, LAST, POS, N, LEN, OFF, entails

    zero, cap = ONE.times(0), ONE.times(LIMIT)
    # [START,LAST) belongs to the current node in a root of length LEN.
    # POS is the left length. Its complement is the right length.
    parent = (zero - START, START - LAST, LAST - LEN, LEN - cap,
              zero - POS, POS - (LAST - START))
    cut = START + POS
    entails(parent, (START - cut, cut - LAST, zero - cut, cut - cap),
            "absolute join boundary")
    for base, end, width, offset in ((START, cut, POS, zero),
                                      (cut, LAST, LAST - START - POS, POS)):
        # A hint preserves the invariant but yields no equality. Only
        # matching both endpoints can return this child's exact bytes.
        entails(parent, (zero - base, base - end, end - LEN, end - base - width,
                         width - (end - base)), "joined child bounds and length")
        point = parent + (zero - N, N + ONE - width, OFF - base - N, base + N - OFF)
        index = OFF - START - offset
        entails(point, (zero - OFF, OFF + ONE - LEN, zero - index, index + ONE - width,
                        index - N, N - index), "joined child byte from root coordinate")


@lru_cache(maxsize=1)
def prove_partial_spans():
    """A relative and an absolute span denote the same sequence of bytes."""
    from prove_runtime import ONE, START, LAST, POS, N, LEN, OFF, entails

    zero, cap = ONE.times(0), ONE.times(LIMIT)
    # POS is the checked join boundary. Original endpoint expressions
    # have already passed overflow checks. Only exact cancellation of
    # POS (or the actual end of the join) can produce right coordinates.
    joined = (zero - POS, POS - LEN, LEN - cap)
    for base, width in ((zero, POS), (POS, LEN - POS)):
        local = joined + (zero - START, START - LAST, LAST - width)
        begin, end = base + START, base + LAST
        size = LAST - START
        entails(local, (zero - begin, begin - end, end - LEN, end - cap,
                        end - begin - size, size - (end - begin)),
                "original endpoints and projected length")
        # OFF denotes any actual source position in the original slice.
        byte = local + (zero - N, N + ONE - size, begin + N - OFF, OFF - begin - N)
        index = START + N
        entails(byte, (zero - index, index + ONE - width, zero - OFF, OFF + ONE - LEN,
                       index - (OFF - base), OFF - base - index), "projected byte in the same child")
    entails(joined + (START - POS, POS - LAST), (START - LAST,), "span crosses a join")
    entails(joined + (START - POS, LEN - LAST, LAST - LEN), (START - LAST,), "span reaches join end")


def prove_span(source):
    """Pin every C token before proving the copy loop for arbitrary allowed offsets."""
    from prove_runtime import ONE, LEN, START, LAST, POS, N, entails, require

    # Exact comparison also rules out alternative preprocessing directives.
    require(source == """#ifndef CL_SPAN_DEFINED
#define CL_SPAN_DEFINED
static inline struct cl_string cl_text_span(const char *s, long long start, long long end) {
    struct cl_string out = {{0}};
    int n = 0;
    while (start < end) out.data[n++] = s[start++];
    out.data[n] = 0;
    return out;
}
#endif
""", "unexpected byte span implementation")
    prove_adjacent()
    prove_join_parts()
    prove_partial_spans()
    zero, cap = ONE.times(0), ONE.times(LIMIT)
    # START and LAST are the original endpoints. POS denotes the current
    # value of start. n counts the initialized output excluding the zero.
    domain = (zero - START, START - LAST, LAST - LEN, LEN - cap)

    def prefix(pos, n):
        return (START - pos, pos - LAST, zero - n, n - cap,
                pos - START - n, START + n - pos)

    entails(domain, prefix(START, zero), "initial span prefix")
    head = domain + prefix(POS, N)
    step = head + (POS + ONE - LAST,)
    # out and the input do not alias. Both indices are postincrements:
    # output[N] receives s[START + N] and earlier bytes are unchanged.
    entails(step, (zero - POS, POS + ONE - LEN, zero - N, N + ONE - cap,
                   N + ONE - ONE.times(32767), POS + ONE - cap),
            "span source, destination and C increment ranges")
    entails(step, (*prefix(POS + ONE, N + ONE), LAST - (POS + ONE) + ONE - (LAST - POS)),
            "append exactly the next byte and decrease remaining length")
    entails(head + (LAST - POS,), (LAST - START - N, N - (LAST - START),
            zero - N, N + ONE - ONE.times(4097)), "exact span and terminator")


def prove_strings(functions, capacity):
    from prove_runtime import require, text_signature
    require(isinstance(capacity, int) and 2 <= capacity < 1 << 31, "string pool extent")
    for name in ("cl_write", "cl_intern"):
        text_signature(functions[name], "V", [("s", "const char *"), ("n", "size_t")])
    text_signature(functions["cl_ptr"], "const char *", [("id", "V")])
    quote(functions["z_quote"])
    decode(functions["z_decode"])
    induction(capacity)
