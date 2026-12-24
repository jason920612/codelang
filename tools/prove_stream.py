"""C11 rules for callers of the checked text table and capture operations.

All handles pass through cl_ptr before use. The file rules model completed
calls to the standard library, including short reads and error indicators.
No conclusions about the provenance or future contents of a file follow.
"""

STREAM_ASSUMPTIONS = {
    "cl_stop": ["valid NUL-terminated message", "standard stderr and terminating exit"],
    "cl_enter": ["sequential private depth initialized to zero", "cl_stop terminates"],
    "cl_leave": ["sequential private depth initialized to zero", "cl_stop terminates"],
    "z_read": ["cl_ptr and cl_intern preconditions", "standard binary file I/O, memchr and exit"],
    "z_number": ["cl_ptr preconditions", "standard strtoll and errno in the C locale"],
    "z_matchFile": ["cl_ptr and cl_take_capture preconditions", "standard binary file I/O, memcmp, free and exit"],
    "z_put": ["cl_ptr and cl_write preconditions", "immutable text table"],
    "z_num": ["standard snprintf in the C locale", "cl_write preconditions"],
    "z_warn": ["cl_ptr preconditions", "standard stderr, output status ignored"],
    "z_warnNum": ["standard stderr, output status ignored"],
    "z_failAt": ["hosted main argc and argv unchanged", "cl_ptr preconditions", "standard stderr and exit"],
}


def check_put(f):
    from pycparser import c_ast as c
    from prove_runtime import call_args, identifier, require, text_signature, text_type
    text_signature(f, "V", [("x", "V")])
    body = f.body.block_items
    require(body and len(body) == 2 and isinstance(body[0], c.Decl) and body[0].name == "s"
            and not body[0].storage and text_type(body[0].type) == "const char *"
            and isinstance(body[1], c.Return), "z_put body")
    x, = call_args(body[0].init, "cl_ptr", 1)
    s, size = call_args(body[1].expr, "cl_write", 2)
    require(identifier(x, "x") and identifier(s, "s") and isinstance(size, c.Cast)
            and text_type(size.to_type.type) == "size_t" and isinstance(size.expr, c.ArrayRef)
            and identifier(size.expr.name, "cl_len") and identifier(size.expr.subscript, "x"),
            "z_put must read the validated length")


def prove_stream(functions, capacity):
    from pycparser import c_ast as c
    from prove_runtime import (ONE, LEN, POS, MAX, MIN, call_args, decimal, entails, identifier,
                               require, text_signature, text_type, trap_guard)
    from prove_intern import block, decl, returns, store, term

    def body(name, args, length):
        f = functions[name]
        text_signature(f, "V", [(a, "V") for a in args])
        return block(f.body, length)

    def branch(node, expected):
        require(isinstance(node, c.If) and not node.iffalse and term(node.cond) == expected,
                "stream branch")
        return node.iftrue

    def local(d, name, kind, storage=()):
        require(isinstance(d, c.Decl) and d.name == name and d.storage == list(storage)
                and not d.funcspec and not d.quals and not d.align, "stream declaration " + name)
        t = d.type
        require(isinstance(t, kind) and not getattr(t, "quals", []) and not getattr(t, "dim_quals", []),
                "stream type " + name)
        return t

    def array(d, name, element, storage=()):
        t = local(d, name, c.ArrayDecl, storage)
        require(text_type(t.type) == element and d.init is None, "stream array " + name)
        return t.dim

    def pointer(d, name, kind):
        require(text_type(local(d, name, c.PtrDecl).type) == kind, "stream pointer " + name)
        return d.init

    def literal(node, spelling, kind="string"):
        require(isinstance(node, c.Constant) and node.type == kind and node.value == spelling,
                "stream literal " + spelling)

    def formatted(node, fmt, *values):
        out, pattern, *args = call_args(node, "fprintf", 2 + len(values))
        literal(pattern, fmt)
        require(identifier(out, "stderr") and tuple(map(term, args)) == values, "diagnostic arguments")

    def text(name):
        return ("call", "cl_ptr", name)

    halt = functions["cl_stop"]
    text_signature(halt, "V", [("message", "const char *")])
    report, stop = block(halt.body, 2)
    formatted(report, r'"runtime: %s\n"', "message")
    require(term(stop) == ("call", "exit", 1), "cl_stop must terminate")

    # Depth is private and zero initialized. Every successful increment
    # and decrement preserves 0..384, even with an unmatched leave.
    entry = functions["cl_enter"]
    sig = entry.decl.type
    require(entry.decl.storage == ["static"] and isinstance(sig, c.FuncDecl) and sig.args
            and text_type(sig.type) == "void" and len(sig.args.params) == 1
            and isinstance(sig.args.params[0], c.Typename) and text_type(sig.args.params[0].type) == "void",
            "cl_enter signature")
    guard, step = block(entry.body, 2)
    require(term(trap_guard(guard, False)) == (">=", "cl_depth", 384) and term(step) == ("++", "cl_depth"),
            "depth increment")
    guard, step, result = body("cl_leave", ["x"], 3)
    require(term(trap_guard(guard, True)) == ("<=", "cl_depth", 0) and term(step) == ("--", "cl_depth"),
            "depth decrement")
    returns(result, "x")
    limit = ONE.times(384)
    zero = ONE.times(0)
    entails((zero-POS, POS+ONE-limit), (zero-(POS+ONE), POS+ONE-limit), "depth overflow")
    entails((ONE-POS, POS-limit), (ONE-POS, POS-ONE-limit), "depth underflow")

    # Check each variadic argument against its format. cl_ptr supplies a
    # readable string and hosted argv[2] exists exactly when argc > 2.
    check_put(functions["z_put"])
    out, done = body("z_warn", ["x"], 2)
    require(term(out) == ("call", "fputs", text("x"), "stderr"), "warning text")
    returns(done, 0)
    out, done = body("z_warnNum", ["x"], 2)
    formatted(out, '"%lld"', "x")
    returns(done, 0)
    prefix, report, stop = body("z_failAt", ["line", "code", "detail"], 3)
    stream, fmt, filename, line = call_args(branch(prefix, "line"), "fprintf", 4)
    literal(fmt, '"%s:%lld: "')
    require(identifier(stream, "stderr") and identifier(line, "line") and isinstance(filename, c.TernaryOp)
            and term(filename.cond) == (">", "cl_ac", 2) and term(filename.iftrue) == ("at", "cl_av", 2),
            "diagnostic argument bounds")
    literal(filename.iffalse, '"input"')
    formatted(report, r'"%s %s\n"', text("code"), text("detail"))
    require(term(stop) == ("call", "exit", 1), "diagnostic must terminate")

    # strtoll writes an end pointer into the original terminated span.
    # Zero consumed characters, trailing bytes and range errors all fail.
    s, end, reset, value, guard, result = body("z_number", ["id"], 6)
    require(decl(s, "s", "const char *") == text("id") and pointer(end, "end", "char") is None
            and store(reset, "errno") == 0 and decl(value, "x", "V") == ("call", "strtoll", "s", ("&", "end"), 10)
            and term(trap_guard(guard, True)) == ("||", ("||", "errno", ("==", "end", "s")), ("*", "end")),
            "decimal input")
    returns(result, "x")

    # Decimal expansion includes the sign of MIN and the trailing NUL.
    buf, length, guard, result = body("z_num", ["x"], 4)
    size = decimal(array(buf, "text", "char"))
    require(size > max(len(str(MIN)), len(str(MAX))), "decimal storage")
    local(length, "n", c.TypeDecl)
    require(text_type(length.type) == "int", "decimal length")
    dest, count, fmt, value = call_args(length.init, "snprintf", 4)
    literal(fmt, '"%lld"')
    cast = ("cast", "size_t", "n")
    require(identifier(dest, "text") and term(count) == ("sizeof", "text") and identifier(value, "x")
            and term(trap_guard(guard, True)) == ("||", ("<", "n", 0), (">=", cast, ("sizeof", "text"))),
            "decimal output span")
    returns(result, ("call", "cl_write", "text", cast))

    def opened(d, failure, name, path):
        src, mode = call_args(pointer(d, name, "FILE"), "fopen", 2)
        literal(mode, '"rb"')
        report, stop = block(branch(failure, ("!", name)), 2)
        require(term(src) == text(path) and term(report) == ("call", "perror", text(path))
                and term(stop) == ("call", "exit", 2), "binary file open")

    def closed(status, close, file):
        require(decl(status, "bad") == ("call", "ferror", file)
                and store(branch(close, ("call", "fclose", file)), "bad") == 1, "file error handling")

    # Read one byte beyond the source limit. Only initialized bytes from
    # the completed read can reach memchr and then the immutable table.
    f, failure, buf, length, status, close, guard, result = body("z_read", ["name"], 8)
    opened(f, failure, "f", "name")
    require(term(array(buf, "bytes", "char", ["static"])) == ("+", ("*", 1024, 1024), 1)
            and decl(length, "n", "size_t") == ("call", "fread", "bytes", 1, ("sizeof", "bytes"), "f"),
            "bounded source read")
    closed(status, close, "f")
    require(term(trap_guard(guard, True)) == ("||", ("||", "bad", ("==", "n", ("sizeof", "bytes"))),
            ("call", "memchr", "bytes", 0, "n")), "source length or NUL check")
    returns(result, ("call", "cl_intern", "bytes", "n"))

    # Loop invariant: [0,pos) matched and pos <= cl_written. A short
    # read cannot reach memcmp. The remaining length strictly decreases
    # on every continuing step. One owner releases the span after the scan.
    f, failure, buf, start, scratch, flag, loop, tail, status, close, release, bad, result = body(
        "z_matchFile", ["path"], 13)
    opened(f, failure, "file", "path")
    take = pointer(buf, "expected", "char")
    require(isinstance(take, c.FuncCall) and identifier(take.name, "cl_take_capture") and take.args is None
            and decl(start, "pos", "size_t") == 0 and decl(flag, "match") == 1, "baseline acquisition")
    width = ONE.times(decimal(array(scratch, "block", "unsigned char")))
    require(width[0] > 0 and isinstance(loop, c.While) and term(loop.cond) == ("<", "pos", "cl_written"),
            "baseline loop")
    amount, clip, compare, advance = block(loop.stmt, 4)
    extent = ("sizeof", "block")
    require(decl(amount, "n", "size_t") == ("-", "cl_written", "pos")
            and store(branch(clip, (">", "n", extent)), "n") == extent, "baseline block size")
    read = ("call", "fread", "block", 1, "n", "file")
    different = ("call", "memcmp", "block", ("+", "expected", "pos"), "n")
    clear, leave = block(branch(compare, ("||", ("!=", read, "n"), different)), 2)
    require(store(clear, "match") == 0 and isinstance(leave, c.Break)
            and store(advance, "pos", "+=") == "n", "baseline comparison")
    remaining = LEN - POS
    for n, test in ((width, width + ONE - remaining), (remaining, remaining - width)):
        facts = (zero-POS, ONE-remaining, LEN-ONE.times(capacity), test)
        entails(facts, (ONE-n, n-width, POS+n-LEN, POS+n-ONE.times(2**32-1),
                        remaining-n+ONE-remaining), "baseline comparison span")

    # Once the captured prefix matches, only CR/LF may precede EOF.
    read_byte, skip, end = block(branch(tail, "match"), 3)
    get = ("call", "fgetc", "file")
    require(decl(read_byte, "c") == get and isinstance(skip, c.While) and store(skip.stmt, "c") == get
            and isinstance(skip.cond, c.BinaryOp) and skip.cond.op == "||", "baseline suffix scan")
    for expr, char in ((skip.cond.left, r"'\r'"), (skip.cond.right, r"'\n'")):
        require(isinstance(expr, c.BinaryOp) and expr.op == "==" and identifier(expr.left, "c"),
                "baseline line ending")
        literal(expr.right, char, "char")
    require(store(end, "match") == ("==", "c", "EOF"), "baseline end")
    closed(status, close, "file")
    require(term(release) == ("call", "free", "expected"), "baseline release")
    report, stop = block(branch(bad, "bad"), 2)
    formatted(report, r'"%s: baseline read failed\n"', text("path"))
    require(term(stop) == ("call", "exit", 2), "baseline failure")
    returns(result, "match")
