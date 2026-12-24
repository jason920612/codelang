"""Check the native output stream's transitions over completed sequential calls.

An active capture owns capacity+1 bytes with a live prefix of written bytes.
In idle and streaming states the pointer is null and the counters may be stale.
The cache alone arms a positive body limit or resets it after a body. A spill
sets it negative to prevent a second capture of an already emitted prefix.
Termination on a failed allocation or write has no successor in this model.
"""

CAPTURE_ASSUMPTIONS = {
    "z_capture": ["sequential private capture state", "size_t at least 32 bits",
                  "standard malloc", "cache arms a size_t body limit only while idle"],
    "cl_write": ["sequential capture invariant", "size_t at least 32 bits",
                 "s is a valid stable n-byte source disjoint from capture storage",
                 "standard fwrite, realloc, memcpy and free without reentry",
                 "positive body limit fits size_t and is unchanged during capture"],
    "cl_take_capture": ["sequential capture invariant", "caller takes exclusive ownership on success"],
    "z_finish": ["cl_take_capture postcondition", "cl_intern copies or finds immutable text",
                 "standard free"],
}


def bounds(capacity, initial, factor):
    """Discharge the arithmetic of the checked operations, including Win32."""
    from prove_runtime import ONE, LEN as w, LAST as room, POS as limit, N as n, entails, require

    # Largest admissible STR_BYTES is a positive C enum constant. Use just
    # the portable lower bound on SIZE_MAX for allocation and growth. A
    # direct write may have n much larger than this bound on a wider host.
    require(type(capacity) is int and 1 <= capacity < 2**31
            and type(initial) is int and type(factor) is int, "capture capacities")
    zero, size, cap = ONE.times(0), ONE.times(2**32 - 1), ONE.times(capacity)
    ceiling = ONE.times(max(initial, factor * (capacity - 1)))

    def invariant(used, space):
        return (zero - used, used - cap, ONE - space, space - ceiling, used - space)

    start = ONE.times(initial)
    entails((), (*invariant(zero, start), start + ONE - size), "initial allocation")
    active = invariant(w, room)
    entails(active, (room + ONE - size, w + ONE - (room + ONE)),
            "readable prefix and writable terminator")

    # Only the active, positive-limit branch performs the unsigned cast
    # and subtraction. w <= limit holds initially and on each retained
    # write. After a spill both fwrite calls use their own original count.
    request = active + (zero - n,)
    armed = request + (ONE - limit, w - limit)
    left = limit - w
    entails(armed, (zero - left, left - limit), "body limit subtraction")
    end = w + n
    entails(armed + (left + ONE - n,), (limit + ONE - end, w - room),
            "spill only on excess and only a readable prefix")
    entails(armed + (n - left,), (end - limit,), "preserve active body limit")

    # No machine addition of n has occurred so far. Check the capacity
    # subtraction first, then the two additions in the if and while tests.
    remaining = cap - w
    entails(request, (zero - remaining, remaining - size), "remaining capture space")
    fits = request + (n - remaining,)
    entails(fits, (end - cap, end - size, w - end), "capture length overflow")
    entails(request + (remaining + ONE - n,), (cap + ONE - end,), "premature rejection")

    # The old allocation is untouched during the loop. Every body step
    # preserves the numeric invariant and decreases max(0,end-room).
    # At exit the new allocation retains the entire old live prefix.
    step = fits + (room + ONE - end,)
    grown = room.times(factor)
    entails(step, (*invariant(w, grown), grown + ONE - size,
                   ONE - (end - room), (end - grown) + ONE - (end - room)),
            "growth overflow or missing progress")
    done = fits + (end - room,)
    entails(done, (*invariant(end, room), room + ONE - size,
                   w + ONE - (room + ONE), end + ONE - (room + ONE)),
            "append or final NUL outside allocation")


def mutable_string(t):
    from pycparser import c_ast as c
    from prove_runtime import text_type

    return isinstance(t, c.PtrDecl) and not t.quals and text_type(t.type) == "char"


def void_function(fn, pointer=False):
    from pycparser import c_ast as c
    from prove_runtime import require, text_type

    sig = fn.decl.type
    require(fn.decl.storage == ["static"] and not fn.decl.funcspec and not fn.param_decls
            and isinstance(sig, c.FuncDecl) and sig.args and len(sig.args.params) == 1
            and isinstance(sig.args.params[0], c.Typename)
            and text_type(sig.args.params[0].type) == "void"
            and (mutable_string(sig.type) if pointer else text_type(sig.type) == "V"),
            fn.decl.name + " signature")


def detach(node):
    from pycparser import c_ast as c
    from prove_runtime import identifier, require, text_type

    require(isinstance(node, c.Assignment) and node.op == "="
            and identifier(node.lvalue, "cl_capture"), "detach capture")
    # The checker omits system headers. Accept the unexpanded macro as
    # well as C's integer zero and the common ((void *)0) expansion.
    null = node.rvalue
    if identifier(null, "NULL"):
        return
    if isinstance(null, c.Cast):
        t = null.to_type.type
        require(isinstance(t, c.PtrDecl) and not t.quals and text_type(t.type) == "void",
                "NULL cast")
        null = null.expr
    require(isinstance(null, c.Constant) and null.type == "int" and null.value == "0",
            "null capture pointer")


def capture_start(fn):
    from prove_intern import block, returns, store, term
    from prove_runtime import require, trap_guard

    void_function(fn)
    guard, size, reset, allocation, failure, result = block(fn.body, 6)
    require(term(trap_guard(guard, True)) == ("||", "cl_capture", ("<", "cl_body_limit", 0)),
            "capture already active or streamed")
    initial = store(size, "cl_capacity")
    require(store(reset, "cl_written") == 0
            and store(allocation, "cl_capture") == ("call", "malloc", ("+", "cl_capacity", 1))
            and term(trap_guard(failure, True)) == ("!", "cl_capture"), "capture allocation")
    returns(result, 0)
    return initial


def capture_write(fn):
    from pycparser import c_ast as c
    from prove_intern import block, returns, store, term
    from prove_runtime import require, text_signature, trap_guard

    text_signature(fn, "V", [("s", "const char *"), ("n", "size_t")])
    spill, direct, guard, grow, copy, advance, result = block(fn.body, 7)

    def branch(node, condition, length):
        require(isinstance(node, c.If) and not node.iffalse and term(node.cond) == condition,
                "capture branch")
        return block(node.iftrue, length)

    def output(node, source, length):
        call = ("call", "fwrite", source, 1, length, "stdout")
        require(term(trap_guard(node, True)) == ("!=", call, length), "complete stream write")

    armed = ("&&", "cl_capture", (">", "cl_body_limit", 0))
    left = ("-", ("cast", "size_t", "cl_body_limit"), "cl_written")
    flush, release, clear, mark = branch(spill, ("&&", armed, (">", "n", left)), 4)
    output(flush, "cl_capture", "cl_written")
    require(term(release) == ("call", "free", "cl_capture"), "release streamed prefix")
    detach(clear)
    require(store(mark, "cl_body_limit") == ("-", 1), "mark streamed body")
    output_call, leave = branch(direct, ("!", "cl_capture"), 2)
    output(output_call, "s", "n")
    returns(leave, 0)

    require(term(trap_guard(guard, True)) == (">", "n", ("-", "STR_BYTES", "cl_written")),
            "limit before length addition")
    require(isinstance(grow, c.If) and not grow.iffalse, "capture growth")
    loop, allocate, failure = block(grow.iftrue, 3)
    require(isinstance(loop, c.While), "repeat growth to fit")
    for cond in (grow.cond, loop.cond):
        require(term(cond) in ((">", ("+", "cl_written", "n"), "cl_capacity"),
                               (">", ("+", "n", "cl_written"), "cl_capacity")),
                "growth threshold")
    factor = store(loop.stmt, "cl_capacity", "*=")
    require(store(allocate, "cl_capture") == ("call", "realloc", "cl_capture", ("+", "cl_capacity", 1))
            and term(trap_guard(failure, True)) == ("!", "cl_capture"), "grow or terminate")
    require(term(copy) == ("call", "memcpy", ("+", "cl_capture", "cl_written"), "s", "n")
            and store(advance, "cl_written", "+=") == "n", "append exact span")
    returns(result, 0)
    return factor


def transfer(take, finish):
    from pycparser import c_ast as c
    from prove_intern import block, decl, returns, store, term
    from prove_runtime import identifier, require, trap_guard

    def local(node):
        require(isinstance(node, c.Decl) and not node.storage and node.name == "s"
                and mutable_string(node.type), "owned local capture")
        return node.init

    void_function(take, pointer=True)
    guard, save, terminate, clear, result = block(take.body, 5)
    require(term(trap_guard(guard, False)) == ("!", "cl_capture")
            and identifier(local(save), "cl_capture")
            and store(terminate, ("at", "s", "cl_written")) == 0, "terminate live prefix")
    detach(clear)
    returns(result, "s")

    # cl_written remains valid after the pointer is detached. The intern
    # proof yields a table handle independent of s before its sole free.
    void_function(finish)
    acquire, save, release, result = block(finish.body, 4)
    call = local(acquire)
    require(isinstance(call, c.FuncCall) and identifier(call.name, "cl_take_capture")
            and call.args is None and decl(save, "result", "V") == ("call", "cl_intern", "s", "cl_written")
            and term(release) == ("call", "free", "s"), "intern before releasing ownership")
    returns(result, "result")


def prove_capture(functions, capacity):
    initial = capture_start(functions["z_capture"])
    factor = capture_write(functions["cl_write"])
    transfer(functions["cl_take_capture"], functions["z_finish"])
    bounds(capacity, initial, factor)
