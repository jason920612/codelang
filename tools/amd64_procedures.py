"""Explicitly unverified sequential procedures for the AMD64 backend.

Only clc's validated v2 graph reaches this module. Raw integers are
never interpreted as addresses. Only a verified function's array
parameters may receive an address, formed from a declared, checked view.
"""
from struct import pack

from amd64 import RAX, RCX, RDX, RBP, RSP, RSI, RDI, R8
from native import Program, minimum, scheduled
import pe64

ERRORS = {
    "neg": "subtraction overflow", "+": "addition overflow", "-": "subtraction overflow",
    "*": "multiplication overflow", "/": "invalid division", "%": "invalid remainder",
}
BUILTINS = {
    "arg": 1, "nargs": 0, "len": 1, "byte": 2, "part": 3, "number": 1,
    "put": 1, "num": 1, "read": 1, "capture": 0, "finish": 0, "warn": 1,
    "warnNum": 1, "failAt": 3, "quote": 1, "decode": 1, "matchFile": 1,
    "cacheOpen": 1, "cacheGet": 3, "cachePut": 4, "cacheCommit": 0,
}


def audit_compiler(graph):
    import audit_native
    if BUILTINS != audit_native.BUILTINS:
        raise ValueError("AMD64 builtins differ from the reviewed compiler interface")
    audit_native.check_exemption_history()
    audit_native.audit_graph(graph)


def select(graph, entry):
    if graph["version"] != 2 or any(f["unverified"] for f in graph["functions"]):
        raise ValueError("native procedures require a v2 graph without unverified functions")
    raw = {p["proc"]: p for p in graph["procedures"]}
    if entry not in raw or raw[entry]["args"]:
        raise ValueError("expected a procedure entry without parameters")
    functions = {f["fn"]: f for f in graph["functions"]}
    buffers = dict(graph["buffers"])
    intents = {f["intent"]: name for name, f in functions.items()}
    visited, roots, used = {}, {}, {}
    # Recursion is allowed among procedures. Their frames are on the stack.
    todo = [entry]
    while todo:
        name = todo.pop()
        if name in visited:
            continue
        item = raw[name]
        if item["unverified"] is not True:
            raise ValueError("missing procedure exemption")
        visited[name] = item
        for edge in item["uses"]:
            if edge in raw:
                todo.append(edge)
            elif edge in functions:
                roots[edge] = None
            elif edge in buffers:
                used[edge] = buffers[edge]
            elif edge not in BUILTINS:
                raise ValueError(f"unknown procedure dependency {edge}")
    return scheduled(functions, intents, roots), visited, used


def updated(f):
    changes = f.get("updates", [])
    if changes and isinstance(changes[0], str):
        return {changes[0]}
    return {change[0] for change in changes}


def guard_range(a, bounds):
    lo, hi = map(int, bounds[:2])
    if lo > -(1 << 63):
        a.imm(RCX, lo)
        a.cmp(RAX, RCX)
        a.jcc("l", "fault:argument-range")
    if hi < (1 << 63) - 1:
        a.imm(RCX, hi)
        a.cmp(RAX, RCX)
        a.jcc("g", "fault:argument-range")


class Procedures(Program):
    def __init__(self, functions, procedures, buffers, windows, fields):
        super().__init__(functions, windows, fields)
        self.windows = windows
        if windows:
            self.a.image = pe64.PROCEDURES
        self.buffers = buffers
        self.checked = functions
        self.functions = {**functions, **procedures}
        self.labels.update({name: "proc:" + name for name in procedures})
        self.raw = False

    def start(self, entry):
        from amd64_pool import emit_pool
        from amd64_stream import emit_stream
        from amd64_system import emit_system

        a = self.a
        for key in ("argc", "argv", "depth"):
            a.labels[key] = a.bss()
        for name, width in self.buffers.items():
            a.labels["buffer:" + name] = a.bss(width * 8)
        finishing = a.bss()
        a.call("sys_init")
        a.call(self.labels[entry])
        a.push(RAX)
        a.imm(RAX, 1)
        a.store(finishing, RAX)
        a.call("flush")
        a.pop(RAX)
        a.jmp("sys_exit")
        a.mark("bad")
        # Ordinary runtime failures exit 1. A failed final flush exits 2.
        a.load(RAX, finishing)
        a.raw("48 ff c0")  # inc rax
        a.jmp("sys_exit")
        for reason in dict.fromkeys([*ERRORS.values(), "call depth", "buffer bounds",
                                     "argument-range", "string-length", "precondition", "update-alias"]):
            a.mark("fault:" + reason)
            a.addr(RAX, a.literal(f"runtime: {reason}\n"))
            a.jmp("panic")
        # As for the C seed without CLC_LOCAL_CACHE, always verify from
        # scratch. No generated procedure is given access to a proof store.
        for name in ("cacheOpen", "cacheGet", "cachePut", "cacheCommit"):
            a.mark("rt_" + name)
        a.imm(RAX, 0)
        a.ret()
        a.mark("rt_nargs")
        a.load(RAX, "argc")
        a.ret()
        emit_system(a, self.windows)
        emit_pool(a)
        emit_stream(a)
        direct = {edge for p in self.functions.values() if "proc" in p for edge in p["uses"]}
        for name, f in self.checked.items():
            if name in direct:
                self.boundary(name, f)

    def boundary(self, name, f):
        """Validate raw values before entering the proven call graph."""
        a = self.a
        self.minimum = minimum(f)
        env = self.frames[name]
        text = f["output"] == ["string"]
        if text:
            # A stream producer does not allocate a permanent handle.
            a.mark("stream:" + name)
            a.imm(RAX, 1)
            common = a.fresh()
            a.jmp(common)
        a.mark("checked:" + name)
        if text:
            a.imm(RAX, 0)
            a.mark(common)
        a.push(RBP)
        a.mov(RBP, RSP)
        if text:
            a.push(RAX)
        writes = updated(f)
        views = []
        for j, p in enumerate(f["inputs"]):
            slot = env[p[0]]
            if slot.width:
                self.read_local(16 + (len(env) - 1 - j) * 8)
                a.store(slot.cell, RAX)
                # Two read-only inputs may overlap. Any interval that
                # will be written must be disjoint from every other view.
                for other, mutable in views:
                    if mutable or p[0] in writes:
                        apart = a.fresh()
                        a.load(RCX, other.cell)
                        a.imm(RDX, 8 * other.width)
                        a.add(RDX, RCX)
                        a.cmp(RDX, RAX)
                        a.jcc("be", apart)
                        a.imm(RDX, 8 * slot.width)
                        a.add(RDX, RAX)
                        a.cmp(RDX, RCX)
                        a.jcc("a", "fault:update-alias")
                        a.mark(apart)
                views.append((slot, p[0] in writes))
        # All alias checks precede any value or contract checks.
        for j, p in enumerate(f["inputs"]):
            slot = env[p[0]]
            if slot.width:
                a.load(RAX, slot.cell)
                a.mov(RSI, RAX)
                a.imm(RDI, slot.width)
                again = a.fresh()
                a.mark(again)
                a.raw("48 ad")  # lodsq
                guard_range(a, p[1])
                a.raw("48 ff cf")  # dec rdi
                a.jcc("ne", again)
            else:
                self.read_local(16 + (len(env) - 1 - j) * 8)
                if slot.text:
                    a.call("ptr")
                    a.imm(RDX, 4096)
                    a.cmp(RCX, RDX)
                    a.jcc("a", "fault:string-length")
                else:
                    guard_range(a, p[1])
                a.store(slot.cell, RAX)
        if f["requires"] is not None:
            self.expr(f["requires"], env)
            a.test(RAX)
            a.jcc("e", "fault:precondition")
        a.call(self.labels[name])
        if text:
            a.pop(RCX)
            a.test(RCX)
            a.pop(RBP)
            a.jcc("ne", "stream")
            a.jmp("cstr")
        else:
            a.pop(RBP)
            a.ret()

    def read_local(self, offset):
        self.a.raw("48 8b 85")  # mov rax,[rbp+disp32]
        self.a.code.extend(pack("<i", offset))

    def write_local(self, offset):
        self.a.raw("48 89 85")  # mov [rbp+disp32],rax
        self.a.code.extend(pack("<i", offset))

    def buffer(self, name, index, width, env):
        a = self.a
        if not 1 <= width <= self.buffers[name]:
            raise ValueError("invalid procedure buffer width")
        self.expr(index, env)
        a.imm(RCX, self.buffers[name] - width)
        a.cmp(RAX, RCX)
        a.jcc("a", "fault:buffer bounds")
        a.addr(RCX, "buffer:" + name)
        a.raw("48 8d 04 c1")  # lea rax,[rcx+rax*8]

    def raw_call(self, node, env, stream=False):
        a = self.a
        _, name, *args = node
        if name in BUILTINS:
            arity = BUILTINS[name]
            target = "rt_" + name
        elif name in self.checked:
            f = self.checked[name]
            arity = len(f["inputs"])
            target = ("stream:" if stream else "checked:") + name
        else:
            arity = len(self.functions[name]["args"])
            target = self.labels[name]
        if (len(args) != arity or arity > 8 or
                stream and (name not in self.checked or self.checked[name]["output"] != ["string"])):
            raise ValueError("invalid procedure call")
        for j, expr in enumerate(args):
            p = self.checked[name]["inputs"][j] if name in self.checked else ()
            if len(p) == 3:
                width = p[2][0]
                if isinstance(expr, str) and self.buffers[expr] == width:
                    a.addr(RAX, "buffer:" + expr)
                elif isinstance(expr, list) and expr[0] == "slice" and expr[3] == width:
                    self.buffer(expr[1], expr[2], width, env)
                else:
                    raise ValueError("expected a checked buffer argument")
            else:
                self.expr(expr, env)
            a.push(RAX)
        if name in BUILTINS:
            for reg in reversed((RAX, RCX, RDX, R8)[:arity]):
                a.pop(reg)
        a.call(target)
        if name not in BUILTINS and arity:
            a.raw("48 83 c4")  # add rsp,arity*8
            a.code.append(arity * 8)

    def arithmetic(self, op, fault="bad"):
        if self.raw:
            fault = "fault:" + ERRORS[op]
        super().arithmetic(op, fault)

    def expr(self, node, env):
        if not self.raw:
            return super().expr(node, env)
        a = self.a
        if isinstance(node, str) and node in env:
            self.read_local(env[node])
        elif not isinstance(node, list):
            a.imm(RAX, int(node))
        elif node[0] == "text":
            if not node[1]:
                a.imm(RAX, 0)
            else:
                # Intern literals on first evaluation, never during startup.
                cell = a.bss()
                done = a.fresh()
                a.load(RAX, cell)
                a.test(RAX)
                a.jcc("ne", done)
                a.addr(RAX, a.literal(node[1]))
                a.call("cstr")
                a.store(cell, RAX)
                a.mark(done)
        elif node[0] == "call":
            self.raw_call(node, env)
        elif node[0] == "at":
            self.buffer(node[1], node[2], 1, env)
            a.raw("48 8b 00")  # mov rax,[rax]
        elif node[0] in ("slice", "span", "#"):
            raise ValueError("invalid procedure view")
        else:
            super().expr(node, env)
            if node[0] in ("&&", "||"):
                a.test(RAX)
                a.boolean("ne")
        return False

    def raw_block(self, statements, outer):
        a = self.a
        env = outer.copy()
        for _, action, *args in statements:
            if action == "var":
                self.expr(args[1], env)
                if len(env) >= 64 or args[0] in env:
                    raise ValueError("invalid procedure local")
                offset = -(len(env) + 1) * 8
                env[args[0]] = offset
                self.write_local(offset)
            elif action == "set":
                target, rhs = args
                if isinstance(target, str):
                    self.expr(rhs, env)
                    self.write_local(env[target])
                else:
                    # Check the destination before evaluating an effectful RHS.
                    self.buffer(target[1], target[2], 1, env)
                    a.push(RAX)
                    self.expr(rhs, env)
                    a.pop(RCX)
                    a.raw("48 89 01")  # mov [rcx],rax
            elif action == "if":
                other, done = a.fresh(), a.fresh()
                self.expr(args[0], env)
                a.test(RAX)
                a.jcc("e", other)
                self.raw_block(args[1], env)
                if args[2]:
                    a.jmp(done)
                a.mark(other)
                self.raw_block(args[2], env)
                a.mark(done)
            elif action == "while":
                again, done = a.fresh(), a.fresh()
                a.mark(again)
                self.expr(args[0], env)
                a.test(RAX)
                a.jcc("e", done)
                self.raw_block(args[1], env)
                a.jmp(again)
                a.mark(done)
            elif action == "return":
                self.expr(args[0], env)
                a.load(RCX, "depth")
                a.raw("48 ff c9")  # dec rcx
                a.store("depth", RCX)
                a.raw("c9")  # leave
                a.ret()
            elif action == "do":
                self.raw_call(args[0], env)
            elif action == "stream":
                self.raw_call(args[0][2], env, stream=True)
            else:
                raise ValueError(f"unsupported procedure statement {action}")

    def function(self, name, f):
        if "proc" not in f:
            return super().function(name, f)
        self.minimum = -(1 << 63)
        self.raw = True
        a = self.a
        a.load(RAX, "depth")
        a.imm(RCX, 384)
        a.cmp(RAX, RCX)
        a.jcc("ae", "fault:call depth")
        a.raw("48 ff c0")  # inc rax
        a.store("depth", RAX)
        a.push(RBP)
        a.mov(RBP, RSP)
        a.raw("48 81 ec 00 02 00 00")  # reserve at most 64 int64 locals
        env = {arg: 16 + 8 * i for i, arg in enumerate(reversed(f["args"]))}
        self.raw_block(f["body"], env)
        a.jmp("bad")
        self.raw = False
