"""Lower clc's checked, scheduled graph to an AMD64 command-line program.

Only the compiler driver's fresh graph output is an input to this pass.
The verified call graph is acyclic. One fixed frame per reachable function
therefore suffices, including calls in loops. All internal registers are
volatile, RAX returns a scalar or a pointer and the stack holds operands.
"""
from dataclasses import dataclass
from graphlib import TopologicalSorter
from typing import Union

from amd64 import Assembler, RAX, RCX, RDX, RSI, RDI, R8, R9, R13, R14
from amd64_io import Console
import elf64
import pe64

COMPARE = {"==": "e", "!=": "ne", "<": "l", "<=": "le", ">": "g", ">=": "ge"}
TEXT_SIZE = 4097


@dataclass(frozen=True)
class Slot:
    cell: Union[str, tuple]
    text: bool = False
    width: int = 0
    length: tuple = ()  # actual count for an array sized by a parameter


def reachable(graph, entry):
    if graph.get("version") != 1 or graph.get("procedures") or graph.get("buffers"):
        raise ValueError("AMD64 requires a verified program without raw procedures or buffers")
    functions = {}
    intents = {}
    for row in graph["functions"]:
        if row.get("unverified") is not False:
            raise ValueError("AMD64 cannot compile unverified functions")
        functions[row["fn"]] = row
        intents[row["intent"]] = row["fn"]
    if entry not in functions:
        raise ValueError(f"unknown entry {entry}")
    return scheduled(functions, intents, [entry])


def scheduled(functions, intents, roots):
    # Follow only explicit edges. The front end checked each edge against
    # the body and its contract. Also reject cycles before allocating frames.
    order = TopologicalSorter()
    seen = set()
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            calls = [intents[item] for item in functions[name]["uses"]]
            order.add(name, *calls)
            pending.extend(calls)
    return {name: functions[name] for name in order.static_order()}


class Program:
    def __init__(self, functions, windows, fields=None):
        self.functions = functions
        self.a = Assembler(pe64 if windows else elf64, fields)
        self.io = Console(self.a, windows)
        self.labels = {name: "fn:" + name for name in functions}
        self.frames = {}
        for name, row in functions.items():
            self.frames[name] = {}
            for index, p in enumerate(row["inputs"]):
                key = f"arg:{name}:{index}"
                self.a.labels[key] = self.a.bss()
                self.frames[name][p[0]] = Slot(key, p[1] == ["string"], p[2][0] if len(p) == 3 else 0)

    def argument(self, bounds):
        a = self.a
        text = bounds == ["string"]
        self.io.argument(text)
        if not text:
            lo, hi = map(int, bounds[:2])
            if lo > -(1 << 63):
                a.imm(RCX, lo)
                a.cmp(RAX, RCX)
                a.jcc("l", "bad")
            if hi < (1 << 63) - 1:
                a.imm(RCX, hi)
                a.cmp(RAX, RCX)
                a.jcc("g", "bad")

    def elements(self, slot, bounds=None):
        """Read or print a fixed array with one loop, regardless of width."""
        a = self.a
        a.load(R13, slot.cell)
        a.imm(R14, slot.width)
        again = a.fresh()
        a.mark(again)
        if bounds is not None:
            self.argument(bounds)
            a.raw("49 89 45 00")  # mov [r13], rax
        else:
            self.io.space()
            a.raw("49 8b 45 00")  # mov rax, [r13]
            self.io.append(False)
        a.raw("49 83 c5 08 49 ff ce")  # add r13, 8 / dec r14
        a.jcc("ne", again)

    def start(self, name):
        a, io = self.a, self.io
        f = self.functions[name]
        env = self.frames[name]
        io.start(1 + sum(s.width or 1 for s in env.values()))
        for p in f["inputs"]:
            slot = env[p[0]]
            if slot.width:
                a.addr(RAX, a.bss(slot.width * 8))
                a.store(slot.cell, RAX)
                self.elements(slot, p[1])
            else:
                self.argument(p[1])
                a.store(slot.cell, RAX)
        if f["requires"] is not None:
            self.expr(f["requires"], env)
            a.test(RAX)
            a.jcc("e", "bad")
        a.call(self.labels[name])
        changes = f.get("updates", [])
        if changes and isinstance(changes[0], str):
            changes = [changes]
        changed = {item[0] for item in changes}
        arrays = [s for key, s in env.items() if key in changed]
        text = f["output"] == ["string"]
        io.begin((4096 if text else 20) + 21 * sum(s.width for s in arrays))
        io.append(text)
        for slot in arrays:
            self.elements(slot)
        io.finish()

    def snapshot(self):
        # Copy at the point of assignment or return from a call. A later
        # assignment or a second invocation may reuse the original storage.
        self.a.addr(RDI, self.a.bss(TEXT_SIZE))
        self.a.call("copy")

    def strings(self):
        a = self.a
        # Include references from reused functions as well as fresh ones.
        helpers = {name for _, name in a.fixups if isinstance(name, str)}
        if helpers & {"length", "span", "copy", "join"}:
            a.mark("length")  # RAX -> length, clobbers RDI, RCX only
            a.mov(RDI, RAX)
            a.imm(RCX, TEXT_SIZE)
            a.raw("31 c0 f2 ae")  # xor eax, eax / repne scasb
            a.jcc("ne", "bad")
            a.imm(RAX, TEXT_SIZE - 1)
            a.sub(RAX, RCX)
            a.ret()
        if helpers & {"copy", "join"}:
            if "copy" in helpers:
                a.mark("copy")  # append an empty right operand
                a.addr(RCX, a.literal(""))
            a.mark("join")  # RDI = output, RAX = left, RCX = right
            a.mov(RSI, RAX)
            a.mov(R8, RDI)
            a.mov(R9, RCX)
            a.call("length")
            a.mov(RDX, RAX)
            a.mov(RAX, R9)
            a.call("length")
            a.mov(RCX, RDX)
            a.add(RDX, RAX)
            a.raw("48 81 fa 00 10 00 00")  # cmp rdx, 4096
            a.jcc("a", "bad")
            a.mov(RDI, R8)
            a.raw("f3 a4")  # rep movsb
            a.mov(RSI, R9)
            a.mov(RCX, RAX)
            a.raw("48 ff c1 f3 a4")  # inc rcx / rep movsb including NUL
            a.mov(RAX, R8)
            a.ret()
        if "span" in helpers:
            a.mark("span")  # [RAX, RCX) in RSI, output RDI
            a.mov(R8, RDI)
            a.mov(R9, RCX)
            a.mov(RDX, RAX)
            a.mov(RAX, RSI)
            a.call("length")
            a.cmp(R9, RAX)
            a.jcc("a", "bad")
            a.mov(RDI, R8)
            a.mov(RCX, R9)
            a.sub(RCX, RDX)
            a.jcc("b", "bad")
            a.add(RSI, RDX)
            a.raw("f3 a4 c6 07 00")  # rep movsb / mov byte [rdi], 0
            a.mov(RAX, R8)
            a.ret()
        if "compare" in helpers:
            a.mark("compare")  # subtract the first differing unsigned bytes
            a.mov(RSI, RAX)
            again, done = a.fresh(), a.fresh()
            a.mark(again)
            a.raw("0f b6 06 0f b6 11")  # movzx eax,[rsi] / movzx edx,[rcx]
            a.sub(RAX, RDX)
            a.jcc("ne", done)
            a.test(RDX)
            a.jcc("e", done)
            a.raw("48 ff c6 48 ff c1")  # inc rsi / inc rcx
            a.jmp(again)
            a.mark(done)
            a.test(RAX)
            a.ret()

    def index(self, slot, width=1):
        # RAX holds the starting offset. Check the whole interval before
        # forming a pointer, including an empty dynamically sized owner.
        a = self.a
        if not 1 <= width <= slot.width:
            raise ValueError("invalid array extent")
        if slot.length:
            a.load(RCX, slot.length)
            a.imm(RDX, width)
            a.sub(RCX, RDX)
            a.jcc("b", "bad")
        else:
            a.imm(RCX, slot.width - width)
        a.cmp(RAX, RCX)
        a.jcc("a", "bad")
        a.load(RCX, slot.cell)
        a.raw("48 8d 04 c1")  # lea rax, [rcx+rax*8]

    def invoke(self, name, args, env):
        a = self.a
        params = list(self.frames[name].values())
        if len(params) != len(args):
            raise ValueError(f"argument mismatch for {name}")
        # Stage all arguments before writing the callee's parameter cells.
        # A later argument may itself invoke that same function.
        for arg in args:
            self.expr(arg, env)
            a.push(RAX)
        for param in reversed(params):
            a.pop(RAX)
            a.store(param.cell, RAX)
        a.call(self.labels[name])
        if self.functions[name]["output"] == ["string"]:
            self.snapshot()
            return True
        return False

    def pair(self, left, right, env):
        text = self.expr(left, env)
        self.a.push(RAX)
        if self.expr(right, env) != text:
            raise ValueError("mixed operand types")
        self.a.mov(RCX, RAX)
        self.a.pop(RAX)
        return text

    def arithmetic(self, op, fault="bad"):
        a = self.a
        if op in ("/", "%"):
            safe = a.fresh()
            a.test(RCX)
            a.jcc("e", fault)
            a.raw("48 83 f9 ff")  # cmp rcx, -1
            a.jcc("ne", safe)
            a.imm(RDX, self.minimum)
            a.cmp(RAX, RDX)
            a.jcc("e", fault)
            a.mark(safe)
            a.raw("48 99 48 f7 f9")  # cqo / idiv rcx
            if op == "%":
                a.mov(RAX, RDX)
        else:
            if op == "neg":
                a.raw("48 f7 d8")
            elif op == "+":
                a.add(RAX, RCX)
            elif op == "-":
                a.sub(RAX, RCX)
            elif op == "*":
                a.raw("48 0f af c1")  # imul rax, rcx
            else:
                raise ValueError(f"unsupported operation {op}")
            a.jcc("o", fault)
            if self.minimum == -(1 << 31):
                a.raw("48 63 c8")  # movsxd rcx, eax
                a.cmp(RAX, RCX)
                a.jcc("ne", fault)

    def expr(self, node, env):
        """Emit an expression to RAX and report whether it is text."""
        a = self.a
        if not isinstance(node, list):
            if node in env:
                a.load(RAX, env[node].cell)
                return env[node].text
            a.imm(RAX, int(node))  # large JSON integers are decimal strings
            return False
        op, *args = node
        if op == "text":
            a.addr(RAX, a.literal(args[0]))
            return True
        if op == "call":
            return self.invoke(args[0], args[1:], env)
        if op == "span":
            self.pair(args[1], args[2], env)
            a.load(RSI, env[args[0]].cell)
            a.addr(RDI, a.bss(TEXT_SIZE))
            self.a.call("span")
            return True
        if op in ("at", "slice"):
            slot = env[args[0]]
            self.expr(args[1], env)
            if slot.text:
                a.mov(RDX, RAX)
                a.load(RAX, slot.cell)
                a.mov(RSI, RAX)
                self.a.call("length")
                a.cmp(RDX, RAX)
                a.jcc("ae", "bad")
                a.raw("0f b6 04 16")  # movzx eax, byte [rsi+rdx]
            else:
                self.index(slot, args[2] if op == "slice" else 1)
                if op == "at":
                    a.raw("48 8b 00")  # mov rax, [rax]
        elif op in ("&&", "||"):
            done = a.fresh()
            self.expr(args[0], env)
            a.test(RAX)
            a.jcc("e" if op == "&&" else "ne", done)
            self.expr(args[1], env)
            a.mark(done)
        elif op == "?:":
            other, done = a.fresh(), a.fresh()
            self.expr(args[0], env)
            a.test(RAX)
            a.jcc("e", other)
            text = self.expr(args[1], env)
            a.jmp(done)
            a.mark(other)
            if self.expr(args[2], env) != text:
                raise ValueError("conditional arm type mismatch")
            a.mark(done)
            return text
        elif len(args) == 1:
            self.expr(args[0], env)
            if op == "#":
                self.a.call("length")
            elif op == "!":
                a.test(RAX)
                a.boolean("e")
            elif op == "-":
                self.arithmetic("neg")
            else:
                raise ValueError(f"unsupported unary operation {op}")
        else:
            text = self.pair(*args, env)
            if op in COMPARE:
                if text:
                    self.a.call("compare")
                else:
                    a.cmp(RAX, RCX)
                a.boolean(COMPARE[op])
            elif text and op == "+":
                a.addr(RDI, a.bss(TEXT_SIZE))
                self.a.call("join")
                return True
            else:
                self.arithmetic(op)
        return False

    def block(self, statements, scope):
        a = self.a
        env = scope.copy()
        for _, action, *args in statements:
            if action in ("assert", "seal", "release"):
                continue  # these annotations only affect the proof
            if action == "return":
                self.expr(args[0], env)
                a.ret()
            elif action == "var":
                name, shape, init = args
                width = shape[0]
                if width:
                    length = ()
                    if isinstance(width, str):
                        length = env[width].cell
                        width = self.upper[width]
                    slot = Slot(a.bss(), width=width, length=length)
                    a.addr(RDI, a.bss(8 * width))
                    a.store(slot.cell, RDI)
                    a.imm(RCX, width)
                    a.raw("31 c0 f3 48 ab")  # xor eax, eax / rep stosq
                else:
                    text = self.expr(init, env)
                    slot = Slot(a.bss(), text)
                    if text:
                        self.snapshot()
                    a.store(slot.cell, RAX)
                env[name] = slot
            elif action == "set":
                lhs, rhs = args
                if isinstance(lhs, str):
                    if self.expr(rhs, env):
                        self.snapshot()
                    a.store(env[lhs].cell, RAX)
                else:
                    self.expr(lhs[2], env)
                    self.index(env[lhs[1]])
                    a.push(RAX)
                    self.expr(rhs, env)
                    a.pop(RCX)
                    a.raw("48 89 01")  # mov [rcx], rax
            elif action == "if":
                other, done = a.fresh(), a.fresh()
                self.expr(args[0], env)
                a.test(RAX)
                a.jcc("e", other)
                self.block(args[1], env)
                if args[2]:
                    a.jmp(done)
                a.mark(other)
                self.block(args[2], env)
                a.mark(done)
            elif action == "while":
                again, done = a.fresh(), a.fresh()
                a.mark(again)
                self.expr(args[0], env)
                a.test(RAX)
                a.jcc("e", done)
                self.block(args[2], env)
                a.jmp(again)
                a.mark(done)
            else:
                raise ValueError(f"unsupported statement {action}")

    def function(self, name, f):
        a = self.a
        env = self.frames[name].copy()
        if "body" in f:
            self.upper = {p[0]: int(p[1][1]) for p in f["inputs"] if len(p[1]) > 1}
            self.block(f["body"], env)
            a.jmp("bad")  # guard against falling through into a different function
        else:
            for node in f["nodes"]:
                text = self.expr(node["expr"], env)
                if node["id"] == "result":
                    a.ret()
                    return
                slot = Slot(a.bss(), text)
                a.store(slot.cell, RAX)
                env[node["id"]] = slot
            raise ValueError(f"missing result in {name}")

    def build(self, entry, fragments):
        self.minimum = minimum(self.functions[entry])
        self.start(entry)
        linker = self.a
        for name, f in self.functions.items():
            if name not in fragments:
                self.a = Assembler(linker.image, linker.fields)
                self.minimum = minimum(f)
                self.function(name, f)
                fragments[name] = self.a.fragment()
            linker.mark(self.labels[name])
            linker.append(fragments[name])
        self.a = linker
        self.strings()
        return linker.finish()


def minimum(f):
    return -(1 << (63 if f.get("arithmetic") == "i64" else 31))


def compile_graph(graph, entry, target, cache=None, *, fields=None, procedures=False):
    if target not in ("windows-amd64", "linux-amd64"):
        raise ValueError(f"unsupported AMD64 target {target}")
    try:
        windows = target == "windows-amd64"
        if procedures:
            from amd64_procedures import Procedures, select
            functions, raw, buffers = select(graph, entry)

            def create():
                return Procedures(functions, raw, buffers, windows, fields)
        else:
            functions = reachable(graph, entry)
            raw, buffers = {}, {}

            def create():
                return Program(functions, windows, fields)
        if cache is not None:
            cache.select(functions, entry, raw, buffers)
            if cache.unchanged:
                return None
        fragments = {} if cache is None else cache.fragments
        if fragments:
            try:
                return create().build(entry, fragments)
            except (ValueError, KeyError, IndexError, TypeError):
                # Never let an unusable relocation prevent a clean build.
                # Discard the partially laid out image before retrying.
                fragments.clear()
                cache.reused = 0
                cache.previous = None
        return create().build(entry, fragments)
    except (IndexError, KeyError, TypeError, RecursionError) as error:
        raise ValueError(f"unsupported compiler graph: {error}") from error
