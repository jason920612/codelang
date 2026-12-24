"""Targeted C AST mutations for the sequential output stream."""
from copy import deepcopy

from pycparser import c_ast as c, c_parser


def check_capture(original, prove):
    def variant(name, mutate):
        ast = deepcopy(original)
        fn = next(d for d in ast.ext if isinstance(d, c.FuncDef) and d.decl.name == name)
        mutate(fn.body.block_items)
        return ast

    def reject(case, mutate, name="cl_write"):
        ast = variant(name, mutate)
        try:
            prove(ast)
        except ValueError as exc:
            if "C proof failed" not in str(exc):
                raise
            return
        raise AssertionError(f"{name} accepted {case}")

    def swap(items, a, b):
        items[a], items[b] = items[b], items[a]

    def spill(b):
        return b[0].iftrue.block_items

    def growth(b):
        return b[3].iftrue.block_items

    reject("nested capture", lambda b: setattr(b[0].cond, "op", "&&"), "z_capture")
    reject("restart after spill", lambda b: setattr(b[0].cond, "right", c.ID("cl_capture")), "z_capture")
    reject("zero capacity cannot grow", lambda b: setattr(b[1].rvalue, "value", "0"), "z_capture")
    reject("stale prefix", lambda b: setattr(b[2].rvalue, "value", "1"), "z_capture")
    reject("no initial terminator slot", lambda b: setattr(
        b[3].rvalue.args.exprs[0].right, "value", "0"), "z_capture")
    reject("unchecked allocation", lambda b: b.pop(4), "z_capture")

    reject("spill exactly at limit", lambda b: setattr(b[0].cond.right, "op", ">="))
    reject("cast to narrower integer", lambda b: setattr(
        b[0].cond.right.right.left.to_type.type.type, "names", ["unsigned", "short"]))
    reject("subtract capacity", lambda b: setattr(b[0].cond.right.right.right, "name", "cl_capacity"))
    reject("emit uninitialized memory", lambda b: setattr(
        spill(b)[0].cond.left.args.exprs[2], "name", "cl_capacity"))
    reject("ignore partial prefix write", lambda b: setattr(spill(b)[0].cond, "op", ">"))
    reject("release before output", lambda b: swap(spill(b), 0, 1))
    reject("stale pointer after free", lambda b: setattr(spill(b)[2], "rvalue", c.ID("cl_capture")))
    reject("forget streamed state", lambda b: setattr(spill(b)[3], "rvalue", c.Constant("int", "0")))
    reject("lose current span", lambda b: b[1].iftrue.block_items.pop(0))
    reject("fall through after direct write", lambda b: b[1].iftrue.block_items.pop())
    reject("off by one on full capture", lambda b: setattr(b[2].cond, "op", ">="))
    reject("grow before capacity check", lambda b: swap(b, 2, 3))
    reject("unsigned wrap in guard", lambda b: setattr(b[2].cond.right, "op", "+"))
    reject("undersized allocation", lambda b: setattr(growth(b)[0].cond.left, "op", "-"))
    reject("stalled loop", lambda b: setattr(growth(b)[0].stmt.rvalue, "value", "1"))
    # 512 * 8388608 wraps to zero on a 32-bit size_t.
    reject("Win32 growth wrap", lambda b: setattr(growth(b)[0].stmt.rvalue, "value", "8388608"))
    reject("lost prefix", lambda b: setattr(growth(b)[1].rvalue.name, "name", "malloc"))
    reject("no terminator after growth", lambda b: setattr(
        growth(b)[1].rvalue.args.exprs[1].right, "value", "0"))
    reject("unchecked realloc", lambda b: growth(b).pop())
    reject("wrong destination", lambda b: setattr(b[4].args.exprs[0].right, "name", "cl_capacity"))
    reject("overread source", lambda b: setattr(b[4].args.exprs[2], "name", "cl_written"))
    reject("advance before copy", lambda b: swap(b, 4, 5))
    reject("replace length", lambda b: setattr(b[5], "op", "="))

    reject("null ownership transfer", lambda b: b.pop(0), "cl_take_capture")
    reject("terminate at capacity", lambda b: setattr(
        b[2].lvalue.subscript, "name", "cl_capacity"), "cl_take_capture")
    reject("missing NUL", lambda b: setattr(b[2].rvalue, "value", "1"), "cl_take_capture")
    reject("retain ownership", lambda b: b.pop(3), "cl_take_capture")
    reject("return detached pointer", lambda b: setattr(b[4].expr, "name", "cl_capture"), "cl_take_capture")
    reject("intern spare bytes", lambda b: setattr(
        b[1].init.args.exprs[1], "name", "cl_capacity"), "z_finish")
    reject("intern after free", lambda b: swap(b, 1, 2), "z_finish")
    reject("leak on success", lambda b: b.pop(2), "z_finish")
    reject("free detached global", lambda b: setattr(b[2].args.exprs[0], "name", "cl_capture"), "z_finish")

    # Other safe growth, equivalent arithmetic and the common NULL expansion.
    def reverse_length(b):
        total = growth(b)[0].cond.left
        total.left, total.right = total.right, total.left

    null = c_parser.CParser().parse("void *p = ((void *)0);").ext[0].init
    prove(variant("cl_write", lambda b: setattr(growth(b)[0].stmt.rvalue, "value", "3")))
    prove(variant("cl_write", reverse_length))
    prove(variant("cl_take_capture", lambda b: setattr(b[3], "rvalue", null)))
