"""Mutation checks for the native byte-string table and its C-string adapter."""
from copy import deepcopy

from pycparser import c_ast as c


def check_intern(original, prove):
    def variant(mutate, name):
        ast = deepcopy(original)
        fn = next(d for d in ast.ext if isinstance(d, c.FuncDef) and d.decl.name == name)
        mutate(fn.body.block_items)
        return ast

    def reject(case, mutate, name="cl_intern"):
        ast = variant(mutate, name)
        try:
            prove(ast)
        except ValueError as error:
            if "C proof failed" not in str(error):
                raise
            return
        raise AssertionError(f"{name} accepted {case}")

    def swap(items, a, b):
        items[a], items[b] = items[b], items[a]

    def reverse_operands(expr):
        expr.left, expr.right = expr.right, expr.left

    def hit(b):
        return b[4].stmt.block_items[1]

    def shorten(call):
        args = call.args.exprs
        args[2] = c.BinaryOp("-", args[2], c.Constant("int", "1"))

    def include_terminator(b):
        args = b[0].expr.args.exprs
        args[1] = c.BinaryOp("+", args[1], c.Constant("int", "1"))

    reject("nonzero empty handle", lambda b: setattr(b[0].iftrue.expr, "value", "1"))
    reject("signed hash", lambda b: setattr(b[1].type.type, "names", ["int"]))
    reject("state-dependent hash", lambda b: setattr(b[1], "init", c.ID("cl_last")))
    reject("read past input", lambda b: setattr(b[2].cond, "op", "<="))
    reject("wrapped scan index", lambda b: setattr(b[2].next, "op", "p--"))
    reject("embedded NUL", lambda b: b[2].stmt.block_items.pop(1))
    reject("unbounded home bucket", lambda b: setattr(b[3], "op", "+="))

    # Comparing first can overread an occupied entry. A hash collision
    # with equal length still needs an exact comparison of every byte.
    reject("comparison before length", lambda b: reverse_operands(hit(b).cond))
    reject("match by length alone", lambda b: setattr(hit(b).cond, "op", "||"))
    reject("partial byte comparison", lambda b: shorten(hit(b).cond.right.expr))
    reject("wrong existing handle", lambda b: setattr(hit(b).iftrue.expr, "name", "cl_last"))
    reject("stalled probe", lambda b: setattr(b[4].stmt.block_items[2].rvalue.left.right, "value", "0"))
    reject("hit rejected at capacity", lambda b: swap(b, 4, 5))

    reject("one extra handle", lambda b: setattr(b[5].cond.left, "op", ">"))
    reject("no room for terminator", lambda b: setattr(b[5].cond.right, "op", ">"))
    reject("truncated capacity", lambda b: setattr(
        b[5].cond.right.right.to_type.type.type, "names", ["unsigned", "short"]))
    reject("narrow before guard", lambda b: b.insert(5, b.pop(7)))
    reject("wrong payload offset", lambda b: setattr(b[9].args.exprs[0].right, "name", "cl_last"))
    reject("partial payload copy", lambda b: shorten(b[9]))
    reject("missing terminator", lambda b: b.pop(10))
    reject("corrupt old metadata", lambda b: setattr(b[11].lvalue.subscript, "name", "cl_last"))
    reject("wrong stored length", lambda b: setattr(b[12].rvalue, "name", "end"))
    reject("reuse terminator", lambda b: setattr(b[13].rvalue.right, "value", "0"))
    reject("early publication", lambda b: swap(b, 9, 14))
    reject("wrong bucket", lambda b: setattr(b[14].lvalue.subscript, "name", "id"))
    reject("stale handle count", lambda b: setattr(b[15].rvalue, "name", "cl_last"))
    reject("wrong new handle", lambda b: setattr(b[16].expr, "name", "width"))
    reject("length includes terminator", include_terminator, "cl_s")

    # Both operands are already bounded signed ints at this point.
    prove(variant(lambda b: reverse_operands(b[8].init), "cl_intern"))
