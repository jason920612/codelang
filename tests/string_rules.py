"""Mutate native quoting and decoding, keeping the rest of the runtime intact."""
from copy import deepcopy

from pycparser import c_ast as c


def check_strings(original, prove):
    def variant(name, mutate):
        ast = deepcopy(original)
        fn = next(f for f in ast.ext if isinstance(f, c.FuncDef) and f.decl.name == name)
        mutate(fn.body.block_items)
        return ast

    def reject(name, case, mutate):
        try:
            prove(variant(name, mutate))
        except ValueError as error:
            if "C proof failed" not in str(error):
                raise
            return
        raise AssertionError(f"{name} accepted {case}")

    def quote(b):
        return b[2].stmt.block_items[0]

    def plain(b):
        return quote(b).iffalse.iffalse.iffalse.block_items

    def decode(b):
        return b[3].stmt.block_items

    def escape(b):
        return decode(b)[2].iftrue.block_items

    def invalid(b):
        return escape(b)[1].iffalse.iffalse.iffalse

    reject("z_quote", "signed input", lambda b: setattr(b[0].type.type.type, "names", ["char"]))
    reject("z_quote", "opening NUL", lambda b: setattr(b[1].args.exprs[1], "value", "2"))
    reject("z_quote", "stalled cursor", lambda b: setattr(b[2], "next", None))
    reject("z_quote", "wrong escape", lambda b: setattr(quote(b).iftrue.args.exprs[0], "value", r'"\\n"'))
    reject("z_quote", "unescaped control", lambda b: setattr(plain(b)[0].cond.right, "value", "31"))
    reject("z_quote", "lost escape prefix", lambda b: setattr(plain(b)[1].cond, "op", "&&"))
    reject("z_quote", "copy next byte", lambda b: setattr(plain(b)[2].args.exprs[0], "expr",
           c.BinaryOp("+", c.ID("s"), c.Constant("int", "1"))))
    reject("z_quote", "overlong copy", lambda b: setattr(plain(b)[2].args.exprs[1], "value", "2"))
    reject("z_quote", "missing closing delimiter", lambda b: setattr(b[3], "expr", c.Constant("int", "0")))

    reject("z_decode", "wrong handle", lambda b: b[0].init.args.exprs.__setitem__(0, c.Constant("int", "0")))
    for size in ("4095", "4097"):
        reject("z_decode", "buffer size " + size, lambda b: setattr(b[1].type.dim, "value", size))
    reject("z_decode", "signed buffer", lambda b: setattr(b[1].type.type.type, "names", ["char"]))
    reject("z_decode", "uninitialized prefix", lambda b: setattr(b[2].init, "value", "1"))
    reject("z_decode", "reads after NUL", lambda b: setattr(b[3], "cond", c.Constant("int", "1")))
    reject("z_decode", "signed high bytes", lambda b: setattr(decode(b)[0], "init", decode(b)[0].init.expr))
    reject("z_decode", "space rejected", lambda b: setattr(decode(b)[1].cond.left, "op", "<="))
    reject("z_decode", "write at 4096", lambda b: setattr(decode(b)[1].cond.right, "op", ">"))
    reject("z_decode", "raw backslash", lambda b: setattr(decode(b)[2].cond, "op", "!="))
    reject("z_decode", "skip escape byte", lambda b: setattr(escape(b)[0].rvalue.expr.expr, "op", "++"))
    reject("z_decode", "wrong decoded byte", lambda b: setattr(escape(b)[1].iftrue.rvalue, "value", r"'\r'"))
    reject("z_decode", "valid escape rejected", lambda b: setattr(invalid(b).cond, "op", "||"))

    def allow(b, byte):
        # Exempting zero lets a trailing backslash continue past the NUL.
        exception = c.BinaryOp("!=", c.ID("c"), c.Constant("int", str(byte)))
        invalid(b).cond = c.BinaryOp("&&", exception, invalid(b).cond)

    for byte in (0, 255):
        reject("z_decode", f"invalid escape {byte}", lambda b: allow(b, byte))
    reject("z_decode", "skip first slot", lambda b: setattr(decode(b)[3].lvalue.subscript, "op", "++"))
    reject("z_decode", "signed narrowing", lambda b: setattr(
        decode(b)[3].rvalue.to_type.type.type, "names", ["char"]))
    reject("z_decode", "intern uninitialized tail", lambda b: b[4].expr.args.exprs.__setitem__(
        1, c.UnaryOp("sizeof", c.ID("buf"))))

    # The byte partition is unchanged by these equivalent predicates.
    def equivalent(b):
        cond = plain(b)[0].cond
        cond.op, cond.right.value = "<=", "31"
        special = plain(b)[1].cond
        special.left, special.right = special.right, special.left

    prove(variant("z_quote", equivalent))
    prove(variant("z_decode", lambda b: allow(b, ord("n"))))
