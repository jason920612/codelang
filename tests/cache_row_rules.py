"""Mutations of the enabled cache row parser and lookup comparator."""
from copy import deepcopy

from pycparser import c_ast as c
from prove_cache_rows import prove_rows


def check_row_mutations(ast):
    functions = {n.decl.name: n for n in ast.ext if isinstance(n, c.FuncDef)}
    prove_rows(functions)

    def variant(name, mutate):
        changed = functions.copy()
        changed[name] = deepcopy(functions[name])
        mutate(changed[name].body.block_items)
        return changed

    def reject(case, mutate, name="cache_parse"):
        changed = variant(name, mutate)
        try:
            prove_rows(changed)
        except ValueError as error:
            if "C proof failed" not in str(error):
                raise
            return
        raise AssertionError(f"{name} accepted {case}")

    def row(b):
        return b[3].stmt.block_items

    def field(b):
        return row(b)[4].stmt.block_items

    def swap(items, i, j):
        items[i], items[j] = items[j], items[i]

    def reverse_difference(b):
        span = field(b)[2].init.args.exprs[2].expr
        span.left, span.right = span.right, span.left

    reject("empty input", lambda b: setattr(b[0].cond.left.left, "op", "&&"))
    reject("oversized input", lambda b: setattr(b[0].cond.left.right, "op", "=="))
    reject("stale index", lambda b: setattr(b[0], "cond", b[0].cond.left))
    reject("writable cursor", lambda b: b[1].type.type.quals.clear())
    reject("full array instead of actual length", lambda b: setattr(b[2].init, "right", c.ID("CACHE_BYTES")))
    reject("overread final group", lambda b: setattr(b[3].cond, "op", "<="))
    reject("reserve past row limit", lambda b: setattr(row(b)[0].cond.left.left, "op", ">"))
    reject("accept group zero", lambda b: setattr(row(b)[0].cond.left.right.right, "value", "0"))
    reject("accept group sentinel", lambda b: setattr(row(b)[0].cond.right, "op", ">"))
    reject("reserve before checking", lambda b: swap(row(b), 0, 1))
    reject("wrong row slot", lambda b: setattr(row(b)[1].init.expr.subscript, "op", "++"))
    reject("read group after increment", lambda b: setattr(row(b)[2].rvalue.expr.expr, "op", "++"))
    reject("interchange key and value", lambda b: swap(row(b)[3].init.exprs, 1, 2))
    reject("missing data", lambda b: setattr(row(b)[4].cond.right, "value", "2"))
    reject("fourth field", lambda b: setattr(row(b)[4].cond, "op", "<="))
    reject("search at one-past end", lambda b: field(b).pop(0))
    reject("write to image", lambda b: setattr(field(b)[1].lvalue, "expr", c.ID("p")))
    reject("wrong terminator", lambda b: setattr(field(b)[2].init.args.exprs[1], "value", "1"))
    reject("negative pointer difference", reverse_difference)
    reject("empty field", lambda b: setattr(field(b)[3], "cond", field(b)[3].cond.left))
    reject("publish incomplete row", lambda b: setattr(field(b)[3].iftrue.expr, "value", "1"))
    reject("skip past NUL", lambda b: setattr(field(b)[4].rvalue.right, "value", "2"))
    reject("stalled cursor", lambda b: setattr(field(b)[4], "rvalue", c.ID("p")))

    reject("sort original bytes", lambda b: b[4].args.exprs.__setitem__(0, c.ID("p")))
    reject("sort uninitialized rows", lambda b: b[4].args.exprs.__setitem__(1, c.ID("CACHE_RECORDS")))
    reject("wrong element size", lambda b: b[4].args.exprs.__setitem__(2, c.Constant("int", "1")))
    reject("scan before sorting", lambda b: swap(b, 4, 5))
    reject("skip first pair", lambda b: setattr(b[5].init.decls[0].init, "value", "2"))
    reject("past final pair", lambda b: setattr(b[5].cond, "op", "<="))
    reject("accept duplicate", lambda b: setattr(b[5].stmt.block_items[0].iftrue.expr, "value", "1"))

    reject("one-sided comparison", lambda b: setattr(b[1].init, "name", "left"), "cache_order")
    reject("reverse group order", lambda b: setattr(b[2].iftrue.expr.cond, "op", ">"), "cache_order")
    reject("merge distinct groups", lambda b: setattr(b[2].iftrue.expr.iffalse, "value", "0"), "cache_order")
    reject("compare lookup's missing key", lambda b: setattr(
        b[3].expr.args.exprs[0].field, "name", "key"), "cache_order")

    # Equality was excluded before the comparison. Only the sign of the
    # nonzero result is significant to qsort and bsearch.
    def equivalent(b):
        choice = b[2].iftrue.expr
        choice.cond.op = "<="
        choice.iftrue.expr.value = "3"
        choice.iffalse.value = "7"

    prove_rows(variant("cache_order", equivalent))
