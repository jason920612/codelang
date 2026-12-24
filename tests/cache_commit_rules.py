"""Check commit decisions on mutations of the actual enabled cache AST."""
from copy import deepcopy

from pycparser import c_ast as c
from prove_cache_commit import prove_commit


def check_commit_mutations(ast):
    functions = {f.decl.name: f for f in ast.ext if isinstance(f, c.FuncDef)}
    prove_commit(functions)

    def altered(change):
        variant = functions.copy()
        variant["z_cacheCommit"] = deepcopy(functions["z_cacheCommit"])
        change(variant["z_cacheCommit"].body.block_items)
        return variant

    def reject(change, reason):
        variant = altered(change)
        try:
            prove_commit(variant)
        except ValueError as exc:
            assert "cache commit " + reason in str(exc), exc
            return
        raise AssertionError("accepted cache commit mutation in " + reason)

    # A successful first submission must claim the snapshot before any
    # preserved C rows are appended. Even the final append can overflow.
    reject(lambda b: setattr(b[0].cond, "op", "&&"), "pending state")
    reject(lambda b: setattr(b[1].rvalue, "value", "0"), "pending state")
    reject(lambda b: setattr(b[2].cond, "op", "||"), "pending state")
    reject(lambda b: setattr(b[2].iftrue.block_items[0].cond, "op", "<="), "pending state")
    reject(lambda b: b.insert(2, b.pop(3)), "pending state")
    reject(lambda b: setattr(b[4].cond, "op", "||"), "byte and record counts")

    def compare(change, reason):
        reject(lambda b: change(b[4].iftrue.block_items), reason)

    compare(lambda s: setattr(s[0].cond.right.expr.args.exprs[2].field, "name", "count"), "exact byte comparison")
    compare(lambda s: setattr(s[1].init.exprs[0], "value", "1"), "exact byte comparison")
    compare(lambda s: setattr(s[4].cond, "op", "<="), "record loop")
    compare(lambda s: setattr(s[5].cond, "op", "<="), "all rows must match")

    def row(change, reason):
        compare(lambda s: change(s[4].stmt.block_items), reason)

    def reverse(node):
        node.left, node.right = node.right, node.left

    row(lambda r: setattr(r[0].init.expr.expr, "op", "++"), "field cursor")
    for i in (2, 4, 6):
        row(lambda r: setattr(r[i].rvalue.right, "value", "0"), "field cursor")
    row(lambda r: setattr(r[7].init.exprs[1], "name", "key"), "group and name lookup")
    row(lambda r: setattr(r[8].init.args.exprs[2].field, "name", "used"), "group and name lookup")
    # Same size and key with changed data cannot be reported unchanged.
    row(lambda r: setattr(r[9], "cond", r[9].cond.left), "full record comparison")
    row(lambda r: setattr(r[9].cond.right.args.exprs[0].field, "name", "key"), "full record comparison")
    row(lambda r: reverse(r[10].init.expr), "one-to-one row matching")
    row(lambda r: setattr(r[11].cond.subscript, "name", "paired"), "one-to-one row matching")
    row(lambda r: setattr(r[12].rvalue, "value", "0"), "one-to-one row matching")
    row(lambda r: r.insert(11, r.pop(13)), "one-to-one row matching")
    row(lambda r: reverse(r[9].cond.left), "null row dereference")
    reject(lambda b: setattr(b[5].init.exprs[0].expr.field, "name", "written"), "API input span")
    reject(lambda b: setattr(b[7].iftrue.expr, "value", "1"), "API input span")
    reject(lambda b: setattr(b[8].init.left.right, "op", "<="), "bounded replacement")
    reject(lambda b: setattr(b[8].init.right.args.exprs[0], "name", "plain"), "bounded replacement")
    reject(lambda b: reverse(b[8].init), "publication before validation")
    reject(lambda b: setattr(b[9].iftrue.args.exprs[0].name, "name", "plain"), "release and result")
    reject(lambda b: setattr(b[10], "expr", c.Constant("int", "1")), "release and result")

    # Two independent field comparisons may trade places after the
    # non-null check. The payload guards may trade places before publication.
    def equivalent(b):
        cond = b[4].iftrue.block_items[4].stmt.block_items[9].cond
        cond.left.right, cond.right = cond.right, cond.left.right
        reverse(b[8].init.left.left)

    prove_commit(altered(equivalent))
