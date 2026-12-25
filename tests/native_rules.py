"""Mutation checks for the mathematical rules and native C dependency graph."""
from copy import deepcopy
from pathlib import Path
import sys
from pycparser import c_ast as c

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import audit_native
from prove_runtime import ASSUMPTIONS, PROVEN, check_macros, prove
from intern_rules import check_intern
from capture_rules import check_capture
from capture_cache_rules import check_cache_mutations
from cache_row_rules import check_row_mutations
from cache_file_rules import check_file_mutations
from cache_commit_rules import check_commit_mutations
from string_rules import check_strings

cc = sys.argv[1]
audit_native.audit(cc, False)
assert not audit_native.native_exemptions(audit_native.RECORD.read_bytes())
unknown = audit_native.inspect(cc, audit_native.RUNTIME[0])["declarations"]
cache = audit_native.inspect(cc, audit_native.RUNTIME[1])["declarations"]
for name, row in cache.items():
    if not row.get("storage"):
        assert row.get("proof") == name and row["assumes"] and "unverified" not in row
assert {name for name, row in unknown.items() if not row.get("storage")} == PROVEN | audit_native.CACHE_STUBS
assert unknown["cl_add"]["proof"] == "cl_add"
for name in audit_native.CACHE_STUBS:
    assert unknown[name]["proof"] == name and unknown[name]["assumes"] == ["local cache disabled"]
for name in ASSUMPTIONS:
    assert unknown[name]["proof"] == name and unknown[name]["assumes"]
try:
    check_macros(audit_native.source(audit_native.RUNTIME[0]).replace("sizeof(a)/", "sizeof(a)+"))
except ValueError:
    pass
else:
    raise AssertionError("incorrect bound macro accepted")
original = audit_native.syntax(cc, audit_native.RUNTIME[0])
check_intern(original, prove)
check_capture(original, prove)
check_strings(original, prove)


def declaration(ast, name):
    for item in ast.ext:
        # cl.h declares operator_name and both input readers before their bodies.
        if isinstance(item, c.Decl) and isinstance(item.type, c.FuncDecl):
            continue
        if getattr(getattr(item, "decl", item), "name", None) == name:
            return item
        if isinstance(item, c.Decl) and isinstance(item.type, c.Enum) and item.type.values:
            for enum in item.type.values.enumerators:
                if enum.name == name:
                    return enum
    raise AssertionError("missing declaration " + name)


def reject_decl(name, mutate, reason=None, *, source=original, checker=prove):
    ast = deepcopy(source)
    mutate(declaration(ast, name))
    try:
        checker(ast)
    except ValueError as error:
        if "C proof failed" not in str(error):
            raise
        if reason:
            assert reason in str(error), error
        return
    raise AssertionError("incorrect native operation was accepted: " + name)


def check_missing_rule():
    # A candidate record may report a missing proof, never grant one.
    # Exercise an isolated translation unit and an in-memory baseline.
    from unittest.mock import patch
    from pycparser import c_parser
    unit = "src/diagnostic.c"
    source = audit_native.syntax(cc, unit)
    source.ext.extend(c_parser.CParser().parse("int additional(void) {return 0;}").ext)
    with patch.object(audit_native, "syntax", return_value=source):
        graph = {unit: audit_native.inspect(cc, unit)}
    baseline = deepcopy(graph)
    extra = baseline[unit]["declarations"]["additional"]
    assert extra.pop("proof_required") and "unverified" not in extra
    extra["unverified"] = True
    for candidate in (graph, baseline):
        try:
            audit_native.check_native_graph(candidate, baseline)
        except ValueError as error:
            assert "additional requires a native proof rule" in str(error)
        else:
            raise AssertionError("an unchecked declaration inherited a C exemption")


def check_reference():
    from prove_reference import prove as prove_reference
    ast = audit_native.syntax(cc, "src/proof.c")
    expected = {"min64", "max64", "sign64", "constant", "interval",
                "narrow", "bound", "parallel", "scale", "refine", "add", "multiply",
                "checked", "compare", "advance", "mentions", "identical", "definition",
                "call", "expr", "entry_witness", "check_box", "verify"}
    checked = prove_reference(ast)
    assert set(checked) == expected
    entries = audit_native.inspect(cc, "src/proof.c")["declarations"]
    assert {k for k, v in entries.items() if "proof" in v} == expected
    for name in checked:
        assert entries[name]["proof"] == name and entries[name].get("assumes", []) == checked[name]
        assert "unverified" not in entries[name]

    def reject_ref(name, change):
        reject_decl(name, change, source=ast, checker=prove_reference)

    def change(name, edit):
        reject_ref(name, lambda f: edit(f.body.block_items))

    reject_ref("MAX_ARGS", lambda d: setattr(d.value, "value", "7"))
    reject_ref("MAX_FACTS", lambda d: setattr(d.value, "value", "31"))
    reject_ref("Value", lambda d: setattr(d.type.type.decls[1].type, "dim", c.Constant("int", "7")))
    reject_ref("limit", lambda d: setattr(d.init.right, "value", "55"))
    reject_ref("min64", lambda f: setattr(f.decl.type.type.type, "names", ["int"]))
    change("min64", lambda b: setattr(b[0].expr.cond, "op", ">"))
    change("max64", lambda b: setattr(b[0].expr.iffalse, "name", "a"))
    change("sign64", lambda b: setattr(b[0].expr.left, "op", ">="))
    change("constant", lambda b: b[0].expr.init.exprs.pop())
    change("interval", lambda b: setattr(b[0].expr.init.exprs[-1].expr, "op", "=="))
    change("narrow", lambda b: setattr(b[0].rvalue.name, "name", "min64"))
    change("bound", lambda b: setattr(b[0].cond.left, "op", "<="))
    change("parallel", lambda b: setattr(b[0].cond, "op", "<="))
    change("parallel", lambda b: setattr(b[0].stmt.cond.right.left, "name", "i"))
    change("scale", lambda b: setattr(b[0].cond, "op", "||"))
    change("scale", lambda b: setattr(b[0].cond.right.left, "op", ">="))
    change("scale", lambda b: setattr(b[0].cond.right.right.right.right.args.exprs[0], "name", "a"))
    change("scale", lambda b: b.reverse())
    change("refine", lambda b: b[4].stmt.block_items.pop(0))
    change("refine", lambda b: setattr(b[4].stmt.block_items[1].rvalue.name, "name", "max64"))
    change("refine", lambda b: setattr(b[6].cond, "op", "<="))
    change("refine", lambda b: setattr(b[6].stmt.block_items[3].init, "op", "+"))
    change("refine", lambda b: setattr(b[6].stmt.block_items[5].cond, "op", "<="))
    change("refine", lambda b: setattr(b[6].stmt.block_items[5].iffalse.iftrue.rvalue.args.exprs[1], "op", "-"))
    change("add", lambda b: setattr(b[0].init.exprs[0].expr.right, "op", "+"))
    change("add", lambda b: setattr(b[0].init.exprs[1].expr, "op", "&&"))
    change("add", lambda b: setattr(b[0].init.exprs[2].expr.right.cond, "op", "<"))
    change("add", lambda b: setattr(b[0].init.exprs[2].expr.right.iffalse.expr.field, "name", "lo"))
    change("add", lambda b: setattr(b[0].init.exprs[3].expr.right.iftrue.field, "name", "lo"))
    change("add", lambda b: setattr(b[2].cond, "op", "<="))
    change("add", lambda b: setattr(b[2].stmt.rvalue.right.left, "name", "i"))
    change("add", lambda b: setattr(b[3].expr.name, "name", "interval"))
    change("multiply", lambda b: setattr(b[0].cond, "op", "!="))
    change("multiply", lambda b: setattr(b[1].cond, "op", "||"))
    change("multiply", lambda b: setattr(b[1].iftrue.block_items[1].init.left.field, "name", "hi"))
    change("multiply", lambda b: setattr(b[1].iftrue.block_items[3].rvalue.name, "name", "max64"))
    change("multiply", lambda b: setattr(b[1].iftrue.block_items[4].stmt.rvalue.args.exprs[1], "name", "i"))
    change("multiply", lambda b: setattr(b[1].iftrue.block_items[5].rvalue.name, "name", "max64"))
    change("multiply", lambda b: setattr(b[3].init.right.field, "name", "lo"))
    change("multiply", lambda b: setattr(b[6].expr.args.exprs[0].args.exprs[1].name, "name", "max64"))
    change("multiply", lambda b: setattr(b[6].expr.args.exprs[1].args.exprs[0].args.exprs[0], "name", "z"))
    change("checked", lambda b: setattr(b[0].cond, "op", ">="))
    change("checked", lambda b: setattr(b[1].cond.left, "op", "<="))
    change("checked", lambda b: setattr(b[1].cond.right, "op", ">="))
    change("checked", lambda b: setattr(b[1].cond, "op", "&&"))
    change("compare", lambda b: setattr(b[1].stmt.block_items[0].expr, "value", "'>'"))
    change("compare", lambda b: setattr(b[1].stmt.block_items[0].stmts[0].cond.left, "op", "<="))
    change("compare", lambda b: b[1].stmt.block_items[2].stmts.pop())
    change("compare", lambda b: setattr(b[1].stmt.block_items[-1].stmts[0].iftrue.expr, "op", "!="))
    change("compare", lambda b: setattr(b[2].cond, "field", b[0].cond.left.field))
    change("compare", lambda b: setattr(b[3].cond, "op", ">"))
    change("compare", lambda b: setattr(b[4].init.cond, "op", "<="))
    change("compare", lambda b: setattr(b[5].cond, "op", "&&"))
    change("compare", lambda b: setattr(b[6].lvalue.subscript, "name", "replay"))
    change("compare", lambda b: setattr(b[7], "op", "p--"))
    change("compare", lambda b: setattr(b[8].rvalue, "op", "||"))
    change("compare", lambda b: setattr(b[9].stmt.block_items[4].stmts[0].expr, "op", "!="))
    change("advance", lambda b: setattr(b[0].stmt.block_items[0].init.expr.subscript, "op", "+"))
    change("advance", lambda b: setattr(b[0].stmt.block_items[1].cond, "op", "<="))
    change("advance", lambda b: setattr(b[0].stmt.block_items[1].iftrue.block_items[0], "op", "p--"))
    change("advance", lambda b: setattr(b[0].stmt.block_items[2], "op", "p++"))
    change("advance", lambda b: setattr(b[1].expr, "name", "true"))
    reject_ref("MAX_VARS", lambda d: setattr(d.value, "value", "31"))
    reject_ref("MAX_DEPTH", lambda d: setattr(d.value, "value", "65"))
    reject_ref("Expr", lambda d: setattr(d.type.type.decls[-1].type, "dim", c.Constant("int", "7")))
    reject_ref("Fn", lambda d: setattr(next(n for n in d.type.type.decls if n.name == "nodes").type,
                                      "dim", c.Constant("int", "1")))
    change("mentions", lambda b: setattr(b[0].cond, "op", "||"))
    change("mentions", lambda b: setattr(b[0].cond.right, "op", "!="))
    change("mentions", lambda b: setattr(b[1].cond, "op", "<="))
    change("mentions", lambda b: setattr(b[1].stmt.cond.args.exprs[0], "subscript", c.Constant("int", "0")))
    change("mentions", lambda b: setattr(b[1].stmt.cond.args.exprs[1], "name", "i"))
    change("identical", lambda b: setattr(b[0].cond.left, "op", "&&"))
    change("identical", lambda b: setattr(b[0].cond.right.right, "name", "NUM"))
    change("identical", lambda b: setattr(b[1].iftrue.expr.right.name, "name", "a"))
    change("identical", lambda b: setattr(b[2].iftrue.expr.right.field, "name", "value"))
    change("identical", lambda b: setattr(b[3].stmt.cond.expr.args.exprs[1], "subscript", c.Constant("int", "0")))
    change("identical", lambda b: setattr(b[3].cond, "op", "<="))
    change("definition", lambda b: setattr(b[1].cond.right, "name", "NE"))
    change("definition", lambda b: setattr(b[2].cond.right, "value", "1"))
    change("definition", lambda b: setattr(b[2].stmt.block_items[1].cond.left.right.right.right, "value", "0"))
    change("definition", lambda b: setattr(b[2].stmt.block_items[1].cond.right.args.exprs[0].name,
                                          "subscript", c.Constant("int", "0")))
    change("definition", lambda b: setattr(b[2].stmt.block_items[1].cond.right.args.exprs[1],
                                          "subscript", c.ID("i")))

    # A call sees public bounds and established equalities. Its argument
    # frame has neither a result cell nor any locals belonging to the callee.
    reject_ref("MAX_STEPS", lambda d: setattr(d.value, "value", "1000001"))
    reject_ref("MAX_PATHS", lambda d: setattr(d.value, "value", "1025"))
    change("call", lambda b: setattr(b[3].cond, "op", "<="))
    change("call", lambda b: setattr(b[3].stmt.block_items[2].cond, "op", "&&"))
    change("call", lambda b: setattr(b[4].cond, "op", "||"))
    change("call", lambda b: setattr(b[7].cond, "left", b[7].cond.left.expr))
    change("call", lambda b: setattr(b[7].iftrue.block_items[0].stmt.block_items[1].init.subscript, "op", "+"))

    def import_test(b):
        return b[7].iftrue.block_items[0].stmt.block_items[2]

    change("call", lambda b: setattr(import_test(b).cond, "right", import_test(b).cond.right.expr))
    change("call", lambda b: import_test(b).iftrue.block_items.pop(1))

    def division(b):
        return b[13].iftrue.block_items

    change("expr", lambda b: setattr(b[0].cond.left, "op", "p++"))
    change("expr", lambda b: setattr(b[6].iftrue.expr.args.exprs[0].subscript.iftrue, "value", "2"))
    change("expr", lambda b: setattr(b[7].iftrue.expr.cond.cond, "op", "!="))
    change("expr", lambda b: setattr(division(b)[0].cond.left, "op", "<"))
    change("expr", lambda b: setattr(division(b)[1].cond.right, "op", ">"))
    change("expr", lambda b: setattr(division(b)[3].iftrue.block_items[0].init, "op", "+"))
    change("expr", lambda b: setattr(division(b)[7].cond, "op", "||"))
    change("expr", lambda b: setattr(division(b)[12].expr.args.exprs[1].args.exprs[1].args.exprs[0], "name", "a"))

    def fact(b):
        return b[6].stmt.block_items[0].stmt.block_items

    change("entry_witness", lambda b: setattr(b[3].rvalue.left.left, "value", "2"))
    change("entry_witness", lambda b: setattr(b[6].cond.right, "value", "1"))
    change("entry_witness", lambda b: setattr(fact(b)[3].stmt.block_items[2].cond, "op", "&&"))
    change("entry_witness", lambda b: setattr(fact(b)[6].iftrue.expr, "name", "true"))
    change("entry_witness", lambda b: setattr(fact(b)[7].stmt.block_items[4].init.name, "name", "min64"))

    def path(b):
        return b[2].stmt.block_items

    def split(b):
        return b[0].stmt.block_items[7].iftrue.block_items

    change("check_box", lambda b: setattr(path(b)[8].cond.right, "op", "&&"))
    change("check_box", lambda b: setattr(path(b)[9].stmt.block_items[0], "init", c.ID("j")))
    change("check_box", lambda b: setattr(path(b)[11].cond, "op", "&&"))
    change("check_box", lambda b: setattr(path(b)[12].cond, "op", "||"))
    change("verify", lambda b: setattr(split(b)[0].cond.left.right, "op", "<"))
    for value in ("0", "2"):
        change("verify", lambda b: setattr(split(b)[2].rvalue.right, "value", value))
    change("verify", lambda b: b[0].stmt.block_items.pop())

    # Operand order of the exact scalar product and endpoint tests is immaterial.
    term = fact(declaration(ast, "entry_witness").body.block_items)[3].stmt.block_items[4].rvalue
    term.left, term.right = term.right, term.left
    for guard in (path(declaration(ast, "check_box").body.block_items)[11],
                  declaration(ast, "call").body.block_items[3].stmt.block_items[2]):
        guard.cond.left, guard.cond.right = guard.cond.right, guard.cond.left

    # Equivalent ties and the opposite ordering of the two cuts are fine.
    for name, op in (("min64", "<="), ("max64", ">=")):
        declaration(ast, name).body.block_items[0].expr.cond.op = op
    for name in ("bound", "scale"):
        guard = declaration(ast, name).body.block_items[0].cond
        if name == "scale":
            guard = guard.right
        guard.left, guard.right = guard.right, guard.left
    # k cannot be zero. Corner coverage is independent of reduction order.
    for field in declaration(ast, "add").body.block_items[0].init.exprs[2:]:
        field.expr.right.cond.op = ">="
    for op in declaration(ast, "multiply").body.block_items[6].expr.args.exprs:
        op.args.exprs.reverse()
    # Active signs cannot exceed the final sign. Order tests may swap
    # their operands when the inequality is reversed.
    declaration(ast, "advance").body.block_items[0].stmt.block_items[1].cond.op = "!="
    for name in ("checked", "compare"):
        guard = declaration(ast, name).body.block_items[0 if name == "checked" else 1]
        cond = guard.cond if name == "checked" else guard.stmt.block_items[0].stmts[0].cond.left
        cond.left, cond.right = cond.right, cond.left
        cond.op = "<" if name == "checked" else ">"
    # Equality is symmetric and the independent shape checks commute.
    for name in ("mentions", "identical"):
        test = declaration(ast, name).body.block_items[0].cond.left
        test.left, test.right = test.right, test.left
    test = declaration(ast, "definition").body.block_items[2].stmt.block_items[1].cond.left.right
    test.left, test.right = test.right, test.left
    assert prove_reference(ast) == checked


def check_parser():
    from prove_reference import prove_parser
    ast = audit_native.syntax(cc, "src/parse.c")
    checked = prove_parser(ast)
    entries = audit_native.inspect(cc, "src/parse.c")["declarations"]
    assert {k for k, v in entries.items() if "proof" in v} == set(checked) == {
        "parse", "next", "take", "need", "ident", "list", "operator_name", "field",
        "number", "bounds", "graph_range", "make", "append", "expression", "graph_expr",
        "spec", "function", "graph_function", "parse_text"}
    for name in checked:
        assert entries[name]["proof"] == name and entries[name].get("assumes", []) == checked[name]
        assert "unverified" not in entries[name]
    assert all(row.get("storage") or name in checked for name, row in entries.items())

    def reject_parser(name, edit):
        reject_decl(name, edit, source=ast, checker=prove_parser)

    def change(name, edit):
        reject_parser(name, lambda f: edit(f.body.block_items))

    reject_parser("token", lambda d: setattr(d.type.dim, "value", "65"))
    reject_parser("source", lambda d: setattr(d.type.dim, "value", "262144"))
    reject_parser("p", lambda d: setattr(d.init, "name", "words"))
    change("parse", lambda b: setattr(b[1].cond.left.right, "op", ">"))
    change("parse", lambda b: setattr(b[1].cond, "right", c.Constant("int", "0")))
    change("parse_text", lambda b: setattr(b[0].cond, "op", ">"))
    change("parse_text", lambda b: setattr(b[2].rvalue, "value", "1"))
    change("parse_text", lambda b: setattr(b[3].cond.left, "op", ">"))
    change("next", lambda b: setattr(b[0].stmt.block_items[1].cond.right.left.subscript, "value", "2"))
    change("next", lambda b: b[2].iftrue.block_items.pop(2))
    change("next", lambda b: b[2].iffalse.iffalse.iffalse.iftrue.block_items.pop(1))
    change("next", lambda b: setattr(b[0].stmt.block_items[0].cond.right.right, "value", "'/'"))
    change("next", lambda b: setattr(b[2].iffalse.cond.left.args.exprs[0].to_type.type.type, "names", ["char"]))
    change("next", lambda b: setattr(b[4].cond, "op", ">="))
    change("next", lambda b: setattr(b[6].rvalue, "value", "1"))
    # The unquote overlaps its input and the persistent copy includes NUL.
    change("ident", lambda b: setattr(b[0].iftrue.block_items[2].name, "name", "memcpy"))
    change("ident", lambda b: setattr(b[0].iftrue.block_items[4].cond, "op", "<="))
    change("ident", lambda b: setattr(b[1].cond, "op", "||"))
    change("ident", lambda b: setattr(b[2].init.right, "value", "0"))
    change("ident", lambda b: setattr(b[3].cond, "op", ">="))
    change("ident", lambda b: b.insert(5, b.pop(7)))
    change("spec", lambda b: b.append(c.UnaryOp("p++", c.ID("nr"))))
    reject_parser("refs", lambda d: setattr(d.type.dim, "name", "MAX_ARGS"))
    # Only the prior list prefix is inspected before linking the fresh cell.
    def change_step(edit):
        change("list", lambda b: edit(b[4].stmt.block_items))

    change_step(lambda b: setattr(b[0].cond, "op", ">"))
    change_step(lambda b: setattr(b[1].init.expr.subscript, "op", "++"))
    change_step(lambda b: b.insert(3, b.pop(4)))
    change_step(lambda b: setattr(b[3].next.rvalue.name, "name", "r"))
    change_step(lambda b: setattr(b[5].rvalue, "expr", c.ID("head")))
    reject_parser("ops", lambda d: setattr(d.init.exprs[-2].exprs[0], "value", '"?"'))
    change("operator_name", lambda b: setattr(b[0].stmt.cond, "op", "!="))
    change("operator_name", lambda b: setattr(b[1].expr, "value", '""'))
    change("take", lambda b: setattr(b[0].cond, "op", "+"))
    change("take", lambda b: b.insert(0, b.pop(1)))
    change("need", lambda b: setattr(b[0].cond.expr.name, "name", "same"))
    change("field", lambda b: b.reverse())
    change("number", lambda b: setattr(b[0].cond.expr.args.exprs[0].to_type.type.type, "names", ["char"]))
    change("number", lambda b: b.pop(1))
    change("number", lambda b: setattr(b[1].cond.right, "op", "&&"))
    change("number", lambda b: setattr(b[1].cond.right.right.subscript, "value", "2"))
    change("number", lambda b: setattr(b[2].type.type, "names", ["int"]))
    change("number", lambda b: setattr(b[2].init.args.exprs[2], "value", "0"))
    change("number", lambda b: setattr(b[3].iftrue.rvalue, "op", "+"))
    change("number", lambda b: setattr(b[4].cond.left, "op", "<="))
    change("number", lambda b: setattr(b[4].cond.right, "op", ">="))
    change("number", lambda b: setattr(b[4].cond, "op", "&&"))
    change("number", lambda b: b.insert(4, b.pop(5)))
    change("number", lambda b: setattr(b[6].expr.expr, "name", "negative"))
    for name, start in (("bounds", 1), ("graph_range", 2)):
        change(name, lambda b: setattr(b[start].lvalue.field, "name", "hi"))
        change(name, lambda b: setattr(b[start + 1].args.exprs[0], "value", '":"'))
        change(name, lambda b: setattr(b[start + 2].rvalue.args.exprs[0].args.exprs[0], "value", '"+"'))
        change(name, lambda b: setattr(b[-2].cond, "op", ">="))
    # Exchanging the operands and reversing the strict comparison
    # preserves acceptance of both singleton and nonempty ranges.
    for name in ("bounds", "graph_range"):
        test = declaration(ast, name).body.block_items[-2].cond
        test.left, test.right, test.op = test.right, test.left, "<"
    for name, index in (("next", 4), ("ident", 3)):
        test = declaration(ast, name).body.block_items[index].cond
        test.left, test.right, test.op = test.right, test.left, "<"
    declaration(ast, "list").body.block_items[4].stmt.block_items[0].cond.op = ">="
    reject_parser("MAX_EXPR", lambda d: setattr(d.value, "value", "8191"))
    reject_parser("MAX_DEPTH", lambda d: setattr(d.value, "value", "63"))
    reject_parser("pool", lambda d: setattr(d.type.dim, "name", "MAX_ARGS"))
    reject_parser("ne", lambda d: setattr(d, "init", c.Constant("int", "1")))
    change("next", lambda b: b.append(c.UnaryOp("p++", c.ID("ne"))))
    change("make", lambda b: setattr(b[0].cond, "op", ">"))
    change("make", lambda b: setattr(b[1].init.expr.subscript, "op", "++"))
    change("make", lambda b: setattr(b[4].rvalue, "value", "0"))
    change("make", lambda b: b.insert(0, b.pop(1)))
    change("append", lambda b: setattr(b[0].cond, "op", ">"))
    change("append", lambda b: setattr(b[1].cond, "op", ">"))
    change("append", lambda b: setattr(b[2].cond, "op", ">"))
    change("append", lambda b: setattr(b[2].iftrue.rvalue.right, "value", "2"))
    change("append", lambda b: setattr(b[3].lvalue.subscript, "op", "++"))
    change("append", lambda b: setattr(b[3].rvalue, "name", "e"))
    change("append", lambda b: b.insert(1, b.pop(2)))
    # Both readers bound recursion before descending. Every binary step
    # consumes an operator and recurses above its own precedence.
    for name in ("expression", "graph_expr"):
        change(name, lambda b: setattr(b[0].cond, "op", ">="))
    change("expression", lambda b: setattr(b[0].cond.right.left, "value", "1"))
    change("expression", lambda b: b[4].stmt.block_items.pop(4))
    change("expression", lambda b: setattr(b[4].stmt.block_items[2].cond, "op", "<="))
    change("expression", lambda b: setattr(b[4].stmt.block_items[6].args.exprs[1].args.exprs[0].right, "value", "0"))
    change("expression", lambda b: setattr(b[5].cond, "op", "||"))
    change("expression", lambda b: b[5].iftrue.block_items.insert(1, b[5].iftrue.block_items.pop(2)))
    change("graph_expr", lambda b: setattr(b[6].next, "op", "p--"))
    change("graph_expr", lambda b: b.pop(7))
    change("graph_expr", lambda b: setattr(b[6].stmt.block_items[0].type.dim, "value", "4"))
    change("graph_expr", lambda b: setattr(b[9].stmt.args.exprs[1].args.exprs[0].right, "value", "0"))
    change("graph_expr", lambda b: setattr(b[11].cond.right.right, "value", "2"))
    change("graph_expr", lambda b: setattr(b[12].init.iffalse.iftrue, "value", "2"))

    # Only graph mode advances the two declaration cursors in lockstep.
    # Bounds always precede the use of the old cursor as an array index.
    for name in ("spec", "function", "graph_function"):
        change(name, lambda b: setattr(b[0].cond, "op", ">"))
        change(name, lambda b: setattr(b[1].init.expr.subscript, "op", "++"))
    change("graph_function", lambda b: setattr(b[2].init.expr.subscript.expr, "name", "nfunc"))
    for name, index in (("spec", 4), ("graph_function", 19)):
        change(name, lambda b: setattr(b[index].iftrue.block_items[0].stmt.block_items[0].cond, "op", ">"))
    for name, index in (("function", 8), ("graph_function", 32)):
        change(name, lambda b: setattr(b[index].stmt.block_items[0].cond, "op", ">"))
        change(name, lambda b: setattr(b[index].stmt.block_items[1].init.expr.subscript, "op", "++"))
    change("spec", lambda b: setattr(b[13].lvalue.field, "name", "pre"))
    change("function", lambda b: b[8].stmt.block_items.pop())
    change("graph_function", lambda b: b.pop(33))
    change("parse_text", lambda b: b.insert(5, b.pop(4)))
    change("parse_text", lambda b: setattr(b[4].rvalue.left.subscript.args.exprs[1], "value", '" /"'))
    change("parse_text", lambda b: b[6].iftrue.block_items.pop(0))
    change("parse_text", lambda b: setattr(b[6].iftrue.block_items[6].stmt.block_items[0].name, "name", "function"))
    change("parse_text", lambda b: b[6].iftrue.block_items.pop(-2))
    change("parse_text", lambda b: b[6].iftrue.block_items.pop())
    change("parse_text", lambda b: b.pop(8))
    # The cursor cannot exceed capacity. Reversing an order comparison
    # with both operands exchanged is equivalent for all depth pairs.
    # Two spelling bytes, two quotes and the terminating zero suffice.
    declaration(ast, "graph_expr").body.block_items[6].stmt.block_items[0].type.dim.value = "5"
    declaration(ast, "make").body.block_items[0].cond.op = ">="
    for name in ("spec", "function", "graph_function"):
        declaration(ast, name).body.block_items[0].cond.op = ">="
    for item in declaration(ast, "append").body.block_items[:3]:
        item.cond.left, item.cond.right = item.cond.right, item.cond.left
        item.cond.op = "<="
    assert prove_parser(ast) == checked


def check_resolution():
    from prove_reference import prove_same, prove_resolver

    header = audit_native.syntax(cc, "src/cl.h")
    checked = prove_same(header)
    assert set(checked) == {"same"}
    reject_decl("same", lambda fn: setattr(fn.body.block_items[0].expr, "op", "<="),
                source=header, checker=prove_same)
    ast = audit_native.syntax(cc, "src/resolve.c")
    checked = prove_resolver(ast)
    entries = audit_native.inspect(cc, "src/resolve.c")["declarations"]
    assert {name for name, d in entries.items() if "proof" in d} == set(checked) == {
        "find_fn", "require_edge", "exact", "slot_name", "bind_expr", "visit", "order_fn", "resolve"}
    assert all(entries[n]["proof"] == n and entries[n].get("assumes", []) == terms
               and "unverified" not in entries[n] for n, terms in checked.items())

    def change(name, edit):
        reject_decl(name, lambda f: edit(f.body.block_items), source=ast, checker=prove_resolver)

    reject_decl("MAX_FN", lambda item: setattr(item.value, "value", "63"), source=ast, checker=prove_resolver)
    reject_decl("funcs", lambda item: setattr(item.type.dim, "name", "MAX_ARGS"),
                source=ast, checker=prove_resolver)
    change("same", lambda b: setattr(b[0].expr, "op", "!="))
    change("find_fn", lambda b: setattr(b[0].cond, "op", "<="))
    change("find_fn", lambda b: setattr(b[0].stmt.iftrue.expr.expr, "subscript", c.Constant("int", "0")))
    change("find_fn", lambda b: setattr(b[1], "expr", c.ID("funcs")))
    change("require_edge", lambda b: setattr(b[0].next, "rvalue", c.ID("list")))
    change("require_edge", lambda b: setattr(b[0].stmt.cond.args.exprs[1].name.name, "name", "list"))
    change("require_edge", lambda b: setattr(b[0].stmt.iftrue.block_items[0].rvalue, "name", "false"))
    change("require_edge", lambda b: b[0].stmt.iftrue.block_items.pop())
    change("require_edge", lambda b: b.pop())
    change("exact", lambda b: setattr(b[0].stmt, "cond", b[0].stmt.cond.expr))
    change("exact", lambda b: setattr(b[0].stmt.iftrue.args.exprs[1], "value", '"missing-dependency"'))
    change("slot_name", lambda b: setattr(b[1].expr.cond, "op", "<="))
    change("slot_name", lambda b: setattr(b[1].expr.iffalse.name.name.subscript, "op", "+"))

    for flag in ("scheduled", "saw_result"):
        reject_decl("find_fn", lambda f: f.body.block_items.append(c.ID(flag)), "private " + flag,
                    source=ast, checker=prove_resolver)
    # Restrict result to POST and bind both the function and the intent edge.
    change("bind_expr", lambda b: setattr(b[2].cond, "op", "<="))
    change("bind_expr", lambda b: setattr(b[4].iftrue.block_items[0].cond.left.right, "name", "PRE"))
    change("bind_expr", lambda b: setattr(b[4].iftrue.block_items[1].init.right.iftrue.right, "value", "0"))
    for i in (3, 4, 7):
        change("bind_expr", lambda b: b[5].iftrue.block_items.pop(i))
    change("bind_expr", lambda b: setattr(b[5].iftrue.block_items[5].cond, "op", ">"))
    change("bind_expr", lambda b: setattr(b[6].iftrue.block_items[0].cond.right, "op", "=="))
    change("bind_expr", lambda b: setattr(b[8].stmt.cond, "op", "=="))
    change("bind_expr", lambda b: setattr(b[9].expr.right.right, "name", "LE"))
    # A visit must mark before descending and publish once, in postorder.
    for name, mark, publish in (("visit", 3, 7), ("order_fn", 2, 4)):
        change(name, lambda b: setattr(b[mark - 2].cond.right, "value", "1"))
        change(name, lambda b: b.insert(mark + 1, b.pop(mark)))
        change(name, lambda b: setattr(b[publish].lvalue.subscript, "op", "++"))
    change("visit", lambda b: b.pop(5))
    change("order_fn", lambda b: setattr(b[3].stmt.cond, "op", "<="))
    change("order_fn", lambda b: b.insert(3, b.pop(4)))
    change("resolve", lambda b: b[1].stmt.block_items.pop(4))
    change("resolve", lambda b: b.pop(2))
    for i in (4, 7, 8):  # reset result, reject unreachable nodes, check unused intent edges
        change("resolve", lambda b: b[3].stmt.block_items.pop(i))
    change("resolve", lambda b: b.insert(3, b.pop(4)))

    # Accept equivalent comparisons even if they use the opposite operand order.
    for name, index, op in (("same", 0, "=="), ("slot_name", 1, ">")):
        value = declaration(ast, name).body.block_items[index].expr
        cond = value if index == 0 else value.cond
        cond.left, cond.right, cond.op = cond.right, cond.left, op
    for name, index in (("visit", 1), ("order_fn", 0)):
        cond = declaration(ast, name).body.block_items[index].cond
        cond.left, cond.right = cond.right, cond.left
    assert prove_resolver(ast) == checked


def check_run():
    from prove_reference import prove_run
    ast = audit_native.syntax(cc, "src/run.c")
    checked = prove_run(ast)
    entries = audit_native.inspect(cc, "src/run.c")["declarations"]
    assert {name for name, d in entries.items() if "proof" in d} == set(checked) == {"lookup", "eval"}
    assert all(entries[n]["proof"] == n and entries[n].get("assumes", []) == terms
               and "unverified" not in entries[n] for n, terms in checked.items())

    def change(name, edit):
        reject_decl(name, lambda f: edit(f.body.block_items), source=ast, checker=prove_run)

    reject_decl("MAX_STEPS", lambda d: setattr(d.value, "value", "999999"), source=ast, checker=prove_run)
    reject_decl("lookup", lambda f: f.body.block_items.append(c.ID("steps")), "private steps",
                source=ast, checker=prove_run)
    change("lookup", lambda b: setattr(b[0].type, "dim", c.ID("MAX_VARS")))
    change("lookup", lambda b: setattr(b[2].stmt.block_items[1].cond.left, "op", "<="))
    change("lookup", lambda b: b.insert(2, b.pop(3)))
    change("lookup", lambda b: setattr(b[4].stmt.block_items[0], "init", c.ID("j")))
    change("lookup", lambda b: setattr(b[5].expr.subscript.right, "value", "0"))
    change("eval", lambda b: setattr(b[0].cond.left, "op", "p++"))
    change("eval", lambda b: setattr(b[3].iftrue.block_items[1].stmt.lvalue, "subscript", c.Constant("int", "0")))
    change("eval", lambda b: setattr(b[4].type.type, "names", ["int32_t"]))
    change("eval", lambda b: setattr(b[7].iftrue.expr.args.exprs[0].subscript.iftrue, "value", "2"))
    change("eval", lambda b: b.insert(8, b.pop(10)))
    change("eval", lambda b: setattr(b[11].cond, "op", "&&"))
    for i in (0, 1):
        change("eval", lambda b: b[11].iftrue.block_items.pop(i))
    change("eval", lambda b: setattr(b[12].stmt.block_items[6].stmts[0].rvalue, "op", "/"))
    change("eval", lambda b: setattr(b[12].stmt.block_items[9].stmts[0].expr, "op", "<"))
    change("eval", lambda b: setattr(b[13].cond.right, "op", ">="))

    # Reversing the operand order and the inequality preserves all three orders.
    guard = declaration(ast, "lookup").body.block_items[2].stmt.block_items[1].cond.left
    guard.left, guard.right, guard.op = guard.right, guard.left, ">"
    assert prove_run(ast) == checked


def check_reference_io():
    from prove_reference import prove_diagnostic, prove_emit, prove_main

    def reader(file, check, names):
        source = audit_native.syntax(cc, file)
        verified = check(source)
        meta = audit_native.inspect(cc, file)["declarations"]
        assert set(verified) == set(names.split()) == {k for k in meta if not meta[k].get("storage")}
        for name, assumptions in verified.items():
            assert meta[name]["proof"] == name and assumptions == meta[name]["assumes"]
            assert "unverified" not in meta[name]

        def change(name, edit):
            reject_decl(name, lambda fn: edit(fn.body.block_items), source=source, checker=check)
        return source, change

    ast, change = reader("src/emit.c", prove_emit, "names tree graph source_expr print_source emit_c")
    change("names", lambda b: setattr(b[1].next, "op", "+="))
    change("tree", lambda b: setattr(b[4].cond, "op", "<="))
    change("tree", lambda b: setattr(b[1].iftrue.block_items[0].args.exprs[0], "value", '"%d"'))
    change("graph", lambda b: setattr(b[1].stmt.block_items[7].args.exprs[0].field, "name", "post"))
    change("graph", lambda b: setattr(b[0].args.exprs[0], "value", '"@fn@"'))
    change("print_source", lambda b: setattr(b[0].stmt.block_items[12].stmt.block_items[1].cond, "op", "!="))
    change("source_expr", lambda b: setattr(b[3].iftrue.args.exprs[0].iffalse, "value", '"(%s "'))
    change("source_expr", lambda b: setattr(b[5].cond, "op", ">="))
    change("source_expr", lambda b: setattr(b[6].iftrue.block_items[1].args.exprs[0].subscript, "value", "1"))
    change("emit_c", lambda b: setattr(b[6].stmt.block_items[1].args.exprs[2], "op", "-"))
    change("emit_c", lambda b: setattr(b[6].stmt.block_items[2].args.exprs[0], "value", '"%d"'))
    change("emit_c", lambda b: b.pop(7))
    # >1 and >=2 agree for every operator arity.
    guard = declaration(ast, "source_expr").body.block_items[5].cond
    guard.op, guard.right.value = ">=", "2"
    prove_emit(ast)

    ast, change = reader("src/main.c", prove_main, "main usage")
    change("usage", lambda b: setattr(b[1].expr, "value", "0"))
    change("main", lambda b: setattr(b[6].cond.expr.left.right.right, "op", ">"))
    change("main", lambda b: b.insert(10, b.pop(11)))
    change("main", lambda b: setattr(b[11].cond, "op", "=="))
    change("main", lambda b: setattr(b[14].iftrue.block_items[0].cond, "op", "<="))
    change("main", lambda b: setattr(b[15].expr.cond, "op", "&&"))

    def conversion(b):
        run = b[14].iffalse.iffalse.iffalse.block_items[3].iffalse
        return run.block_items[2].stmt.block_items

    change("main", lambda b: setattr(conversion(b)[2].init.args.exprs[0].subscript.left, "value", "3"))
    change("main", lambda b: setattr(conversion(b)[3].cond.right, "op", ">="))
    guard = declaration(ast, "main").body.block_items[0].cond
    guard.left, guard.right, guard.op = guard.right, guard.left, ">"
    prove_main(ast)

    _, change = reader("src/diagnostic.c", prove_diagnostic, "fail")
    change("fail", lambda b: setattr(b[2].args.exprs[1], "name", "code"))
    change("fail", lambda b: b.insert(3, b.pop(4)))
    change("fail", lambda b: setattr(b[6].args.exprs[0], "value", "0"))


check_missing_rule()
check_reference()
check_reference_io()
check_parser()
check_resolution()
check_run()


def reject(name, mutate, reason=None):
    reject_decl(name, lambda f: mutate(f.body.block_items), reason)


reject("cl_index", lambda b: setattr(b[0].cond.right, "op", ">"))
reject("cl_add", lambda b: setattr(b[0].cond.left.right, "op", "<"))
reject("cl_sub", lambda b: setattr(b[0].cond.right.right.right, "op", "-"))
reject("cl_mul", lambda b: setattr(b[0].cond.iftrue.iftrue, "op", "<"))
reject("cl_div", lambda b: setattr(b[0].cond, "op", "&&"))
reject("cl_mod", lambda b: setattr(b[1].expr, "op", "/"))
reject("cl_stop", lambda b: b[0].args.exprs.__setitem__(2, c.BinaryOp("+", c.ID("message"), c.Constant("int", "99999"))))
reject("cl_enter", lambda b: setattr(b[0].cond, "op", ">"))
reject("cl_leave", lambda b: setattr(b[0].cond, "op", "<"))
reject("cl_leave", lambda b: setattr(b[1], "op", "++"))
reject("cl_leave", lambda b: setattr(b[2].expr, "name", "cl_depth"))
reject("z_number", lambda b: setattr(b[2].rvalue, "value", "1"))
reject("z_number", lambda b: setattr(b[3].init.args.exprs[2], "value", "0"))
reject("z_number", lambda b: setattr(b[4], "cond", b[4].cond.left))
reject("z_num", lambda b: setattr(b[0].type.dim, "value", "20"))
reject("z_num", lambda b: setattr(b[1].init.args.exprs[2], "value", '"%ld"'))
reject("z_num", lambda b: setattr(b[2].cond.right, "op", ">"))
reject("z_num", lambda b: setattr(b[3].expr.args.exprs[1], "expr", c.ID("x")))
reject("z_warn", lambda b: b[0].args.exprs.__setitem__(0, c.ID("x")))
reject("z_warnNum", lambda b: setattr(b[0].args.exprs[1], "value", '"%s"'))
reject("z_failAt", lambda b: setattr(b[0].iftrue.args.exprs[2].cond, "op", ">="))
reject("z_failAt", lambda b: setattr(b[2].args.exprs[0], "value", "0"))
reject("z_read", lambda b: setattr(b[2].type.dim.right, "value", "0"))
reject("z_read", lambda b: setattr(b[3].init.args.exprs[1], "value", "2"))
reject("z_read", lambda b: setattr(b[5].iftrue.rvalue, "value", "0"))
reject("z_read", lambda b: setattr(b[6].cond.left.right, "op", ">"))
reject("z_read", lambda b: setattr(b[6], "cond", b[6].cond.left))
reject("z_matchFile", lambda b: setattr(b[6].cond, "op", "<="))
reject("z_matchFile", lambda b: setattr(b[6].stmt.block_items[0].init, "op", "+"))
reject("z_matchFile", lambda b: setattr(b[6].stmt.block_items[1].cond, "op", "<"))
reject("z_matchFile", lambda b: setattr(b[6].stmt.block_items[2].cond, "op", "&&"))
reject("z_matchFile", lambda b: setattr(b[6].stmt.block_items[3], "op", "-="))
reject("z_matchFile", lambda b: setattr(b[7].iftrue.block_items[-1].rvalue, "op", "!="))
reject("z_matchFile", lambda b: setattr(b[10].args.exprs[0], "name", "block"))
reject("z_matchFile", lambda b: setattr(b[11].cond, "name", "match"))
reject_decl("cl_intern", lambda f: setattr(f.decl, "funcspec", ["_Noreturn"]))
reject("cl_s", lambda b: setattr(b[0].expr.args.exprs[1], "name", c.ID("z_nargs")))
reject("cl_literal", lambda b: setattr(b[0].cond, "op", "-"))
reject("cl_literal", lambda b: setattr(b[0].iftrue, "rvalue", c.Constant("int", "1")))
reject("cl_literal", lambda b: setattr(b[0].iftrue.lvalue, "expr", c.ID("s")))
reject("cl_literal", lambda b: setattr(b[1], "expr", c.Constant("int", "0")))
reject("cl_intern", lambda b: setattr(b[5].iftrue.expr.args.exprs[0], "value", 'L"text capacity"'))
reject("z_nargs", lambda b: setattr(b[0].expr, "name", "cl_used"))
reject("z_arg", lambda b: setattr(b[0].expr.args.exprs[0], "subscript", c.ID("k")))
reject("z_arg", lambda b: setattr(b[0].expr.args.exprs[0].subscript.args.exprs[1], "name", "cl_last"))
reject_decl("cl_ac", lambda d: setattr(d.type.type, "names", ["short"]))
reject_decl("cl_av", lambda d: setattr(d.type, "type", d.type.type.type))
reject_decl("STR_BUCKETS", lambda d: setattr(d.value, "value", "65535"))

for variant in ("target", "prototype"):
    altered = deepcopy(original)
    if variant == "target":
        altered.ext = [d for d in altered.ext if not isinstance(d, c.StaticAssert)]
    else:
        prototype = deepcopy(declaration(altered, "cl_s").decl)
        prototype.funcspec = ["_Noreturn"]
        altered.ext.insert(0, prototype)
    try:
        prove(altered)
    except ValueError as error:
        assert "C proof failed" in str(error), error
    else:
        raise AssertionError("invalid native " + variant + " accepted")

# Test both kinds of endpoints, the checked handle and the actual returned
# offset. A read at length is outside the payload even though a NUL follows.
reject_decl("STR_COUNT", lambda d: setattr(d.value, "value", "65537"), "compiler name indexes")
reject_decl("cl_len", lambda d: setattr(d.type.dim, "name", "STR_BYTES"))
reject_decl("z_part", lambda f: setattr(f.decl.type.args.params[2].type.type, "names", ["int"]))
reject("cl_ptr", lambda b: setattr(b[0].cond.left, "op", "<="))
reject("cl_ptr", lambda b: setattr(b[0].cond.right, "op", "<"))
reject("cl_ptr", lambda b: setattr(b[1].expr.right.name, "name", "cl_len"))
reject("z_len", lambda b: setattr(b[0].args.exprs[0], "name", "cl_last"))
reject("z_len", lambda b: setattr(b[1].expr.name, "name", "cl_off"))
reject("z_byte", lambda b: setattr(b[1].expr.cond.right, "op", "<="))
reject("z_byte", lambda b: setattr(b[1].expr.cond.left, "op", ">"))
reject("z_byte", lambda b: setattr(b[1].expr.iftrue.to_type.type.type, "names", ["signed", "char"]))
reject("z_byte", lambda b: setattr(b[1].expr.iffalse, "value", "1"))
reject("z_part", lambda b: setattr(b[1].cond.right, "op", ">="))
reject("z_part", lambda b: setattr(b[2].expr.args.exprs[0].right, "name", "n"))
reject("z_part", lambda b: setattr(b[2].expr.args.exprs[1].expr, "name", "start"))


def premature_difference(body):
    # Same logical disjunction. At start == LLONG_MIN, evaluating
    # length-start before the negative-start test has undefined behavior.
    guard = body[1].cond
    guard.left, guard.right = guard.right, guard.left


def unchecked_end(body):
    # Replacing n > length-start by start+n > length overflows for large n.
    guard = body[1].cond.right
    guard.left, guard.right = c.BinaryOp("+", guard.right.right, guard.left), guard.right.left


reject("z_part", premature_difference, "signed overflow in text guard")
reject("z_part", unchecked_end, "signed overflow in text guard")

# A different correct AST is accepted. Once start and n are nonnegative,
# n > length-start already excludes every start beyond the end.
alternative = deepcopy(original)
part = declaration(alternative, "z_part").body.block_items[1].cond
part.left = part.left.left
byte = declaration(alternative, "z_byte").body.block_items[1].expr
byte.cond = c.UnaryOp("!", byte.cond)
byte.iftrue, byte.iffalse = byte.iffalse, byte.iftrue
prove(alternative)

# Only the default proof is run. Its premises must hold in every linked
# translation unit, including code conditionally included with the cache.
runtime_shape = audit_native.runtime_variant(original)
part_ast = audit_native.syntax(cc, audit_native.RUNTIME[0], ("CL_PART",))
owner_ast = audit_native.syntax(cc, audit_native.RUNTIME[0], ("CL_OWNER", "_WIN32", "CLC_LOCAL_CACHE"))
cache_api = audit_native.cache_functions(audit_native.syntax(cc, audit_native.RUNTIME[1]))
check_cache_mutations(owner_ast)
check_row_mutations(owner_ast)
check_file_mutations(owner_ast)
check_commit_mutations(owner_ast)


def reject_variant(ast, mode, symbol, change, reason):
    copy = deepcopy(ast)
    change(declaration(copy, symbol))
    try:
        audit_native.runtime_variant(copy, mode, runtime_shape, cache_api if ast is owner_ast else None)
    except ValueError as error:
        assert reason in str(error), error
        return
    raise AssertionError("incorrect runtime variant accepted: " + symbol)


reject_variant(part_ast, "CL_PART", "cl_pool", lambda d: setattr(d, "storage", ["static"]), "ownership")
reject_variant(part_ast, "CL_PART", "cl_capture", lambda d: setattr(d, "storage", ["static"]), "ownership")
reject_variant(part_ast, "CL_PART", "cl_written", lambda d: setattr(d.type.type, "names", ["int"]), "layout")
reject_variant(owner_ast, "CL_OWNER", "cl_capacity", lambda d: setattr(d, "init", c.Constant("int", "1")), "layout")
reject_variant(owner_ast, "CL_OWNER", "cl_body_limit", lambda d: setattr(d.type.type, "names", ["size_t"]), "layout")
reject_variant(owner_ast, "CL_OWNER", "cl_depth", lambda d: setattr(d, "storage", ["static"]), "ownership")
reject_variant(original, None, "z_warn",
               lambda f: f.body.block_items.insert(0, c.UnaryOp("++", c.ID("cl_depth"))), "depth access")
reject_variant(original, None, "z_warn",
               lambda f: f.body.block_items.insert(0, c.UnaryOp("&", c.ID("cl_capture"))), "capture state")
reject_variant(part_ast, "CL_PART", "cl_off", lambda d: setattr(d.type.type.type, "names", ["unsigned"]), "layout")
reject_variant(part_ast, "CL_PART", "cl_map", lambda d: setattr(d.type.dim, "name", "STR_COUNT"), "layout")
reject_variant(part_ast, "CL_PART", "z_cacheGet",
               lambda f: f.decl.type.args.params.pop(), "builtin parameters")
reject_variant(owner_ast, "CL_OWNER", "z_cachePut",
               lambda f: setattr(f.decl.type.args.params[-1].type.type, "names", ["int"]), "builtin parameters")
reject_variant(owner_ast, "CL_OWNER", "z_cacheOpen",
               lambda f: setattr(f.decl.type.type.type, "names", ["int"]), "builtin definition")
reject_variant(part_ast, "CL_PART", "z_cacheCommit",
               lambda f: setattr(f.decl.type, "args", None), "builtin definition")
reject_variant(original, None, "z_read",
               lambda f: setattr(f.decl, "name", "z_unknown"), "builtin definition")
reject_variant(part_ast, "CL_PART", "z_cacheOpen",
               lambda f: setattr(f.body.block_items[-1].expr, "value", "1"), "disabled cache")
reject_variant(original, None, "z_cachePut",
               lambda f: setattr(f.body.block_items[0], "expr", c.UnaryOp("p++", c.ID("kind"))),
               "side effect in disabled cache")
reject_variant(owner_ast, "CL_OWNER", "z_cacheCommit",
               lambda f: f.body.block_items.insert(0, c.Return(c.Constant("int", "0"))), "enabled cache")
reject_variant(owner_ast, "CL_OWNER", "cl_used", lambda d: setattr(d.init, "value", "0"), "initial state")
reject_variant(owner_ast, "CL_OWNER", "STR_BYTES", lambda e: setattr(e.value, "value", "65536"), "capacity")
reject_variant(part_ast, "CL_PART", "cl_ptr",
               lambda f: setattr(f.body.block_items[0].cond.right, "op", ">="), "verified definition")
reject_variant(original, None, "z_put",
               lambda f: setattr(f.body.block_items[0].init.args.exprs[0], "name", "cl_used"), "validated length")
reject_variant(original, None, "z_put",
               lambda f: setattr(f.body.block_items[1].expr.args.exprs[1].expr, "subscript", c.Constant("int", "0")),
               "validated length")
reject_variant(original, None, "z_nargs",
               lambda f: f.body.block_items.insert(0, c.UnaryOp("p++", c.ID("cl_last"))), "direct text table")


def write_through_handle(f):
    from pycparser import c_parser
    code = "void overwrite(int x) { ((char *)cl_ptr(x))[0] = 0; }"
    f.body.block_items.insert(0, c_parser.CParser().parse(code).ext[0].body.block_items[0])


reject_variant(original, None, "z_warn", write_through_handle, "writable pointer")
reject_variant(owner_ast, "CL_OWNER", "cache_close",
               lambda f: f.body.block_items.append(c.UnaryOp("&", c.ID("cl_map"))), "direct text table")
print("Invalid C guards, table accesses and linkage were rejected. Equivalent text predicates passed.")

