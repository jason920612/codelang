"""Mutation checks for the mathematical rules and native C dependency graph."""
from copy import deepcopy
from pathlib import Path
import sys
from pycparser import c_ast as c

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import audit_native
from prove_runtime import check_macros, prove
from intern_rules import check_intern

cc = sys.argv[1]
audit_native.audit(cc, False)
unknown = audit_native.inspect(cc, audit_native.RUNTIME[0], {})["declarations"]
assert unknown["z_read"].get("proof_required") is True
assert "unverified" not in unknown["z_read"]
assert unknown["cl_add"]["proof"] == "cl_add"
for name in audit_native.CACHE_STUBS:
    assert unknown[name]["proof"] == name and unknown[name]["assumes"] == ["local cache disabled"]
for name in ("cl_ptr", "z_len", "z_byte", "z_part", "cl_intern", "cl_s", "cl_literal", "z_arg", "z_nargs"):
    assert unknown[name]["proof"] == name and unknown[name]["assumes"]
try:
    check_macros(audit_native.source(audit_native.RUNTIME[0]).replace("sizeof(a)/", "sizeof(a)+"))
except ValueError:
    pass
else:
    raise AssertionError("incorrect bound macro accepted")
original = audit_native.syntax(cc, audit_native.RUNTIME[0])
check_intern(original, prove)


def declaration(ast, name):
    for item in ast.ext:
        if getattr(getattr(item, "decl", item), "name", None) == name:
            return item
        if isinstance(item, c.Decl) and isinstance(item.type, c.Enum) and item.type.values:
            for enum in item.type.values.enumerators:
                if enum.name == name:
                    return enum
    raise AssertionError("missing declaration " + name)


def reject_decl(name, mutate, reason=None):
    ast = deepcopy(original)
    mutate(declaration(ast, name))
    try:
        prove(ast)
    except ValueError as error:
        if "C proof failed" not in str(error):
            raise
        if reason:
            assert reason in str(error), error
        return
    raise AssertionError("incorrect native operation was accepted: " + name)


def reject(name, mutate, reason=None):
    reject_decl(name, lambda f: mutate(f.body.block_items), reason)


reject("cl_index", lambda b: setattr(b[0].cond.right, "op", ">"))
reject("cl_add", lambda b: setattr(b[0].cond.left.right, "op", "<"))
reject("cl_sub", lambda b: setattr(b[0].cond.right.right.right, "op", "-"))
reject("cl_mul", lambda b: setattr(b[0].cond.iftrue.iftrue, "op", "<"))
reject("cl_div", lambda b: setattr(b[0].cond, "op", "&&"))
reject("cl_mod", lambda b: setattr(b[1].expr, "op", "/"))
reject("cl_stop", lambda b: b[0].args.exprs.__setitem__(2, c.BinaryOp("+", c.ID("message"), c.Constant("int", "99999"))))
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

