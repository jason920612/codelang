"""Small ownership and length mutations of the enabled Windows cache AST."""
from copy import copy, deepcopy

from pycparser import c_ast as c
from prove_capture_cache import check_cache_layout, check_cache_protocol


def check_cache_mutations(ast):
    functions = {f.decl.name: f for f in ast.ext if isinstance(f, c.FuncDef)}
    capacity = check_cache_layout(ast)

    def protocol(definitions):
        return check_cache_protocol(definitions, capacity)

    protocol(functions)

    def rejected(check, value, reason):
        try:
            check(value)
        except ValueError as error:
            assert (reason or "C proof failed") in str(error), error
            return
        raise AssertionError("accepted cache mutation: " + str(reason))

    def layout(name, change, reason):
        # Clone only the altered declaration, keeping the input for the
        # other linkage checks and all subsequent mutations.
        altered = copy(ast)
        altered.ext = list(ast.ext)
        for i, node in enumerate(ast.ext):
            if isinstance(node, (c.Decl, c.Typedef)) and node.name == name:
                altered.ext[i] = deepcopy(node)
                change(altered.ext[i])
                break
        else:
            raise AssertionError("missing " + name)
        rejected(check_cache_layout, altered, reason)

    layout("store", lambda d: setattr(d, "storage", [] if d.storage else ["static"]), "ownership of store")
    layout("store", lambda d: setattr(d, "init", c.InitList([c.Constant("int", "1")])), "ownership of store")
    layout("cache_tag", lambda d: setattr(d.init, "value", '"CLMEMO02"'), "cache format tag")
    layout("LocalCache", lambda d: setattr(next(f for f in d.type.type.decls if f.name == "used").type.type,
                                          "names", ["unsigned", "short"]), "layout of LocalCache")
    reduced = copy(ast)
    reduced.ext = list(ast.ext)
    for i, node in enumerate(ast.ext):
        if isinstance(node, c.Decl) and isinstance(node.type, c.Enum) and node.type.values:
            reduced.ext[i] = deepcopy(node)
            for value in reduced.ext[i].type.values.enumerators:
                if value.name == "CACHE_BYTES":
                    value.value = c.Constant("int", "2097151")
    rejected(check_cache_layout, reduced, "capacity")

    def change(name, mutate, reason=None):
        altered = functions.copy()
        altered[name] = deepcopy(functions[name])
        mutate(altered[name].body.block_items)
        rejected(protocol, altered, reason)

    get, put = "z_cacheGet", "z_cachePut"
    change("z_cacheOpen", lambda b: b.pop(4), "single owner initialization")
    change("z_cacheOpen", lambda b: setattr(b[7].rvalue.args.exprs[0], "name", "CACHE_RECORDS"),
           "enable only after successful open")
    change("z_cacheOpen", lambda b: b.insert(5, b.pop(7)), "single owner initialization")
    change("z_cacheOpen", lambda b: setattr(b[8].expr, "op", "=="), "enable only after successful open")
    change("z_cacheOpen", lambda b: setattr(b[6].iftrue.block_items[0].cond, "op", "=="), "missing file only")

    def loading(mutate, reason):
        change("z_cacheOpen", lambda b: mutate(b[6].iffalse.block_items), reason)

    loading(lambda b: setattr(b[1].cond, "op", "&&"), "tag and input")
    loading(lambda b: setattr(b[2].init.right, "value", "0"), "tag and input")
    loading(lambda b: setattr(b[5].rvalue.expr.args.exprs[1], "value", "2"), "read and close")
    loading(lambda b: setattr(b[7].iftrue.rvalue, "value", "0"), "read and close")
    loading(lambda b: b[8].iftrue.block_items.pop(), "read and close")
    loading(lambda b: setattr(b[10].init.left.left, "op", "<="), "adoption and rollback")
    loading(lambda b: setattr(b[12].iftrue.rvalue, "name", "sealed"), "adoption and rollback")
    loading(lambda b: setattr(b[13].cond, "op", "&&"), "adoption and rollback")
    loading(lambda b: b[13].iftrue.block_items.pop(1), "adoption and rollback")
    loading(lambda b: b[13].iftrue.block_items.pop(2), "adoption and rollback")
    loading(lambda b: setattr(b[13].cond, "left", b[13].cond.left.left), "adoption and rollback")

    def encoding(mutate):
        change("cache_seal", lambda b: mutate(b[1].iftrue.block_items[2].iftrue.block_items),
               "bounded optional compression")

    encoding(lambda b: setattr(b[1].init.args.exprs[3].right, "value", "4"))
    encoding(lambda b: setattr(b[1].init.args.exprs[4], "op", "+"))
    encoding(lambda b: b.pop(2))
    encoding(lambda b: setattr(b[3].cond, "right", c.Constant("int", "1")))
    encoding(lambda b: setattr(b[3].iftrue.block_items[1].args.exprs[2], "value", "8"))
    change("cache_seal", lambda b: setattr(b[2].init.args.exprs[2].expr.field, "name", "old"),
           "protect before releasing")
    change("cache_seal", lambda b: b.insert(2, b.pop(3)), "protect before releasing")
    change("cache_expand", lambda b: b.pop(0), "snapshot length")
    change("cache_expand", lambda b: setattr(b[2].cond.right, "value", "3"), "snapshot length")
    change("cache_expand", lambda b: setattr(b[5].cond, "left", b[5].cond.left.left), "snapshot length")
    change("cache_expand", lambda b: setattr(b[11].init.args.exprs[2], "op", "+"), "exact expansion")
    change("cache_expand", lambda b: setattr(b[13], "cond", b[13].cond.left), "exact expansion")
    change("cache_expand", lambda b: b.insert(13, b.pop(14)), "exact expansion")
    change("cache_expand", lambda b: b[13].iftrue.block_items.pop(0), "exact expansion")
    change(get, lambda b: setattr(b[0], "cond", b[0].cond.left), "key transfer")
    change(put, lambda b: setattr(b[0], "cond", b[0].cond.left), "record pairing")
    change(get, lambda b: b.pop(1), "key transfer")
    change(get, lambda b: setattr(b[4].iftrue.block_items[0], "rvalue", c.ID("cl_capture")), "key transfer")
    change(get, lambda b: setattr(b[8].iftrue.block_items[0].iftrue.block_items[0].rvalue.field, "name", "key"),
           "body hit or miss")
    change(get, lambda b: setattr(b[9].cond.right, "op", ">"), "body hit or miss")
    change(get, lambda b: setattr(b[9].iftrue, "rvalue", c.ID("cl_written")), "body hit or miss")
    change(put, lambda b: setattr(b[3].cond, "op", "&&"), "record pairing")

    def transfer(mutate):
        change(put, lambda b: mutate(b[6].iftrue.block_items), "code ownership or output length")

    transfer(lambda code: code.pop(0))  # Disallow simultaneous old and active bodies.
    transfer(lambda code: code[1].iftrue.block_items.pop(0))  # A spill invalidates the snapshot.
    transfer(lambda code: setattr(code[1].iftrue.block_items[1], "rvalue",
                                  c.StructRef(c.ID("store"), ".", c.ID("pending_key"))))
    transfer(lambda code: setattr(code[1].iffalse.block_items[0], "cond", code[1].iffalse.block_items[0].cond.expr))
    transfer(lambda code: code[1].iffalse.block_items[2].args.exprs.__setitem__(1, c.ID("cl_capacity")))
    transfer(lambda code: code[1].iffalse.block_items.append(deepcopy(code[1].iffalse.block_items[2])))
    transfer(lambda code: code.pop(2))  # The next key must start in ordinary capture mode.
    change(put, lambda b: b.insert(7, b.pop(8)), "release order")
    change(put, lambda b: setattr(b[8].args.exprs[0], "name", "value"), "release order")
    change(put, lambda b: b.pop(10), "release order")
    change("cache_close", lambda b: setattr(b[0].args.exprs[0].field, "name", "cached_body"))

    change("cache_append", lambda b: setattr(b[2].cond.left.left.left.right, "op", ">"), "record reservation")
    change("cache_append", lambda b: setattr(b[2], "cond", b[2].cond.left), "record reservation")
    change("cache_append", lambda b: setattr(b[5].stmt.block_items[0].init.right, "value", "0"),
           "bounded field copy")
    change("cache_append", lambda b: setattr(b[5].stmt.block_items[1].cond.right, "op", "+"),
           "bounded field copy")
    change("cache_append", lambda b: setattr(b[5].stmt.block_items[2].args.exprs[2], "name", "cl_written"),
           "bounded field copy")
    change("z_cacheCommit", lambda b: b.pop(0))
    change("z_cacheCommit", lambda b: b.pop(2))
    change("cache_parse", lambda b: b.insert(0, c.UnaryOp("p++", c.ID("cl_written"))))
    change("cache_parse", lambda b: b.insert(0, deepcopy(functions["cache_close"].body.block_items[-1])))
    change("cache_replace", lambda b: b.insert(0, c.UnaryOp("&", c.ID("store"))))
    change("z_warn", lambda b: b.insert(0, c.UnaryOp("&", c.ID("store"))), "unexpected cache access")
