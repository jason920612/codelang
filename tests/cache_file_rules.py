"""Check that the cache I/O proof rejects broken length and ownership rules."""
from copy import deepcopy

from pycparser import c_ast as c
from prove_cache_file import prove_files
from prove_runtime import decimal


def check_file_mutations(ast):
    functions = {f.decl.name: f for f in ast.ext if isinstance(f, c.FuncDef)}
    size, = (decimal(v.value) for d in ast.ext
             if isinstance(d, c.Decl) and isinstance(d.type, c.Enum) and d.type.values
             for v in d.type.values.enumerators if v.name == "STR_BYTES")
    prove_files(functions, size)

    # A path filling a pool of this size would require 2**32 bytes
    # with its 24-byte suffix buffer, one beyond a 32-bit size_t.
    try:
        prove_files(functions, 2**32 - 23)
    except ValueError as error:
        if "cache sibling name" not in str(error):
            raise
    else:
        raise AssertionError("cache path length could wrap")

    def reject(name, detail, modify):
        changed = functions.copy()
        changed[name] = deepcopy(functions[name])
        modify(changed[name].body.block_items)
        try:
            prove_files(changed, size)
        except ValueError as error:
            if detail not in str(error):
                raise
            return
        raise AssertionError(f"{name} accepted mutation of {detail}")

    image = "cache_image"
    reject(image, "path and open", lambda b: setattr(b[0].type.dim, "value", "32767"))
    reject(image, "path and open", lambda b: setattr(b[2].cond.right, "op", ">"))
    reject(image, "size acquisition", lambda b: setattr(b[5].init.cond.args.exprs[2], "name", "SEEK_SET"))
    reject(image, "complete read", lambda b: setattr(b[7].cond.left.left, "op", ">="))
    reject(image, "complete read", lambda b: setattr(b[7].cond.left.right, "op", ">"))
    reject(image, "complete read", lambda b: setattr(b[7].iftrue.block_items[2].rvalue, "op", "||"))
    reject(image, "complete read", lambda b: setattr(b[7].iftrue.block_items[2].rvalue.right, "op", "<="))
    reject(image, "close status", lambda b: b.__setitem__(8, b[8].cond))

    replace = "cache_replace"
    reject(replace, "path allocation", lambda b: setattr(b[1].init.args.exprs[0].right, "value", "23"))
    reject(replace, "terminator", lambda b: setattr(b[4].args.exprs[2], "value", "4"))
    reject(replace, "exclusive", lambda b: setattr(b[5].init.args.exprs[4], "name", "CREATE_ALWAYS"))
    reject(replace, "exclusive", lambda b: setattr(b[6].cond, "op", "||"))
    reject(replace, "exclusive", lambda b: setattr(b[6].iftrue.block_items[0].init.args.exprs[1], "value", "25"))
    reject(replace, "exclusive", lambda b: setattr(b[6].iftrue.block_items[1].cond.right, "op", "<="))
    reject(replace, "exclusive", lambda b: setattr(
        b[6].iftrue.block_items[1].iftrue.rvalue.args.exprs[4], "name", "OPEN_ALWAYS"))

    def publication(modify):
        reject(replace, "complete writes", lambda b: modify(b[8].iftrue.block_items))

    reject(replace, "complete writes", lambda b: setattr(b[8].cond, "op", "=="))
    publication(lambda p: setattr(p[1].rvalue.left.left.right, "op", "<="))  # short tag
    publication(lambda p: p[1].rvalue.left.right.args.exprs.__setitem__(2, c.ID("written")))
    publication(lambda p: setattr(p[1].rvalue.right, "op", "<="))  # short payload
    publication(lambda p: p.__setitem__(2, p[2].cond.expr))  # ignore failed close
    publication(lambda p: p.insert(2, p.pop(3)))  # rename before close
    publication(lambda p: setattr(p[3].iftrue, "rvalue", p[3].iftrue.rvalue.left))  # raw BOOL
    publication(lambda p: setattr(p[4].iftrue.args, "exprs", [c.StructRef(c.ID("store"), ".", c.ID("path"))]))
    reject(replace, "complete writes", lambda b: b.insert(9, b[8].iftrue.block_items.pop()))  # unowned path
    reject(replace, "release sibling", lambda b: b.pop(9))

    reject("cache_close", "exit allocation", lambda b: b.__setitem__(1, b[0]))  # double free
    reject("cache_close", "exit allocation", lambda b: b.pop(2))
    reject("cache_close", "exit allocation", lambda b: setattr(b[3].iftrue.name, "name", "free"))
