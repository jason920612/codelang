"""Check the Windows snapshot commit path on its preprocessed C AST.

The byte stream is the concatenation of successfully appended records once
overflow has been excluded. The comparison loop consumes one whole record per
successful step. Its only early exits lead to replacement, never to an
unchanged result. Platform operations below are checked at their call boundary.
"""
from copy import copy
from functools import lru_cache
from itertools import product

from pycparser import c_ast as c
from prove_capture_cache import body, rules, shape


COMMIT_ASSUMPTIONS = {
    "z_cacheCommit": [
        "sequential private cache with checked layout and capture protocol",
        "old snapshot empty or immutable and validated with unique sorted (group,name) rows",
        "cache_append copies complete terminated fields or sets sticky overflow",
        "standard stream, comparison and search operations using cache_order",
        "Windows 32-bit DWORD and at least 32-bit unsigned, size_t and ptrdiff_t",
        "on success the output API supplies a LocalFree-owned blob, on failure no allocation",
        "cache_replace borrows the complete blob and returns its success status",
    ],
}


def require(test, reason):
    if not test:
        raise ValueError("C proof failed: cache commit " + reason)


@lru_cache(maxsize=None)
def pattern(code):
    # Include the Windows length type for the narrowing cast at handoff.
    prefix = "typedef unsigned long DWORD; typedef int CacheEntry; void rule(void) {"
    return rules(prefix + code + "}")[-1].body.block_items


def check(stmts, code, reason):
    require(list(map(shape, stmts)) == list(map(shape, pattern(code))), reason)


def condition(expr, code):
    return shape(expr) == shape(pattern("if (" + code + ") return;")[0].cond)


def sequence(expr, op, terms, reason):
    """Recover the evaluation order of a short-circuit chain from the AST."""
    def operands(node):
        if isinstance(node, c.BinaryOp) and node.op == op:
            yield from operands(node.left)
            yield from operands(node.right)
        else:
            yield node

    ordered = []
    for operand in operands(expr):
        found = [name for name, term in terms.items() if condition(operand, term)]
        require(len(found) == 1 and found[0] not in ordered, reason)
        ordered.extend(found)
    require(set(ordered) == terms.keys(), reason)
    return ordered


def bounds():
    from prove_runtime import ONE, OFF, ID, LEN, POS, LAST, N, entails

    zero, capacity, rows = ONE.times(0), ONE.times(2*1024*1024), ONE.times(3*512)
    signed_max = ONE.times(2**31 - 1)
    # A nonempty old byte span is read only under equal sizes. A partial
    # reservation cannot reach this point. The row prefix consists of one
    # group byte and three complete fields, including each terminator.
    start, used = OFF, LAST
    entails((zero - used, used - capacity), (used - signed_max, capacity + ONE.times(4096) - signed_max),
            "cache commit Windows length and limit")
    lengths = (LEN, POS, N)
    end = start + ONE + sum((length + ONE for length in lengths), zero)
    row = (zero - start, *(zero - k for k in lengths), end - used, used - capacity)
    entails(row, (start + ONE - used,), "cache commit group byte")
    cursor = start + ONE
    for length in lengths:
        after = cursor + length + ONE
        entails(row, (cursor + ONE - used, length + ONE - signed_max, cursor + ONE - after,
                      after - used), "cache commit field span")
        cursor = after

    # On entry exactly paired old slots have been marked. A successful
    # lookup designates one element of the same array, so pointer subtraction
    # is defined. Only a previously unmarked slot takes the increment edge.
    paired, count, marked, i = ID, LAST, LEN, POS
    # The preservation loop's counter also stops at the original row
    # count. Appending a record changes written and never changes count.
    scan = (zero - i, i + ONE - count, count - rows)
    entails(scan, (i + ONE - rows, i + ONE - signed_max), "cache commit retained row")
    active = (zero - paired, paired + ONE - count, count - rows, marked - paired, paired - marked)
    hit = active + (zero - i, i + ONE - count)
    entails(hit, (i + ONE - rows, i - signed_max, marked + ONE - count, paired + ONE - signed_max,
                  (marked + ONE) - (paired + ONE), (paired + ONE) - (marked + ONE)),
            "cache commit mark count and index")
    entails(active, (paired + ONE - count, count - (paired + ONE) + ONE - (count - paired)),
            "cache commit break excludes equality and successful step progresses")
    entails((marked - paired, paired - marked, count - paired, paired - count),
            (count - marked, marked - count), "cache commit complete permutation")


def comparison(branch):
    require(isinstance(branch, c.If) and not branch.iffalse and isinstance(branch.iftrue, c.Compound)
            and condition(branch.cond, "store.used==store.old.cbData && store.written==store.count"),
            "byte and record counts")
    block = branch.iftrue.block_items or []
    require(len(block) == 6, "comparison block")
    check(block[:4], """
        if (!store.used || !memcmp(store.next,store.old.pbData,store.used)) return 2;
        unsigned char matched[CACHE_RECORDS]={0};
        const char *p=(const char *)store.next;
        unsigned paired=0;
    """, "exact byte comparison and empty marks")
    loop = block[4]
    require(isinstance(loop, c.While) and condition(loop.cond, "paired<store.written")
            and isinstance(loop.stmt, c.Compound), "record loop")
    steps = loop.stmt.block_items or []
    require(len(steps) == 14, "record step")
    check(steps[:7], "unsigned group=(unsigned)*p++;" + "".join(
        f"const char *{field}=p; p+=strlen(p)+1;" for field in ("name", "key", "data")), "field cursor")
    check(steps[7:9], """
        const CacheEntry lookup={group,name,key,data};
        const CacheEntry *r=bsearch(&lookup,store.rows,store.count,sizeof store.rows[0],cache_order);
    """, "group and name lookup")
    guard = steps[9]
    require(isinstance(guard, c.If) and not guard.iffalse and isinstance(guard.iftrue, c.Break), "mismatch exit")
    terms = sequence(guard.cond, "||", {
        "missing": "!r", "key": "strcmp(r->key,key)", "data": "strcmp(r->data,data)",
    }, "full record comparison")
    # Either field order works, but a failed lookup has no fields to read.
    for found, same_key, same_data in product((False, True), repeat=3):
        mismatch = {"missing": not found, "key": not same_key, "data": not same_data}
        rejected = False
        for term in terms:
            require(term == "missing" or found, "null row dereference")
            if mismatch[term]:
                rejected = True
                break
        require(rejected == (not (found and same_key and same_data)), "incorrect record match")
    check(steps[10:], """
        size_t i=(size_t)(r-store.rows);
        if (matched[i]) break;
        matched[i]=1;
        ++paired;
    """, "one-to-one row matching")
    check(block[5:], "if (paired==store.written) return 2;", "all rows must match")


def handoff(stmts):
    check(stmts[:3], """
        DATA_BLOB plain={(DWORD)store.used,store.next},sealed={0};
        if (!CryptProtectData(&plain,NULL,&store.image,NULL,NULL,CRYPTPROTECT_UI_FORBIDDEN,&sealed)) return 0;
    """, "API input span or failure")
    status = stmts[3]
    require(isinstance(status, c.Decl) and status.init is not None, "replacement status")
    declaration = copy(status)
    declaration.init = None
    check([declaration], "int ok;", "replacement status")
    terms = sequence(status.init, "&&", {
        "pointer": "sealed.pbData", "nonempty": "sealed.cbData",
        "fits": "sealed.cbData<CACHE_BYTES+4096", "publish": "cache_replace(sealed)",
    }, "bounded replacement")
    # All possible DWORD lengths fall in one of these three classes.
    for pointer, size, success in product((False, True), ("zero", "fits", "excess"), (False, True)):
        facts = {"pointer": pointer, "nonempty": size != "zero", "fits": size != "excess", "publish": success}
        called, result = False, True
        for term in terms:
            called |= term == "publish"
            if not facts[term]:
                result = False
                break
        require(called == (pointer and size == "fits") and result == (called and success),
                "publication before validation")
    check(stmts[4:], "if (sealed.pbData) LocalFree(sealed.pbData); return ok;", "release and result")


def prove_commit(functions):
    stmts = body(functions, "z_cacheCommit", "V z_cacheCommit(void)")
    require(len(stmts) == 11, "control flow")
    check(stmts[:4], """
        if (!store.next || store.committed || store.pending_key || cl_capture ||
            fflush(stdout) || ferror(stdout)) return 0;
        store.committed=1;
        if (!store.touched[3] && !store.touched[4]) {
            for (unsigned i=0;i<store.count;i++) {
                const CacheEntry *r=&store.rows[i];
                if (r->group==3 || r->group==4) cache_append(r->group,r->name,r->key,r->data);
            }
        }
        if (store.overflow) return 0;
    """, "pending state, duplicate commit or incomplete record")
    comparison(stmts[4])
    handoff(stmts[5:])
    bounds()
