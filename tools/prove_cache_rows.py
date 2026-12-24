"""Check the read-only byte walk and the sorted index into one Windows cache.

The enclosing audit checks the cache constants and layout, target widths,
single parse site and discard on failure. A partially filled slot is private
to the parser. Only a successful parse exposes the index for lookup.
"""
from functools import lru_cache
from itertools import product
from operator import ge, gt, le, lt


ROW_ASSUMPTIONS = {
    "cache_order": ["live CacheEntry operands with stable NUL-terminated names",
                    "standard unsigned-byte strcmp sign"],
    "cache_parse": ["non-null image readable for cbData bytes and disjoint from the row array",
                    "fixed cache layout, PTRDIFF_MAX >= CACHE_BYTES and size_t at least 32 bits",
                    "sequential access, caller discards incomplete index before any lookup",
                    "standard memchr and qsort with cache_order"],
}


@lru_cache(maxsize=1)
def row_bounds():
    """Offsets relative to the start of the image. Each affine claim is <= 0."""
    from prove_runtime import (ONE, LEN as end, LAST as count, START as p,
                               ID, OFF, POS, N as i, entails)

    # Bound by check_cache_layout on the same translation unit.
    limit, rows = 2 * 1024 * 1024, ONE.times(3 * 1024)
    zero, image, uint = ONE.times(0), ONE.times(limit), ONE.times(2**32 - 1)
    valid = (ONE - end, end - image)

    def prefix(cursor, complete):
        # Every row consumes at least one group byte and three nonempty
        # terminated strings. The upper bound also excludes an empty index
        # on a nonempty, fully consumed image. Products here are proof only.
        return (zero - cursor, cursor - end, zero - complete, complete - rows,
                complete.times(7) - cursor, cursor - complete.times(limit))

    entails(valid, prefix(zero, zero), "initial cache cursor")
    loop = valid + prefix(p, count)
    active = loop + (p + ONE - end, count + ONE - rows)
    after = count + ONE
    entails(active, (p + ONE - end, zero - count, after - rows, after - uint),
            "cache group byte or row reservation")
    # Access the next free slot only. Neither the image nor earlier
    # complete entries are destinations of the field stores.
    prior = active + (zero - i, i + ONE - count)
    entails(prior, (i + ONE - count, i + ONE - rows), "overwritten cache entry")

    # Unroll just the three fields. For each successful memchr the first
    # NUL z is in the searched half-open span. Reject z == cursor. Thus
    # each field is nonempty, and the next field starts after its NUL.
    cursor, path = p + ONE, active
    for field, z in enumerate((ID, OFF, POS)):
        entails(path, (zero - cursor, cursor - end), "cache field start")
        search = path + (cursor + ONE - end,)
        length = end - cursor
        entails(search, (ONE - length, length - image, length - uint),
                "memchr span or signed pointer difference")
        path = search + (cursor + ONE - z, z + ONE - end)
        following = z + ONE
        entails(path, (cursor + ONE + ONE - following, following - end,
                       p + ONE.times(1 + 2 * (field + 1)) - following),
                "terminated cache field or cursor progress")
        cursor = following
    entails(path, (*prefix(cursor, after), zero - (end - cursor),
                   (end - cursor) + ONE - (end - p)), "cache row induction")

    # On loop exit qsort is confined to a prefix of a real C array, so
    # count * sizeof(rows[0]) fits size_t. Reject adjacent equal keys.
    done = loop + (end - p,)
    entails(done, (ONE - count, count - rows, count - uint), "sort prefix")
    scan = done + (ONE - i, i + ONE - count)
    entails(scan, (zero - (i - ONE), i + ONE - rows, i + ONE - uint,
                   zero - (count - i - ONE), (count - i - ONE) + ONE - (count - i)),
            "adjacent row indices or scan progress")


def ordering(code):
    """Prove strict lexicographic order with equality exactly on group/name."""
    from pycparser import c_ast as c
    from prove_capture_cache import check
    from prove_runtime import decimal, require

    check(code[:2], "const CacheEntry *a=left,*b=right;", "row operands")
    check(code[3:], "return strcmp(a->name,b->name);", "cache name comparison")
    branch = code[2]
    require(isinstance(branch, c.If) and isinstance(branch.iftrue, c.Return)
            and isinstance(branch.iftrue.expr, c.TernaryOp)
            and isinstance(branch.iftrue.expr.cond, c.BinaryOp), "cache group comparison")
    choice = branch.iftrue.expr
    op = choice.cond.op
    compare = {"<": lt, ">": gt, "<=": le, ">=": ge}.get(op)
    require(compare is not None, "cache group predicate")

    def signed(node):
        if isinstance(node, c.UnaryOp) and node.op == "-":
            return -decimal(node.expr)
        return decimal(node)

    yes, no = signed(choice.iftrue), signed(choice.iffalse)
    check(code[2:3], f"""
        if (a->group!=b->group) return a->group {op} b->group ? {yes} : {no};
    """, "cache group operands")

    def sign(x):
        return (x > 0) - (x < 0)

    def order(a, b):
        if a[0] != b[0]:
            return sign(yes if compare(a[0], b[0]) else no)
        return sign(a[1] - b[1])

    # The checked comparator observes only equality and relative order
    # in each coordinate. Ranks 0..2 represent every weak ordering of any
    # three groups and any three names, including all possible ties.
    keys = tuple(product(range(3), repeat=2))
    for x, y in product(keys, repeat=2):
        require(order(x, y) == (x > y) - (x < y), "group/name order or equality")
        for z in keys:
            # qsort gives x <= y. Induction across a new, unequal adjacent
            # pair y < z excludes equality between z and every older key.
            if order(x, y) <= 0 and order(y, z) < 0:
                require(order(x, z) < 0, "non-unique sorted cache keys")


def prove_rows(functions):
    from prove_capture_cache import body, check

    ordering(body(functions, "cache_order", "int cache_order(const void *left,const void *right)"))
    parse = body(functions, "cache_parse", "int cache_parse(void)")
    check(parse[:3], """
        if (!store.old.pbData || !store.old.cbData || store.old.cbData>CACHE_BYTES || store.count) return 0;
        const char *p=(const char *)store.old.pbData;
        const char *end=p+store.old.cbData;
    """, "cache image bounds or stale index")
    # The byte test precedes conversion to unsigned. Only 1..4 survive
    # with either signed or unsigned char. The three pointer destinations
    # are members of the reserved slot, in serialized order.
    check(parse[3:4], """
        while (p<end) {
            if (store.count==CACHE_RECORDS || *p<1 || *p>=CACHE_GROUPS) return 0;
            CacheEntry *r=&store.rows[store.count++];
            r->group=(unsigned)*p++;
            const char **fields[]={&r->name,&r->key,&r->data};
            for (int i=0;i<3;i++) {
                if (p==end) return 0;
                *fields[i]=p;
                const char *zero=memchr(p,0,(size_t)(end-p));
                if (!zero || zero==p) return 0;
                p=zero+1;
            }
        }
    """, "cache read-only row scan")
    check(parse[4:], """
        qsort(store.rows,store.count,sizeof store.rows[0],cache_order);
        for (unsigned i=1;i<store.count;i++) {
            if (!cache_order(&store.rows[i-1],&store.rows[i])) return 0;
        }
        return 1;
    """, "sort and check every adjacent cache key")
    row_bounds()
