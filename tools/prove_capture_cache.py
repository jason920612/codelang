"""Check ownership transfers between the C capture stream and the Windows cache.

These are structural rules on the preprocessed AST. They cover normal returns
in a sequential process. cl_stop terminates it, and the runtime checks establish
the contracts of cl_take_capture, cl_write and cl_ptr. Keys and generated C are
NUL-free before termination. A successful cache_parse supplies immutable,
terminated fields in store.old until cache_close. The snapshot parser, OS I/O
and error-exit reclamation of temporary local allocations are outside this rule.
"""
from functools import lru_cache
from pycparser import c_ast as c, c_parser


def require(ok, detail):
    if not ok:
        raise ValueError("C proof failed: cache capture " + detail)


def shape(node):
    """Preserve C types, operators, operands and branch positions."""
    return (type(node).__name__, tuple(getattr(node, k) for k in node.attr_names),
            tuple((k, shape(v)) for k, v in node.children()))


@lru_cache(maxsize=None)
def rules(source):
    # Small typed patterns are independent of the header being checked.
    # The typedef targets here only tell the C parser which names are types.
    return c_parser.CParser().parse("""
        typedef long long V;
        typedef unsigned long long size_t;
        typedef int DATA_BLOB;
    """ + source).ext[3:]


@lru_cache(maxsize=None)
def statements(source):
    f = rules("typedef int CacheEntry; void rule(void) {" + source + "}")[-1]
    return tuple(map(shape, f.body.block_items))


def check(actual, pattern, detail):
    require(tuple(map(shape, actual)) == statements(pattern), detail)


def names(node):
    if isinstance(node, c.ID):
        yield node.name
    for _, child in node.children():
        yield from names(child)


def capacity(node):
    """Only positive decimal products representable by the C enum's int."""
    from prove_runtime import decimal
    if isinstance(node, c.BinaryOp) and node.op == "*":
        result = capacity(node.left) * capacity(node.right)
    else:
        result = decimal(node)
    require(0 < result < 2**31, "capacity expression")
    return result


def append_bounds(limit, text, rows):
    """Induct over each successful record reservation and field append."""
    from prove_runtime import ONE, LEN as length, LAST as written, POS as used, entails

    zero, size = ONE.times(0), ONE.times(2**32 - 1)
    end, max_text, records = ONE.times(limit), ONE.times(text), ONE.times(rows)
    # Every key or value comes from a detached capture (up to STR_BYTES),
    # the string table, or a terminated field inside an old snapshot.
    entails((), (end - max_text, max_text + ONE - size, records - size),
            "cache length including terminator")
    reserve = (zero - used, used + ONE - end, zero - written, written + ONE - records)
    entails(reserve, (used + ONE - end, used + ONE - size, written + ONE - records,
                      written + ONE - size), "cache group byte and row count")
    cursor = (ONE - used, used - end, zero - length, length - max_text)
    remaining, width = end - used, length + ONE
    entails(cursor, (zero - remaining, remaining - size, ONE - width, width - size),
            "cache remaining length")
    after = used + width
    entails(cursor + (width - remaining,), (after - end, after - size, used + ONE - after),
            "cache field destination and progress")
    entails(cursor + (remaining + ONE - width,), (end + ONE - after,), "cache overflow guard")


def check_cache_layout(ast):
    """The host independently checks cl_ac linkage for each build mode."""
    layout = rules("""
        typedef struct {
            unsigned group;
            const char *name, *key, *data;
        } CacheEntry;
        typedef struct {
            const char *path;
            DATA_BLOB image, old;
            CacheEntry rows[CACHE_RECORDS];
            unsigned count, written, touched[CACHE_GROUPS];
            unsigned char *next;
            size_t used;
            int overflow;
            char *pending_key;
            const char *cached_body;
            V pending_group, pending_name;
        } LocalCache;
    """)
    constants = {}
    objects = {}
    expected = {"store", "cl_ac", "cl_capture", "cl_written", "cl_capacity", "cl_body_limit"}
    for node in ast.ext:
        if isinstance(node, c.Decl) and isinstance(node.type, c.Enum) and node.type.values:
            for item in node.type.values.enumerators:
                if item.name in {"CACHE_BYTES", "CACHE_RECORDS", "CACHE_GROUPS", "STR_BYTES"}:
                    require(item.name not in constants, "duplicate capacity")
                    constants[item.name] = capacity(item.value)
        if isinstance(node, (c.Decl, c.Typedef)) and node.name in expected | {"LocalCache", "CacheEntry"}:
            require(node.name not in objects, "duplicate " + node.name)
            objects[node.name] = node
        if not isinstance(node, c.FuncDef):
            require({"store", "cache_close", "cache_append"}.isdisjoint(names(node)), "global store alias")
    require(constants.get("CACHE_BYTES") == 2*1024*1024 and constants.get("CACHE_RECORDS") == 3*512
            and constants.get("CACHE_GROUPS") == 5 and "STR_BYTES" in constants, "capacity")
    append_bounds(constants["CACHE_BYTES"], constants["STR_BYTES"], constants["CACHE_RECORDS"])
    require(objects.keys() == expected | {"LocalCache", "CacheEntry"}, "missing state")
    for typedef in layout:
        require(shape(objects[typedef.name]) == shape(typedef), "layout of " + typedef.name)
    storage = objects["cl_ac"].storage
    require(storage in ([], ["static"], ["extern"]), "linkage")
    prefix = " ".join(storage) + " "
    for decl in rules("typedef int LocalCache;" + "".join(prefix + field + ";" for field in (
            "LocalCache store", "char *cl_capture", "size_t cl_written", "size_t cl_capacity",
            "V cl_body_limit")))[1:]:
        require(shape(objects[decl.name]) == shape(decl), "ownership of " + decl.name)


def body(functions, name, prototype):
    fn = functions.get(name)
    expected = rules("static " + prototype + ";")[0]
    require(isinstance(fn, c.FuncDef) and not fn.param_decls and shape(fn.decl) == shape(expected)
            and isinstance(fn.body, c.Compound) and fn.body.block_items, "definition of " + name)
    return fn.body.block_items


VALID_GROUP = """
    if (group<1 || group>=CACHE_GROUPS || !store.next) return cl_stop("invalid cache group");
"""
NO_PENDING = 'if (store.pending_key) return cl_stop("unfinished cache record");'


def check_lookup(functions):
    get = body(functions, "z_cacheGet", "V z_cacheGet(V group,V name,V key)")
    # A captured key is consumed exactly once. An explicit key remains
    # owned by the string table and never arms code streaming.
    check(get[:5], VALID_GROUP + NO_PENDING + """
        store.touched[group]=1;
        const char *id=cl_ptr(name);
        if (!key) {
            store.pending_key=cl_take_capture();
            store.pending_group=group;
            store.pending_name=name;
            store.cached_body=NULL;
        }
    """, "key transfer")
    check(get[5:8], """
        const char *bytes=key ? cl_ptr(key) : store.pending_key;
        const CacheEntry lookup={(unsigned)group,id,NULL,NULL};
        const CacheEntry *r=bsearch(&lookup,store.rows,store.count,sizeof store.rows[0],cache_order);
    """, "lookup key")
    # The hit borrows bytes from the old snapshot. Only the miss can
    # transition the runtime from idle to the bounded streaming state.
    check(get[8:], """
        if (r && !strcmp(r->key,bytes)) {
            if (!key && group>=3) { store.cached_body=r->data; return 1; }
            return cl_s(r->data);
        }
        if (!key && group>=3) cl_body_limit=CACHE_BYTES;
        return 0;
    """, "body hit or miss")


def check_transfer(functions):
    put = body(functions, "z_cachePut", "V z_cachePut(V group,V name,V key,V data)")
    check(put[:4], VALID_GROUP + "store.touched[group]=1; if (key) {" + NO_PENDING + """
            cache_append((unsigned)group,cl_ptr(name),cl_ptr(key),cl_ptr(data));
            return 0;
        }
        if (!store.pending_key || store.pending_group!=group || store.pending_name!=name)
            return cl_stop("mismatched cache record");
    """, "record pairing")
    # A streamed prefix has already been freed by cl_write. Set overflow
    # and neither append nor output it a second time. Otherwise fresh owns
    # the detached capture, or remains NULL for the borrowed body.
    check(put[4:7], """
        char *fresh=NULL;
        const char *value;
        if (group>=3) {
            if (data || (store.cached_body && cl_capture)) return cl_stop("unexpected code capture");
            if (cl_body_limit<0) {
                store.overflow=1;
                value=NULL;
            } else {
                if (!store.cached_body) fresh=cl_take_capture();
                value=fresh ? fresh : store.cached_body;
                cl_write(value,strlen(value));
            }
            cl_body_limit=0;
        } else { value=cl_ptr(data); }
    """, "code ownership or output length")
    # Append copies both spans before either owner is released. The
    # exit handler sees a null key after every completed transfer.
    check(put[7:], """
        if (value) cache_append((unsigned)group,cl_ptr(name),store.pending_key,value);
        free(fresh);
        free(store.pending_key);
        store.pending_key=NULL;
        store.cached_body=NULL;
        return 0;
    """, "release order")


def check_append(functions):
    append = body(functions, "cache_append",
                  "void cache_append(unsigned group,const char *name,const char *key,const char *data)")
    # One group byte advances used from [0, CACHE_BYTES) to [1, CACHE_BYTES].
    # No later record can consume a partially written row after overflow.
    check(append[:5], """
        const char *fields[]={name,key,data};
        if (store.overflow) return;
        if (store.written>=CACHE_RECORDS || store.used>=CACHE_BYTES) { store.overflow=1; return; }
        ++store.written;
        store.next[store.used++]=(unsigned char)group;
    """, "record reservation")
    # A valid C string includes its terminator within the source object,
    # so strlen + 1 is representable. The subtraction is nonnegative at
    # each iteration and the guard preserves used <= CACHE_BYTES.
    check(append[5:], """
        for (int i=0;i<3;i++) {
            size_t n=strlen(fields[i])+1;
            if (n>CACHE_BYTES-store.used) { store.overflow=1; return; }
            memcpy(store.next+store.used,fields[i],n);
            store.used+=n;
        }
    """, "bounded field copy")


def outside_transfer(node, owner, fields):
    """Allow specific fields only. Reject bare store references and aliases."""
    if isinstance(node, c.StructRef) and isinstance(node.name, c.ID) and node.name.name == "store":
        require(node.type == "." and isinstance(node.field, c.ID) and node.field.name in fields,
                "unexpected field in " + owner)
        return
    if isinstance(node, c.ID):
        require(node.name != "store", "whole store in " + owner)
    if owner == "z_cacheCommit":
        # The remaining commit code may compare or publish the completed
        # buffer. It may not advance the cursor or release the snapshot.
        if isinstance(node, c.Assignment):
            require("store" not in names(node.lvalue), "snapshot mutation")
        if isinstance(node, c.UnaryOp) and node.op in {"++", "--", "p++", "p--"}:
            require("store" not in names(node.expr), "snapshot mutation")
        if isinstance(node, c.FuncCall):
            require(isinstance(node.name, c.ID) and node.name.name in {
                "memcmp", "strlen", "bsearch", "strcmp", "CryptProtectData", "cache_replace", "LocalFree"},
                "unexpected publication operation")
    for _, child in node.children():
        outside_transfer(child, owner, fields)


def check_cache_protocol(functions):
    """Check the capture boundary, leaving unrelated snapshot operations opaque."""
    check_lookup(functions)
    check_transfer(functions)
    check_append(functions)
    check(body(functions, "cache_close", "void cache_close(void)"), """
        free(store.pending_key);
        free(store.image.pbData);
        free(store.next);
        if (store.old.pbData) LocalFree(store.old.pbData);
    """, "exit cleanup")
    opening = body(functions, "z_cacheOpen", "V z_cacheOpen(V path)")
    check(opening[:7], """
        const char *file=cl_ptr(path);
        size_t n=strlen(file);
        if (store.path || n<=8 || strcmp(file+n-8,".clcache")) return cl_stop("expected PATH.clcache");
        store.path=file;
        if (atexit(cache_close) || !cache_image()) return 0;
        store.next=malloc(CACHE_BYTES);
        if (!store.next) return 0;
    """, "single owner initialization")
    commit = body(functions, "z_cacheCommit", "V z_cacheCommit(void)")
    check(commit[:3], """
        if (!store.next || store.pending_key || cl_capture || fflush(stdout) || ferror(stdout)) return 0;
        if (!store.touched[3] && !store.touched[4]) {
            for (unsigned i=0;i<store.count;i++) {
                const CacheEntry *r=&store.rows[i];
                if (r->group==3 || r->group==4) cache_append(r->group,r->name,r->key,r->data);
            }
        }
        if (store.overflow) return 0;
    """, "publish only complete records")

    # Prevent unreviewed capture operations in helpers and the remaining
    # file-I/O paths, including taking the address of private state.
    transfers = {"cache_close", "cache_append", "z_cacheGet", "z_cachePut", "z_cacheOpen", "z_cacheCommit"}
    restricted = transfers | {"cl_capture", "cl_written", "cl_capacity", "cl_body_limit", "cl_take_capture",
                              "cl_write", "z_capture", "z_finish", "z_matchFile", "z_put", "z_num", "z_quote",
                              "atexit", "realloc"}
    fields = {"cache_image": {"image"}, "cache_parse": {"old", "rows", "count"},
              "cache_replace": {"path"}, "z_cacheOpen": {"image", "old", "count"},
              "z_cacheCommit": {"image", "old", "used", "next", "written", "count", "rows"}}
    releases = {"z_cacheOpen": "free(sealed.pbData);", "cache_replace": "free(pending);",
                "z_cacheCommit": "LocalFree(sealed.pbData);"}
    for name, fn in functions.items():
        if name in {"z_cacheGet", "z_cachePut", "cache_append", "cache_close"}:
            continue
        if name == "z_cacheOpen":
            rest = opening[7:]
        elif name == "z_cacheCommit":
            rest = commit[3:]
        elif name.startswith(("cache_", "z_cache")):
            rest = fn.body.block_items or ()
        else:
            require((transfers | {"store"}).isdisjoint(names(fn.body)), "unexpected store access in " + name)
            continue
        # Only the exit handler releases the old snapshot and the new byte
        # store. Other cache helpers may release their own temporary data.
        released = []
        for stmt in rest:
            referenced = set(names(stmt))
            require(restricted.isdisjoint(referenced), "unexpected transfer in " + name)
            if referenced & {"free", "LocalFree"}:
                released.append(stmt)
            outside_transfer(stmt, name, fields.get(name, ()))
        if name in releases:
            check(released, releases[name], "temporary release in " + name)
        else:
            require(not released, "unexpected release in " + name)
