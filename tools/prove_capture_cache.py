"""Check the sequential Windows cache protocol and its runtime boundary.

These are structural rules on the preprocessed AST. They cover normal returns
in a sequential process. cl_stop terminates it, and the runtime checks establish
the contracts of cl_take_capture, cl_write and cl_ptr. Keys and generated C are
NUL-free before termination. The row proof establishes that old fields
remain readable until cache_close. OS operations are contracts, including
the lifetime and length of buffers returned by Windows.
"""
from functools import lru_cache
from pycparser import c_ast as c, c_parser

TRANSFER_ASSUMPTIONS = {
    "cache_seal": ["bounded readable snapshot and disjoint empty output",
                   "standard allocation and memcpy, Windows compression respects supplied spans",
                   "Windows protection borrows input and returns a LocalFree-owned result on success"],
    "cache_expand": ["owned Windows input before row indexing, standard memcpy and LocalAlloc",
                     "Windows lossless decoder respects supplied spans and reports initialized length"],
    "z_cacheOpen": ["zero-initialized private store", "immutable cl_ptr path",
                    "standard file and allocation operations", "Windows returns a readable owned span on success"],
    "z_cacheGet": ["sequential store", "cl_ptr and cl_take_capture preconditions",
                   "standard bsearch and strcmp on the validated sorted index"],
    "z_cachePut": ["sequential store", "valid capture or immutable borrowed field",
                   "cl_ptr and cl_write preconditions", "standard free and strlen"],
    "cache_append": ["private destination", "valid group and disjoint terminated fields",
                     "standard strlen and memcpy"],
}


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
    f = rules("typedef int CacheEntry; typedef int FILE; typedef unsigned long DWORD;"
              "typedef int wchar_t; typedef void *HANDLE;"
              "typedef void *COMPRESSOR_HANDLE; typedef void *DECOMPRESSOR_HANDLE;"
              "void rule(void) {" + source + "}")[-1]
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


def cache_widths():
    return rules('''typedef unsigned long DWORD;
        _Static_assert(PTRDIFF_MAX>=2147483647 && sizeof(DWORD)==4 && sizeof(unsigned long)==4,
                       "cache offsets and file lengths require Windows widths");''')[-1]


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
            int overflow, committed;
            char *pending_key;
            const char *cached_body;
            V pending_group, pending_name;
        } LocalCache;
    """)
    constants = {}
    objects = {}
    expected = {"store", "cl_ac", "cl_capture", "cl_written", "cl_capacity", "cl_body_limit"}
    tag = rules('static const char cache_tag[]="CLMEMO01";')[0]
    found = []
    for node in ast.ext:
        if isinstance(node, c.Decl) and node.name == "cache_tag":
            found.append(shape(node))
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
    require(found == [shape(tag)], "cache format tag")
    require(any(isinstance(d, c.StaticAssert) and shape(d) == shape(cache_widths()) for d in ast.ext),
            "cache pointer and file widths")
    require(constants.get("CACHE_BYTES") == 2*1024*1024 and constants.get("CACHE_RECORDS") == 3*1024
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
    return constants["STR_BYTES"]


def body(functions, name, prototype):
    fn = functions.get(name)
    expected = rules("static " + prototype + ";")[0]
    require(isinstance(fn, c.FuncDef) and not fn.param_decls and shape(fn.decl) == shape(expected)
            and isinstance(fn.body, c.Compound) and fn.body.block_items, "definition of " + name)
    return fn.body.block_items


VALID_GROUP = """
    if (group<1 || group>=CACHE_GROUPS || !store.next || store.committed) return cl_stop("invalid cache group");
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
        if (store.written>=CACHE_RECORDS || store.used>=CACHE_BYTES || !*name || !*key || !*data) {
            store.overflow=1; return;
        }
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


def open_bounds(capacity):
    """The suffix, sealed input and published row extents all fit on Win32."""
    from prove_runtime import ONE, LEN, N, POS, entails
    zero = ONE.times(0)
    size = ONE.times(2**32 - 1)
    suffix = ONE.times(8)
    pool = ONE.times(capacity)
    limit = ONE.times(2*1024*1024 + 4096)
    # The path is a terminated table entry. Subtract only after n>8,
    # and compare through the original terminator, never beyond the pool.
    path = (suffix + ONE - LEN, LEN + ONE - pool)
    begin = LEN - suffix
    entails(path, (ONE - begin, begin + suffix + ONE - pool, LEN - size), "cache filename span")
    # fread returns a byte count bounded by the allocation. The cast to
    # DWORD is exact, and neither a zero nor a full read reaches the API.
    read = (zero - N, N - limit)
    entails(read, (limit - size, N - size), "cache input length")
    accepted = read + (ONE - N, N + ONE - limit)
    entails(accepted, (ONE - N, N - limit), "sealed input span")
    # The group must be a nonzero byte before indexing touched[] and
    # before casting to the cache's unsigned group and byte representations.
    entails((ONE - POS, POS + ONE - ONE.times(5)), (zero - POS, POS - ONE.times(4),
             POS - ONE.times(255)), "cache group range")


def snapshot_bounds():
    """Bound both five-byte header accesses and the two disjoint API spans."""
    from prove_runtime import ONE, LEN as original, N as written, POS as packed, entails
    header, minimum, capacity = ONE.times(5), ONE.times(4096), ONE.times(2*1024*1024)
    dword = ONE.times(2**32 - 1)
    compress = (minimum - original, original - capacity)
    available = original - header
    entails(compress, (header - original, ONE - available, available - dword,
                       header + available - original), "snapshot destination span")
    selected = compress + (ONE - written, written + ONE - available)
    total = written + header
    entails(selected, (header + ONE - total, total + ONE - original, total - dword),
            "smaller complete snapshot fits DWORD")

    # Reading the marker needs one byte. Reading the unaligned DWORD needs
    # four more. The decoder sees only the nonempty suffix of the input.
    marker = (ONE - packed, packed - capacity)
    prefix = marker + (header + ONE - packed,)
    body_size = packed - header
    entails(prefix, (ONE + ONE.times(4) - packed, ONE - body_size, body_size - dword,
                         header + body_size - packed), "snapshot source span")
    expand = prefix + (minimum - original, original - capacity, packed + ONE - original)
    entails(expand, (ONE - original, original - dword, original - ONE.times(2**31 - 1),
                     body_size + header + ONE - original), "snapshot allocation and cursor span")


def check_snapshot(functions):
    seal = body(functions, "cache_seal", "int cache_seal(DATA_BLOB plain,DATA_BLOB *sealed)")
    check(seal[:2], """
        unsigned char *packed=NULL;
        if (plain.cbData>=4096 && plain.cbData<=CACHE_BYTES) {
            packed=malloc(plain.cbData);
            COMPRESSOR_HANDLE encoder=NULL;
            if (packed && CreateCompressor(COMPRESS_ALGORITHM_XPRESS_HUFF,NULL,&encoder)) {
                size_t written=0;
                int ok=Compress(encoder,plain.pbData,plain.cbData,packed+5,plain.cbData-5,&written);
                CloseCompressor(encoder);
                if (ok && written>0 && written<plain.cbData-5) {
                    packed[0]=0;
                    memcpy(packed+1,&plain.cbData,4);
                    plain.pbData=packed;
                    plain.cbData=(DWORD)(written+5);
                }
            }
        }
    """, "bounded optional compression")
    check(seal[2:], """
        int saved=CryptProtectData(&plain,NULL,&store.image,NULL,NULL,CRYPTPROTECT_UI_FORBIDDEN,sealed);
        free(packed);
        return saved;
    """, "protect before releasing temporary storage")
    expand = body(functions, "cache_expand", "int cache_expand(void)")
    check(expand[:6], """
        if (!store.old.pbData || !store.old.cbData || store.old.cbData>CACHE_BYTES) return 0;
        if (store.old.pbData[0]!=0) return 1;
        if (store.old.cbData<=5) return 0;
        DWORD expected=0;
        memcpy(&expected,store.old.pbData+1,4);
        if (expected<4096 || expected>CACHE_BYTES || expected<=store.old.cbData) return 0;
    """, "snapshot length before allocation")
    check(expand[6:], """
        unsigned char *bytes=LocalAlloc(LMEM_FIXED,expected);
        if (!bytes) return 0;
        DECOMPRESSOR_HANDLE decoder=NULL;
        if (!CreateDecompressor(COMPRESS_ALGORITHM_XPRESS_HUFF,NULL,&decoder)) { LocalFree(bytes); return 0; }
        size_t actual=0;
        int ok=Decompress(decoder,store.old.pbData+5,store.old.cbData-5,bytes,expected,&actual);
        CloseDecompressor(decoder);
        if (!ok || actual!=expected) { LocalFree(bytes); return 0; }
        LocalFree(store.old.pbData);
        store.old.pbData=bytes;
        store.old.cbData=expected;
        return 1;
    """, "exact expansion and ownership transfer")
    snapshot_bounds()


def check_open(functions, capacity):
    opening = body(functions, "z_cacheOpen", "V z_cacheOpen(V path)")
    check(opening[:6], """
        const char *file=cl_ptr(path);
        size_t n=strlen(file);
        if (store.path || n<=8 || strcmp(file+n-8,".clcache")) return cl_stop("expected PATH.clcache");
        store.path=file;
        if (atexit(cache_close) || !cache_image()) return 0;
        FILE *in=fopen(file,"rb");
    """, "single owner initialization")
    require(len(opening) == 9 and isinstance(opening[6], c.If) and
            isinstance(opening[6].iftrue, c.Compound) and isinstance(opening[6].iffalse, c.Compound),
            "cache open control flow")
    from prove_intern import term
    require(term(opening[6].cond) == ("!", "in"), "cache file presence")
    check(opening[6].iftrue.block_items or (), "if (errno!=ENOENT) return 0;", "missing file only")
    read = opening[6].iffalse.block_items or ()
    check(read[:5], r"""
        char magic[8];
        if (fread(magic,1,8,in)!=8 || memcmp(magic,cache_tag,8)) {
            fclose(in);
            fprintf(stderr,"cache: unknown file, leaving it intact\n");
            return 0;
        }
        DWORD limit=CACHE_BYTES+4096;
        DATA_BLOB sealed={0,malloc(limit)};
        if (!sealed.pbData) { fclose(in); return 0; }
    """, "cache tag and input allocation")
    check(read[5:9], """
        sealed.cbData=(DWORD)fread(sealed.pbData,1,limit,in);
        int bad=ferror(in);
        if (fclose(in)) bad=1;
        if (bad) { free(sealed.pbData); return 0; }
    """, "cache read and close")
    # Only the OS success path transfers a span into store.old. A failed
    # parse can leave partial pointers, but resetting count makes them
    # unreachable by bsearch and the carry-forward loop.
    check(read[9:], r"""
        DATA_BLOB loaded={0};
        int ok=sealed.cbData<limit && sealed.cbData>0 &&
            CryptUnprotectData(&sealed,NULL,&store.image,NULL,NULL,CRYPTPROTECT_UI_FORBIDDEN,&loaded);
        free(sealed.pbData);
        if (ok) store.old=loaded;
        if (!ok || !cache_expand() || !cache_parse()) {
            fprintf(stderr,"cache: stale or damaged, rebuilding\n");
            store.count=0;
            store.old.cbData=0;
        }
    """, "cache adoption and rollback")
    check(opening[7:], """
        store.next=malloc(CACHE_BYTES);
        return store.next!=NULL;
    """, "enable only after successful open")
    open_bounds(capacity)


def check_cache_protocol(functions, capacity):
    """Check every cache definition, then seal the state against other users."""
    from prove_cache_commit import COMMIT_ASSUMPTIONS, prove_commit
    from prove_cache_file import FILE_ASSUMPTIONS, prove_files
    from prove_cache_rows import ROW_ASSUMPTIONS, prove_rows

    check_snapshot(functions)
    check_open(functions, capacity)
    check_lookup(functions)
    check_transfer(functions)
    check_append(functions)
    prove_rows(functions)
    prove_files(functions, capacity)
    prove_commit(functions)
    proofs = {**TRANSFER_ASSUMPTIONS, **ROW_ASSUMPTIONS, **FILE_ASSUMPTIONS, **COMMIT_ASSUMPTIONS}
    require(set(proofs) == {"cache_image", "cache_order", "cache_parse", "cache_close", "cache_append",
                            "cache_replace", "cache_seal", "cache_expand",
                            "z_cacheOpen", "z_cacheGet", "z_cachePut", "z_cacheCommit"},
            "incomplete cache rule set")
    private = set(proofs) | {"store", "cache_tag"}
    for name, fn in functions.items():
        if name not in proofs:
            require(private.isdisjoint(names(fn.body)), "unexpected cache access in " + name)
    return proofs
