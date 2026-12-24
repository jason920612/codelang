// Local byte store for the trusted compiler build only. A cache is one
// replaceable snapshot, never a log. The compiler supplies the dependency
// rules and exact keys. No file offsets or machine pointers are serialized.
#ifndef CLC_LOCAL_CACHE_H
#define CLC_LOCAL_CACHE_H
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <wincrypt.h>
#include <compressapi.h>

// At most 1024 contract/proof pairs and 1024 C bodies. A check-only run
// may carry over all C bodies from a different, previously emitted graph.
enum { CACHE_BYTES=2*1024*1024, CACHE_RECORDS=3*1024, CACHE_GROUPS=5 };
_Static_assert(PTRDIFF_MAX>=2147483647 && sizeof(DWORD)==4 && sizeof(unsigned long)==4,
               "cache offsets and file lengths require Windows widths");
static const char cache_tag[]="CLMEMO01";
typedef struct {
    unsigned group;
    const char *name,*key,*data;
} CacheEntry;
typedef struct {
    const char *path;
    DATA_BLOB image,old;
    CacheEntry rows[CACHE_RECORDS];
    unsigned count,written,touched[CACHE_GROUPS];
    unsigned char *next;
    size_t used;
    int overflow,committed;
    char *pending_key;
    const char *cached_body;
    V pending_group,pending_name;
} LocalCache;
#ifdef CL_PART
extern LocalCache store;
#elif defined(CL_OWNER)
LocalCache store;
#else
static LocalCache store;
#endif

// Restrict reuse to this user's protected data and this exact compiler.
// The executable is optional entropy, not part of the on-disk snapshot.
static int cache_image(void) {
    wchar_t file[32768];
    DWORD len=GetModuleFileNameW(NULL,file,32768);
    if (!len || len>=32768) return 0;
    FILE *exe=_wfopen(file,L"rb");
    if (!exe) return 0;
    long n=fseek(exe,0,SEEK_END) ? -1 : ftell(exe);
    int ok=0;
    if (n>0 && n<=16*1024*1024 && !fseek(exe,0,SEEK_SET)) {
        store.image.pbData=malloc((size_t)n);
        store.image.cbData=(DWORD)n;
        ok=store.image.pbData && fread(store.image.pbData,1,(size_t)n,exe)==(size_t)n;
    }
    if (fclose(exe)) ok=0;
    return ok;
}
// Sort the fixed row index only. The original byte image stays intact for
// the fast unchanged-snapshot check and exact comparisons on a lookup.
static int cache_order(const void *left,const void *right) {
    const CacheEntry *a=left,*b=right;
    if (a->group!=b->group) return a->group<b->group ? -1 : 1;
    return strcmp(a->name,b->name);
}
static int cache_parse(void) {
    if (!store.old.pbData || !store.old.cbData || store.old.cbData>CACHE_BYTES || store.count) return 0;
    const char *p=(const char *)store.old.pbData;
    const char *end=p+store.old.cbData;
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
    qsort(store.rows,store.count,sizeof store.rows[0],cache_order);
    // Lookup and comparison must agree on a unique record per name.
    for (unsigned i=1;i<store.count;i++) {
        if (!cache_order(&store.rows[i-1],&store.rows[i])) return 0;
    }
    return 1;
}
static void cache_close(void) {
    free(store.pending_key);
    free(store.image.pbData);
    free(store.next);
    if (store.old.pbData) LocalFree(store.old.pbData);
}
// Group zero is reserved for a compressed snapshot. Its four-byte length
// and the payload are protected together. Only changed snapshots reach here.
static int cache_seal(DATA_BLOB plain,DATA_BLOB *sealed) {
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
    int saved=CryptProtectData(&plain,NULL,&store.image,NULL,NULL,CRYPTPROTECT_UI_FORBIDDEN,sealed);
    free(packed);
    return saved;
}
static int cache_expand(void) {
    if (!store.old.pbData || !store.old.cbData || store.old.cbData>CACHE_BYTES) return 0;
    if (store.old.pbData[0]!=0) return 1;
    if (store.old.cbData<=5) return 0;
    DWORD expected=0;
    memcpy(&expected,store.old.pbData+1,4);
    if (expected<4096 || expected>CACHE_BYTES || expected<=store.old.cbData) return 0;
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
}
static V z_cacheOpen(V path) {
    const char *file=cl_ptr(path);
    size_t n=strlen(file);
    if (store.path || n<=8 || strcmp(file+n-8,".clcache")) return cl_stop("expected PATH.clcache");
    store.path=file;
    if (atexit(cache_close) || !cache_image()) return 0;
    FILE *in=fopen(file,"rb");
    if (!in) {
        if (errno!=ENOENT) return 0;
    } else {
        char magic[8];
        if (fread(magic,1,8,in)!=8 || memcmp(magic,cache_tag,8)) {
            fclose(in);
            fprintf(stderr,"cache: unknown file, leaving it intact\n");
            return 0;
        }
        DWORD limit=CACHE_BYTES+4096;
        DATA_BLOB sealed={0,malloc(limit)};
        if (!sealed.pbData) { fclose(in); return 0; }
        sealed.cbData=(DWORD)fread(sealed.pbData,1,limit,in);
        int bad=ferror(in);
        if (fclose(in)) bad=1;
        if (bad) { free(sealed.pbData); return 0; }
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
    }
    // Only successful opens may enable lookups, writes or publication.
    store.next=malloc(CACHE_BYTES);
    return store.next!=NULL;
}
static V z_cacheGet(V group,V name,V key) {
    if (group<1 || group>=CACHE_GROUPS || !store.next || store.committed) return cl_stop("invalid cache group");
    if (store.pending_key) return cl_stop("unfinished cache record");
    store.touched[group]=1;
    const char *id=cl_ptr(name);
    // Key zero transfers the capture, never an interned source string.
    if (!key) {
        store.pending_key=cl_take_capture();
        store.pending_group=group;
        store.pending_name=name;
        store.cached_body=NULL;
    }
    const char *bytes=key ? cl_ptr(key) : store.pending_key;
    const CacheEntry lookup={(unsigned)group,id,NULL,NULL};
    const CacheEntry *r=bsearch(&lookup,store.rows,store.count,sizeof store.rows[0],cache_order);
    if (r && !strcmp(r->key,bytes)) {
        if (!key && group>=3) {
            store.cached_body=r->data;
            return 1;
        }
        return cl_s(r->data);
    }
    if (!key && group>=3) cl_body_limit=CACHE_BYTES;
    return 0;
}
static void cache_append(unsigned group,const char *name,const char *key,const char *data) {
    const char *fields[]={name,key,data};
    if (store.overflow) return;
    if (store.written>=CACHE_RECORDS || store.used>=CACHE_BYTES || !*name || !*key || !*data) { store.overflow=1; return; }
    ++store.written;
    store.next[store.used++]=(unsigned char)group;
    for (int i=0;i<3;i++) {
        size_t n=strlen(fields[i])+1;
        if (n>CACHE_BYTES-store.used) { store.overflow=1; return; }
        memcpy(store.next+store.used,fields[i],n);
        store.used+=n;
    }
}
static V z_cachePut(V group,V name,V key,V data) {
    if (group<1 || group>=CACHE_GROUPS || !store.next || store.committed) return cl_stop("invalid cache group");
    store.touched[group]=1;
    if (key) {
        if (store.pending_key) return cl_stop("unfinished cache record");
        cache_append((unsigned)group,cl_ptr(name),cl_ptr(key),cl_ptr(data));
        return 0;
    }
    if (!store.pending_key || store.pending_group!=group || store.pending_name!=name)
        return cl_stop("mismatched cache record");
    char *fresh=NULL;
    const char *value;
    if (group>=3) {
        if (data || (store.cached_body && cl_capture)) return cl_stop("unexpected code capture");
        if (cl_body_limit<0) {
            // The entire oversized body has already gone to stdout.
            store.overflow=1;
            value=NULL;
        } else {
            if (!store.cached_body) fresh=cl_take_capture();
            value=fresh ? fresh : store.cached_body;
            cl_write(value,strlen(value));
        }
        cl_body_limit=0;
    } else {
        value=cl_ptr(data);
    }
    if (value) cache_append((unsigned)group,cl_ptr(name),store.pending_key,value);
    free(fresh);
    free(store.pending_key);
    store.pending_key=NULL;
    store.cached_body=NULL;
    return 0;
}
static int cache_replace(DATA_BLOB sealed) {
    size_t n=strlen(store.path);
    char *pending=malloc(n+24);
    if (!pending) return 0;
    memcpy(pending,store.path,n);
    memcpy(pending+n,".tmp",5);
    HANDLE out=CreateFileA(pending,GENERIC_WRITE,0,NULL,CREATE_NEW,FILE_ATTRIBUTE_NORMAL,NULL);
    // Never take ownership of an abandoned or concurrently created file.
    // Try one process-specific sibling instead of accumulating retries.
    if (out==INVALID_HANDLE_VALUE && GetLastError()==ERROR_FILE_EXISTS) {
        int len=snprintf(pending+n,24,".tmp.%lu",(unsigned long)GetCurrentProcessId());
        if (len>0 && len<24)
            out=CreateFileA(pending,GENERIC_WRITE,0,NULL,CREATE_NEW,FILE_ATTRIBUTE_NORMAL,NULL);
    }
    int ok=0;
    if (out!=INVALID_HANDLE_VALUE) {
        DWORD written=0;
        ok=WriteFile(out,cache_tag,8,&written,NULL) && written==8 &&
           WriteFile(out,sealed.pbData,sealed.cbData,&written,NULL) && written==sealed.cbData;
        if (!CloseHandle(out)) ok=0;
        if (ok) ok=MoveFileExA(pending,store.path,MOVEFILE_REPLACE_EXISTING)!=0;
        if (!ok) DeleteFileA(pending);
    }
    free(pending);
    return ok;
}
static V z_cacheCommit(void) {
    if (!store.next || store.committed || store.pending_key || cl_capture || fflush(stdout) || ferror(stdout)) return 0;
    store.committed=1;
    // Treat the two code groups as one snapshot. Checking without emitting
    // preserves code, while emitting replaces both groups even when the new
    // project has no functions or no procedures in one of them.
    if (!store.touched[3] && !store.touched[4]) {
        for (unsigned i=0;i<store.count;i++) {
            const CacheEntry *r=&store.rows[i];
            if (r->group==3 || r->group==4) cache_append(r->group,r->name,r->key,r->data);
        }
    }
    if (store.overflow) return 0;
    if (store.used==store.old.cbData && store.written==store.count) {
        if (!store.used || !memcmp(store.next,store.old.pbData,store.used)) return 2;
        // Independent declarations can change order. Only compare complete
        // rows produced by cache_append after the overflow check. Match the
        // payload too: a changed import can invalidate an unchanged proof key.
        unsigned char matched[CACHE_RECORDS]={0};
        const char *p=(const char *)store.next;
        unsigned paired=0;
        while (paired<store.written) {
            unsigned group=(unsigned)*p++;
            const char *name=p;
            p+=strlen(p)+1;
            const char *key=p;
            p+=strlen(p)+1;
            const char *data=p;
            p+=strlen(p)+1;
            const CacheEntry lookup={group,name,key,data};
            const CacheEntry *r=bsearch(&lookup,store.rows,store.count,sizeof store.rows[0],cache_order);
            if (!r || strcmp(r->key,key) || strcmp(r->data,data)) break;
            size_t i=(size_t)(r-store.rows);
            if (matched[i]) break;
            matched[i]=1;
            ++paired;
        }
        if (paired==store.written) return 2;
    }
    DATA_BLOB plain={(DWORD)store.used,store.next},sealed={0};
    if (!cache_seal(plain,&sealed)) return 0;
    int ok=sealed.pbData && sealed.cbData && sealed.cbData<CACHE_BYTES+4096 && cache_replace(sealed);
    if (sealed.pbData) LocalFree(sealed.pbData);
    return ok;
}
#endif
