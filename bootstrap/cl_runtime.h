// Runtime for explicitly unverified, sequential procedures. No compiler logic.
#ifndef CL_RUNTIME_H
#define CL_RUNTIME_H
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <limits.h>
#include <stdint.h>
#include <errno.h>
typedef long long V;
_Static_assert(CHAR_BIT==8 && sizeof(V)==8 && LLONG_MAX==9223372036854775807LL
               && LLONG_MIN==(-9223372036854775807LL-1), "requires signed 64-bit V");
_Static_assert(sizeof(size_t)<=sizeof(unsigned long long), "index comparison width");
_Static_assert(SIZE_MAX>=4294967295ULL, "size_t must hold input and output capacities");
// Only the entry unit owns runtime state in an incremental native build.
#if defined(CL_PART)
#define CL_DATA extern
#elif defined(CL_OWNER)
#define CL_DATA
#else
#define CL_DATA static
#endif
CL_DATA int cl_ac, cl_depth;
CL_DATA char **cl_av;
static V cl_stop(const char *message) {
    fprintf(stderr,"runtime: %s\n",message);
    exit(1);
}
static void cl_enter(void) {
    if (cl_depth>=384) cl_stop("call depth");
    ++cl_depth;
}
static V cl_leave(V x) {
    if (cl_depth<=0) return cl_stop("call depth");
    --cl_depth;
    return x;
}
static size_t cl_index(V k, size_t n) {
    if (k<0 || (unsigned long long)k>=n) cl_stop("buffer bounds");
    return (size_t)k;
}
#define CL_INDEX(a,k) cl_index((k),sizeof(a)/sizeof((a)[0]))
#define AT(a,k) ((a)[CL_INDEX(a,k)])
static V cl_add(V a,V b) {
    if ((b>0 && a>LLONG_MAX-b) || (b<0 && a<LLONG_MIN-b)) return cl_stop("addition overflow");
    return a+b;
}
static V cl_sub(V a,V b) {
    if ((b<0 && a>LLONG_MAX+b) || (b>0 && a<LLONG_MIN+b)) return cl_stop("subtraction overflow");
    return a-b;
}
static V cl_mul(V a,V b) {
    if (a>0 ? (b>0 ? a>LLONG_MAX/b : b<LLONG_MIN/a)
             : (a<0 && (b>0 ? a<LLONG_MIN/b : b<LLONG_MAX/a))) return cl_stop("multiplication overflow");
    return a*b;
}
static V cl_div(V a,V b) {
    if (!b || (a==LLONG_MIN && b==-1)) return cl_stop("invalid division");
    return a/b;
}
static V cl_mod(V a,V b) {
    if (!b || (a==LLONG_MIN && b==-1)) return cl_stop("invalid remainder");
    return a%b;
}

// Immutable byte strings. Zero denotes the empty string. All handles checked.
enum { STR_COUNT=65536, STR_BYTES=4194304, STR_BUCKETS=131071 };
_Static_assert(CHAR_MIN==0 || CHAR_MIN==-128, "byte strings require unsigned or two's complement char");
_Static_assert(INT_MAX>=2147483647 && INT_MAX>=STR_BYTES && STR_COUNT<=STR_BUCKETS && STR_BUCKETS<UINT_MAX,
               "text table indices and byte counts must fit");
CL_DATA char cl_pool[STR_BYTES];
CL_DATA int cl_off[STR_COUNT],cl_len[STR_COUNT],cl_map[STR_BUCKETS];
#ifdef CL_PART
extern int cl_used,cl_last;
#else
CL_DATA int cl_used=1,cl_last=0;
#endif
static const char *cl_ptr(V id) {
    if (id<0 || id>cl_last) cl_stop("invalid text");
    return cl_pool+cl_off[id];
}
static V cl_intern(const char *s,size_t n) {
    if (!n) return 0;
    unsigned h=0;
    for (size_t i=0;i<n;i++) {
        unsigned char c=(unsigned char)s[i];
        if (!c) return cl_stop("NUL in text");
        h=h*31u+c;
    }
    h%=STR_BUCKETS;
    while (cl_map[h]) {
        int j=cl_map[h];
        if (n==(size_t)cl_len[j] && !memcmp(cl_pool+cl_off[j],s,n)) return j;
        h=(h+1)%STR_BUCKETS;
    }
    if (cl_last+1>=STR_COUNT || n>=(size_t)(STR_BYTES-cl_used)) return cl_stop("text capacity");
    // Materialize the complete span before publishing any new table entry.
    // A source may itself be a view of previously interned bytes.
    int id=cl_last+1;
    int width=(int)n;
    int end=cl_used+width;
    memmove(cl_pool+cl_used,s,n);
    cl_pool[end]=0;
    cl_off[id]=cl_used;
    cl_len[id]=width;
    cl_used=end+1;
    cl_map[h]=id;
    cl_last=id;
    return id;
}
static V cl_s(const char *s) { return cl_intern(s,strlen(s)); }
/* Each cell belongs to one nonempty literal. Only first execution may
   intern it, preserving the observable order of new text handles. */
static V cl_literal(V *slot,const char *s) {
    if (!*slot) *slot=cl_s(s);
    return *slot;
}
static V z_nargs(void) { return cl_ac; }
static V z_arg(V k) { return cl_s(cl_av[cl_index(k,cl_ac)]); }
static V z_len(V id) { cl_ptr(id); return cl_len[id]; }
static V z_byte(V id,V i) {
    const char *s=cl_ptr(id);
    return i>=0 && i<cl_len[id] ? (unsigned char)s[i] : 0;
}
static V z_part(V id,V start,V n) {
    const char *s=cl_ptr(id);
    if (start<0 || n<0 || start>cl_len[id] || n>cl_len[id]-start) return cl_stop("substring bounds");
    return cl_intern(s+start,(size_t)n);
}
static V z_read(V name) {
    FILE *f=fopen(cl_ptr(name),"rb");
    if (!f) { perror(cl_ptr(name)); exit(2); }
    static char bytes[1024*1024+1];
    size_t n=fread(bytes,1,sizeof bytes,f);
    int bad=ferror(f);
    if (fclose(f)) bad=1;
    if (bad || n==sizeof bytes || memchr(bytes,0,n)) return cl_stop("expected text up to 1 MiB without NUL");
    return cl_intern(bytes,n);
}
static V z_number(V id) {
    const char *s=cl_ptr(id);
    char *end;
    errno=0;
    V x=strtoll(s,&end,10);
    if (errno || end==s || *end) return cl_stop("integer range or syntax");
    return x;
}
// One optional in-memory output stream. Captured fragments are ordinary
// immutable strings. No scratch file is created when switching destinations.
CL_DATA char *cl_capture;
CL_DATA size_t cl_written,cl_capacity;
// Only a missed C body can stream to stdout. Zero keeps ordinary captures
// private. A positive byte limit becomes negative once the prefix is sent.
CL_DATA V cl_body_limit;
#undef CL_DATA
static V z_capture(void) {
    if (cl_capture || cl_body_limit<0) return cl_stop("nested capture");
    cl_capacity=512;
    cl_written=0;
    cl_capture=malloc(cl_capacity+1);
    if (!cl_capture) return cl_stop("capture memory");
    return 0;
}
static V cl_write(const char *s,size_t n) {
    if (cl_capture && cl_body_limit>0 && n>(size_t)cl_body_limit-cl_written) {
        if (fwrite(cl_capture,1,cl_written,stdout)!=cl_written) return cl_stop("output");
        free(cl_capture);
        cl_capture=NULL;
        cl_body_limit=-1;
    }
    if (!cl_capture) {
        if (fwrite(s,1,n,stdout)!=n) return cl_stop("output");
        return 0;
    }
    if (n>STR_BYTES-cl_written) return cl_stop("capture capacity");
    if (cl_written+n>cl_capacity) {
        while (cl_written+n>cl_capacity) cl_capacity*=2;
        cl_capture=realloc(cl_capture,cl_capacity+1);
        if (!cl_capture) return cl_stop("capture memory");
    }
    memcpy(cl_capture+cl_written,s,n);
    cl_written+=n;
    return 0;
}
// Transfer the single bounded capture to a consumer. In particular,
// temporary cache keys and C bodies do not consume permanent string IDs.
static char *cl_take_capture(void) {
    if (!cl_capture) cl_stop("no active capture");
    char *s=cl_capture;
    s[cl_written]=0;
    cl_capture=NULL;
    return s;
}
static V z_finish(void) {
    char *s=cl_take_capture();
    V result=cl_intern(s,cl_written);
    free(s);
    return result;
}
// Baselines can be larger than their source. Compare the captured bytes
// directly, allowing the same trailing line endings as the CL frontend.
static V z_matchFile(V path) {
    FILE *file=fopen(cl_ptr(path),"rb");
    if (!file) { perror(cl_ptr(path)); exit(2); }
    char *expected=cl_take_capture();
    size_t pos=0;
    unsigned char block[4096];
    int match=1;
    while (pos<cl_written) {
        size_t n=cl_written-pos;
        if (n>sizeof block) n=sizeof block;
        if (fread(block,1,n,file)!=n || memcmp(block,expected+pos,n)) {
            match=0;
            break;
        }
        pos+=n;
    }
    if (match) {
        int c=fgetc(file);
        while (c=='\r' || c=='\n') c=fgetc(file);
        match=c==EOF;
    }
    int bad=ferror(file);
    if (fclose(file)) bad=1;
    free(expected);
    if (bad) {
        fprintf(stderr,"%s: baseline read failed\n",cl_ptr(path));
        exit(2);
    }
    return match;
}
static V z_put(V x) { const char *s=cl_ptr(x); return cl_write(s,(size_t)cl_len[x]); }
static V z_num(V x) {
    char text[32];
    int n=snprintf(text,sizeof text,"%lld",x);
    if (n<0 || (size_t)n>=sizeof text) return cl_stop("decimal output");
    return cl_write(text,(size_t)n);
}
static V z_warn(V x) { fputs(cl_ptr(x),stderr); return 0; }
static V z_warnNum(V x) { fprintf(stderr,"%lld",x); return 0; }
static V z_failAt(V line,V code,V detail) {
    if (line) fprintf(stderr,"%s:%lld: ",cl_ac>2?cl_av[2]:"input",line);
    fprintf(stderr,"%s %s\n",cl_ptr(code),cl_ptr(detail));
    exit(1);
}
static V z_quote(V x) {
    const unsigned char *s=(const unsigned char *)cl_ptr(x);
    cl_write("\"",1);
    for (;*s;s++) {
        if (*s=='\r') cl_write("\\r",2);
        else if (*s=='\n') cl_write("\\n",2);
        else if (*s=='\t') cl_write("\\t",2);
        else {
            if (*s<32) return cl_stop("invalid text character");
            if (*s=='"' || *s=='\\') cl_write("\\",1);
            cl_write((const char *)s,1);
        }
    }
    return cl_write("\"",1);
}
static V z_decode(V raw) {
    const char *s=cl_ptr(raw);
    unsigned char buf[4096];
    size_t n=0;
    while (*s) {
        int c=(unsigned char)*s++;
        if (c<32 || n>=sizeof buf) return cl_stop("invalid string literal");
        if (c=='\\') {
            c=(unsigned char)*s++;
            if (c=='n') c='\n';
            else if (c=='r') c='\r';
            else if (c=='t') c='\t';
            else if (c!='"' && c!='\\') return cl_stop("invalid escape");
        }
        buf[n++]=(unsigned char)c;
    }
    return cl_intern((const char *)buf,n);
}
#if defined(CLC_LOCAL_CACHE) && defined(_WIN32)
#include "local_cache.h"
#else
// A generated standalone program is never given write access to the
// compiler's proof store. Compilers without a store always do a cold build.
static V z_cacheOpen(V path) { (void)path; return 0; }
static V z_cacheGet(V kind,V name,V key) { (void)kind; (void)name; (void)key; return 0; }
static V z_cachePut(V kind,V name,V key,V value) { (void)kind; (void)name; (void)key; (void)value; return 0; }
static V z_cacheCommit(void) { return 0; }
#endif
#endif
