#include "common.h"

#include <errno.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

_Noreturn void fail(const char *fmt, ...) {
    va_list args;
    va_start(args, fmt);
    vfprintf(stderr, fmt, args);
    va_end(args);
    fputc('\n', stderr);
    exit(1);
}

void *alloc(size_t bytes) {
    /* Small nodes, spellings and labels share a zero-filled chunk. */
    static unsigned char *next;
    static size_t left;
    /* MSVC's C headers do not expose max_align_t. The arena stores
       records containing pointers and integers up to 64 bits. */
    typedef union { void *pointer; uint64_t integer; } Alignment;
    const size_t alignment = _Alignof(Alignment);
    if (!bytes) bytes = 1;
    if (bytes > SIZE_MAX - (alignment - 1)) fail("allocation too large");
    bytes = (bytes + alignment - 1) / alignment * alignment;
    if (bytes > left) {
        left = bytes > 65536 ? bytes : 65536;
        next = calloc(1, left);
        if (!next) fail("out of memory");
    }
    void *result = next;
    next += bytes;
    left -= bytes;
    return result;
}

const char *format(const char *fmt, ...) {
    va_list args;
    va_start(args, fmt);
    int n = vsnprintf(NULL, 0, fmt, args);
    va_end(args);
    if (n < 0) fail("format error");
    char *s = alloc((size_t)n + 1);
    va_start(args, fmt);
    int written = vsnprintf(s, (size_t)n + 1, fmt, args);
    va_end(args);
    if (written != n) fail("format error");
    return s;
}

/* Consume the checked graph emitted by clc. The input is length-delimited.
   Match the front end's byte strings and integer-only JSON dialect. */
typedef struct { const char *p, *end; } Reader;

static void space(Reader *r) {
    while (r->p < r->end && strchr(" \n\r\t", *r->p)) r->p++;
}

static int take(Reader *r, char c) {
    if (r->p == r->end || *r->p != c) return 0;
    r->p++;
    return 1;
}

static const char *quoted(Reader *r) {
    if (!take(r, '"')) fail("expected graph string");
    const char *p = r->p;
    while (r->p < r->end && *r->p != '"') {
        if ((unsigned char)*r->p < 32) fail("invalid graph string");
        if (take(r, '\\') && r->p == r->end) fail("missing graph escape");
        r->p++;
    }
    const char *end = r->p;
    if (!take(r, '"')) fail("unterminated graph string");
    char *result = alloc((size_t)(end - p) + 1), *out = result;
    while (p < end) {
        char c = *p++;
        if (c == '\\') {
            c = *p++;
            if (c == 'n') c = '\n';
            else if (c == 'r') c = '\r';
            else if (c == 't') c = '\t';
            else if (c != '"' && c != '\\') fail("invalid graph escape");
        }
        *out++ = c;
    }
    return result;
}

static int decimal(char c) { return c >= '0' && c <= '9'; }

static Node *value(Reader *r, unsigned depth) {
    /* Up to 48 nested blocks, each with a statement list and a statement,
       plus 64 expression levels and the enclosing graph records. */
    if (depth > 256) fail("graph nesting too deep");
    space(r);
    if (r->p == r->end) fail("incomplete graph");
    Node *v = alloc(sizeof *v);
    v->start = r->p;
    char kind = *r->p;
    if (kind == '[' || kind == '{') {
        char close = kind == '[' ? ']' : '}';
        r->p++;
        space(r);
        size_t capacity = 0;
        if (!take(r, close)) {
            for (;;) {
                const char *key = NULL;
                if (kind == '{') {
                    key = quoted(r);
                    space(r);
                    if (!take(r, ':')) fail("missing graph field separator");
                }
                if (v->n == capacity) {
                    if (capacity > SIZE_MAX / sizeof *v->items / 2) fail("graph too large");
                    capacity = capacity ? capacity * 2 : 2;
                    Node **items = realloc(v->items, capacity * sizeof *items);
                    if (!items) fail("out of memory");
                    v->items = items;
                }
                Node *item = value(r, depth + 1);
                item->key = key;
                v->items[v->n++] = item;
                space(r);
                if (take(r, close)) break;
                if (!take(r, ',')) fail("missing graph separator");
                space(r);
            }
        }
    } else if (kind == '"') {
        v->str = quoted(r);
    } else if (kind == '-' || decimal(kind)) {
        take(r, '-');
        if (r->p == r->end || !decimal(*r->p)) fail("invalid graph integer");
        if (!take(r, '0')) while (r->p < r->end && decimal(*r->p)) r->p++;
        size_t n = (size_t)(r->p - v->start);
        char *text = alloc(n + 1);
        memcpy(text, v->start, n);
        v->str = text;
    } else {
        const char *word = kind == 't' ? "true" : kind == 'f' ? "false" : "null";
        while (*word) if (!take(r, *word++)) fail("invalid graph value");
    }
    v->len = (size_t)(r->p - v->start);
    return v;
}

Node *parse_json(const char *text, size_t size) {
    if (!text || size > PTRDIFF_MAX || memchr(text, 0, size)) fail("invalid graph input");
    Reader r = {text, text + size};
    Node *root = value(&r, 0);
    space(&r);
    if (r.p != r.end) fail("trailing graph data");
    return root;
}

Node *get(Node *obj, const char *key) {
    if (!obj || *obj->start != '{') return NULL;
    for (size_t i = 0; i < obj->n; i++)
        if (!strcmp(obj->items[i]->key, key)) return obj->items[i];
    return NULL;
}

Node *at(Node *seq, size_t index) {
    if (!seq || index >= seq->n) fail("graph index out of range");
    return seq->items[index];
}

const char *str(Node *v) {
    if (!v || !v->str) fail("expected graph string or integer");
    return v->str;
}

int64_t number(Node *v) {
    /* clc quotes large integers to preserve all 64 bits in JSON. */
    const char *s = str(v);
    if (!decimal(*s == '-' ? s[1] : s[0])) fail("expected graph integer");
    char *end;
    errno = 0;
    intmax_t n = strtoimax(s, &end, 10);
    if (errno == ERANGE || n < INT64_MIN || n > INT64_MAX || *end)
        fail("invalid i64 in graph");
    return (int64_t)n;
}

int is_array(Node *v)  { return v && *v->start == '['; }
int is_string(Node *v) { return v && *v->start == '"'; }
int is_null(Node *v)   { return v && *v->start == 'n'; }
int is_true(Node *v)   { return v && *v->start == 't'; }
int is_false(Node *v)  { return v && *v->start == 'f'; }

/* SHA-256 for the pinned bootstrap graph. The input is a byte span,
   independent of the target image's endianness and string encoding. */
static uint32_t rotate(uint32_t x, unsigned n) {
    return (x >> n) | (x << (32 - n));
}

static void sha256_block(uint32_t state[8], const unsigned char *block) {
    static const uint32_t k[64] = {
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
    };
    uint32_t w[64];
    for (int i = 0; i < 16; i++, block += 4)
        w[i] = (uint32_t)block[0] << 24 | (uint32_t)block[1] << 16 |
               (uint32_t)block[2] << 8 | block[3];
    for (int i = 16; i < 64; i++) {
        uint32_t x = w[i-15], y = w[i-2];
        uint32_t sx = rotate(x, 7) ^ rotate(x, 18) ^ (x >> 3);
        uint32_t sy = rotate(y, 17) ^ rotate(y, 19) ^ (y >> 10);
        w[i] = w[i-16] + sx + w[i-7] + sy;
    }
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
    for (int i = 0; i < 64; i++) {
        uint32_t t = h + (rotate(e, 6) ^ rotate(e, 11) ^ rotate(e, 25)) +
                     ((e & f) ^ (~e & g)) + k[i] + w[i];
        uint32_t u = (rotate(a, 2) ^ rotate(a, 13) ^ rotate(a, 22)) +
                     ((a & b) ^ (a & c) ^ (b & c));
        h = g; g = f; f = e; e = d + t;
        d = c; c = b; b = a; a = t + u;
    }
    state[0] += a; state[1] += b; state[2] += c; state[3] += d;
    state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}

const char *digest(const void *bytes, size_t length) {
    if (length > UINT64_MAX / 8 || (!bytes && length)) fail("invalid digest input");
    uint32_t state[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                         0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
    uint64_t bits = (uint64_t)length * 8;
    const unsigned char *p = bytes;
    while (length >= 64) {
        sha256_block(state, p);
        p += 64;
        length -= 64;
    }
    unsigned char tail[128] = {0};
    if (length) memcpy(tail, p, length);
    tail[length] = 0x80;
    size_t end = length < 56 ? 64 : 128;
    for (size_t i = 0; i < 8; i++) tail[end - 1 - i] = (unsigned char)(bits >> (8 * i));
    sha256_block(state, tail);
    if (end == 128) sha256_block(state, tail + 64);

    static const char hex[] = "0123456789abcdef";
    char *out = alloc(65);
    for (int i = 0; i < 64; i++)
        out[i] = hex[state[i / 8] >> (28 - 4 * (i % 8)) & 15];
    return out;
}
