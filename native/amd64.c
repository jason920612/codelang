/* Single-image AMD64 encoder. Only the final link assigns section RVAs. */
#include "amd64.h"
#include "common.h"
#include <limits.h>
#include <stdlib.h>
#include <string.h>

enum { PAGE = 4096, FILE_BLOCK = 512, HASH_SIZE = 32749 };
enum { UNBOUND, CODE, DATA, BSS, IAT };
typedef struct { unsigned char *p; size_t size, capacity; } Buffer;
typedef struct Symbol {
    struct Symbol *next, *alias;
    size_t offset;
    int kind;
    char name[];
} Symbol;
typedef struct Ref {
    struct Ref *next;
    Symbol *target;
    size_t pos;
} Ref;
static Symbol *symbols[HASH_SIZE];
static Ref *refs, **pending = &refs;
static Buffer code, data, imports;
static size_t zero, serial;
static int win;
static uint32_t text_rva, iat_size, reloc_rva;
static struct {
    size_t begin, base;
    Ref **first;
} unit;

static uint64_t align_size(uint64_t size, unsigned alignment) {
    return (size + alignment - 1) / alignment * alignment;
}

static unsigned char *grow(Buffer *b, size_t count) {
    if (count > INT32_MAX - b->size) fail("native section too large");
    size_t old = b->size, size = old + count;
    if (size > b->capacity) {
        size_t next = b->capacity ? b->capacity * 2 : 512;
        if (next < size) next = size;
        unsigned char *p = realloc(b->p, next);
        if (!p) fail("native encoder out of memory");
        b->p = p;
        b->capacity = next;
    }
    b->size = size;
    return b->p + old;
}

static void append(Buffer *b, const void *src, size_t n) {
    if (n) memcpy(grow(b, n), src, n);
}

static void padding(Buffer *b, size_t n) {
    if (n) memset(grow(b, n), 0, n);
}

/* The host's endianness and structure packing do not affect the image. */
static void u32(unsigned char *p, uint32_t n) {
    for (int i = 0; i < 4; ++i) p[i] = (unsigned char)(n >> (8*i));
}

static void u64(unsigned char *p, uint64_t n) {
    u32(p, (uint32_t)n);
    u32(p + 4, (uint32_t)(n >> 32));
}

static Symbol *symbol(Label name) {
    if (!name || !*name) fail("empty native label");
    uint32_t h = 0;
    const unsigned char *p = (const unsigned char *)name;
    while (*p) h = 31u*h + *p++;
    Symbol **head = &symbols[h % HASH_SIZE];
    for (Symbol *s = *head; s; s = s->next)
        if (!strcmp(s->name, name)) return s;
    size_t n = strlen(name) + 1;
    Symbol *s = alloc(sizeof *s + n);
    memcpy(s->name, name, n);
    s->next = *head;
    *head = s;
    return s;
}

static Symbol *define(Label name, int kind, size_t offset) {
    Symbol *s = symbol(name);
    if (s->kind || s->alias) fail("duplicate native label %s", name);
    s->kind = kind;
    s->offset = offset;
    return s;
}

void alias_label(Label name, Label target) {
    Symbol *s = symbol(name), *to = symbol(target);
    if (s->kind || s->alias) fail("duplicate native label %s", name);
    for (Symbol *p = to; p; p = p->alias)
        if (s == p) fail("cyclic native alias %s", name);
    s->alias = to;
}

Label fresh(void) { return format("@%zu", ++serial); }
void mark(Label name) { define(name, CODE, code.size); }

Label bss(size_t bytes) {
    if (!bytes || zero > INT32_MAX || bytes > INT32_MAX - zero)
        fail("native static storage exceeds RIP-relative range");
    Symbol *s = define(fresh(), BSS, zero);
    zero += (size_t)align_size(bytes, 8);
    return s->name;
}

Label literal(const char *value) {
    size_t n = strlen(value);
    if (n > 4096) fail("invalid string literal");
    char key[4099] = "@L";
    memcpy(key + 2, value, n + 1);
    Symbol *s = symbol(key);
    if (!s->kind) {
        s->kind = DATA;
        s->offset = data.size;
        append(&data, value, n + 1);
    }
    return s->name;
}

void byte(unsigned value) {
    if (value > 255) fail("invalid AMD64 byte");
    *grow(&code, 1) = (unsigned char)value;
}

void disp32(int32_t value) { u32(grow(&code, 4), (uint32_t)value); }

static unsigned digit(unsigned char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    fail("invalid AMD64 hexadecimal byte");
}

void raw(const char *hex) {
    const unsigned char *p = (const unsigned char *)hex;
    while (*p) {
        if (*p == ' ' || (*p >= 9 && *p <= 13)) { ++p; continue; }
        byte(digit(p[0])*16 + digit(p[1]));
        p += 2;
    }
}

static void reference(size_t pos, Symbol *target) {
    Ref *r = alloc(sizeof *r);
    r->target = target;
    r->pos = pos;
    *pending = r;
    pending = &r->next;
}

static void relative(Label target) {
    reference(code.size, symbol(target));
    disp32(0);
}

static void patch(unsigned char *p, int64_t displacement) {
    if (displacement < INT32_MIN || displacement > INT32_MAX)
        fail("native image exceeds RIP-relative range");
    u32(p, (uint32_t)displacement);
}

static unsigned condition(const char *cc) {
    static const char *const names[16] = {
        "o", NULL, "b", "ae", "e", "ne", "be", "a",
        "s", "ns", NULL, NULL, "l", "ge", "le", "g"
    };
    for (unsigned i = 0; i < 16; ++i)
        if (names[i] && !strcmp(names[i], cc)) return i;
    fail("invalid AMD64 condition %s", cc);
}

void call(Label target) { byte(0xe8); relative(target); }
void jmp(Label target) { byte(0xe9); relative(target); }
void ret(void) { byte(0xc3); }
void api(const char *name) {
    if (!win) fail("Windows import requested on Linux");
    raw("ff 15");
    relative(format("@api:%s", name));
}

/* Field equations follow PairBytes, RegBytes, ConditionBytes and
   StackPrefix in compiler/amd64.cl. Register codes always occupy 4 bits. */
void jcc(const char *cc, Label target) {
    byte(0x0f); byte(0x80 + condition(cc)); relative(target);
}

void boolean_cc(const char *cc) {
    byte(0x0f); byte(0x90 + condition(cc)); raw("c0 0f b6 c0");
}

static unsigned reg(int r) {
    if ((unsigned)r > 15) fail("invalid AMD64 register");
    return (unsigned)r;
}

static void rip(unsigned op, unsigned r, Label target) {
    byte(0x48 + 4*(r / 8)); byte(op); byte(5 + 8*(r % 8));
    relative(target);
}

void addr(int r, Label target) { rip(0x8d, reg(r), target); }
void load(int r, Label target) { rip(0x8b, reg(r), target); }
void store(Label target, int r) { rip(0x89, reg(r), target); }

static void rr(unsigned op, unsigned d, unsigned s) {
    byte(0x48 + 4*(s / 8) + d / 8);
    byte(op);
    byte(0xc0 + 8*(s % 8) + d % 8);
}

void mov(int d, int s) { rr(0x89, reg(d), reg(s)); }
void add(int d, int s) { rr(0x01, reg(d), reg(s)); }
void sub(int d, int s) { rr(0x29, reg(d), reg(s)); }
void cmp(int d, int s) { rr(0x39, reg(d), reg(s)); }
void test(int r) { rr(0x85, reg(r), reg(r)); }

void imm(int r, int64_t value) {
    unsigned n = reg(r);
    byte(0x48 + n / 8);
    if (value >= INT32_MIN && value <= INT32_MAX) {
        byte(0xc7); byte(0xc0 + n % 8); disp32((int32_t)value);
    } else {
        byte(0xb8 + n % 8);
        u64(grow(&code, 8), (uint64_t)value);
    }
}

static void stack(unsigned op, unsigned r) {
    if (r >= 8) byte(0x41);
    byte(op + r % 8);
}
void push(int r) { stack(0x50, reg(r)); }
void pop(int r) { stack(0x58, reg(r)); }

/* The checked executable and the procedure runtime share the two DLLs.
   File access extends only the kernel32 import list of the latter. */
static void import_table(int procedures) {
    static const char *const names[] = {
        "WriteFile", "GetStdHandle", "ExitProcess", "GetCommandLineW",
        "WideCharToMultiByte", "MultiByteToWideChar", "CreateFileW", "ReadFile",
        "CloseHandle", "CommandLineToArgvW"
    };
    const char *dlls[2] = {"kernel32.dll", "shell32.dll"};
    const int kernel_count = procedures ? 9 : 5;
    iat_size = (uint32_t)(kernel_count + 3)*8;
    uint32_t slot = 0;
    padding(&imports, 2*iat_size + 60);
    for (int dll = 0; dll < 2; ++dll) {
        unsigned char *d = imports.p + 2*iat_size + 20*dll;
        u32(d, PAGE + slot + iat_size);
        u32(d + 12, PAGE + (uint32_t)imports.size);
        u32(d + 16, PAGE + slot);
        append(&imports, dlls[dll], strlen(dlls[dll]) + 1);
        for (int i = dll ? 9 : 0; i < (dll ? 10 : kernel_count); ++i) {
            padding(&imports, imports.size % 2);
            define(format("@api:%s", names[i]), IAT, PAGE + slot);
            u64(imports.p + slot, PAGE + imports.size);
            padding(&imports, 2);
            append(&imports, names[i], strlen(names[i]) + 1);
            slot += 8;
        }
        slot += 8;  /* zero terminator for each DLL */
    }
    memcpy(imports.p + iat_size, imports.p, iat_size);
    padding(&imports, (4 - imports.size % 4) % 4);
    reloc_rva = PAGE + (uint32_t)imports.size;
    /* The position-independent code needs only ABSOLUTE padding. */
    unsigned char *block = grow(&imports, 12);
    u32(block, text_rva); u32(block + 4, 12); u32(block + 8, 0);
    if (imports.size > PAGE) fail("PE imports exceed reserved page");
}

void amd64_init(int windows, int procedures) {
    if (text_rva) fail("native encoder already initialized");
    win = windows;
    text_rva = win ? 2*PAGE : PAGE;
    if (win) import_table(procedures);
}

/* Record sizes and fields match compiler/elf64.cl and compiler/pe64.cl.
   The output from alloc is zeroed, including any file alignment gaps. */
static unsigned char *record(unsigned char *dst, const uint32_t *words, size_t count) {
    for (size_t i = 0; i < count; ++i) u32(dst + 4*i, words[i]);
    return dst + 4*count;
}

static void elf_load(unsigned char *p, uint32_t flags, uint64_t offset,
                     uint64_t file_size, uint64_t memory_size) {
    u32(p, 1); u32(p + 4, flags);
    u64(p + 8, offset); u64(p + 16, offset); u64(p + 24, offset);
    u64(p + 32, file_size); u64(p + 40, memory_size); u64(p + 48, PAGE);
}

static unsigned char *elf_image(size_t *bytes, uint64_t start, uint64_t memory) {
    uint32_t count = memory ? 4 : 3;
    uint32_t header[16] = {
        [0] = 0x464c457f, [1] = 0x10102, [4] = 0x3e0003, [5] = 1,
        [6] = PAGE, [8] = 64, [13] = 64 + 56*65536, [14] = count
    };
    uint64_t size = memory ? start + data.size : (uint64_t)PAGE + code.size;
    if (size > SIZE_MAX) fail("ELF image too large");
    *bytes = (size_t)size;
    unsigned char *out = alloc(*bytes);
    unsigned char *p = record(out, header, 16);
    elf_load(p, 4, 0, 64 + 56*count, 64 + 56*count);
    elf_load(p + 56, 5, PAGE, code.size, code.size);
    p += 112;
    if (memory) {
        elf_load(p, 6, start, data.size, memory);
        p += 56;
    }
    u32(p, 0x6474e551); u32(p + 4, 6); u64(p + 48, 16);  /* non-executable stack */
    memcpy(out + PAGE, code.p, code.size);
    if (data.size) memcpy(out + start, data.p, data.size);
    return out;
}

static unsigned char *pe_image(size_t *bytes, uint64_t start, uint64_t memory) {
    uint64_t size = start + align_size(memory, PAGE);
    if (size > INT32_MAX) fail("PE32+ image must be smaller than 2 GiB");
    uint32_t count = memory ? 3 : 2;
    uint32_t header = (uint32_t)align_size(328 + 40*count, FILE_BLOCK);
    Buffer *sections[] = {&imports, &code, &data};
    uint32_t rva[] = {PAGE, text_rva, (uint32_t)start};
    uint32_t file[3];
    for (int i = 0; i < 3; ++i)
        file[i] = (uint32_t)align_size(sections[i]->size, FILE_BLOCK);
    *bytes = header + file[0] + file[1] + file[2];
    unsigned char *out = alloc(*bytes);
    uint32_t dos[16] = {[0] = 0x5a4d, [15] = 64};
    uint32_t coff[6] = {[0] = 0x4550, [1] = 0x8664 + count*65536, [5] = 0x2200f0};
    uint32_t optional[16] = {
        0x1020b, file[1], file[0] + file[2], (uint32_t)zero, text_rva, text_rva,
        0x40000000, 1, PAGE, FILE_BLOCK, 6, 0, 6, 0, (uint32_t)size, header
    };
    uint32_t windows[12] = {
        [1] = 0x1600003, [2] = 16*1024*1024, [4] = 65536,
        [6] = 1024*1024, [8] = PAGE, [11] = 16
    };
    uint32_t directories[32] = {
        [2] = PAGE + 2*iat_size, [3] = 60, [10] = reloc_rva, [11] = 12,
        [24] = PAGE, [25] = iat_size
    };
    unsigned char *p = record(out, dos, 16);
    p = record(p, coff, 6);
    p = record(p, optional, 16);
    p = record(p, windows, 12);
    p = record(p, directories, 32);
    const char *names[] = {".idata", ".text", ".data"};
    uint32_t flags[] = {0x40000040, 0x60000020, data.size ? 0xc0000040u : 0xc0000080u};
    uint32_t pos = header;
    for (uint32_t i = 0; i < count; ++i) {
        Buffer *section = sections[i];
        memcpy(p, names[i], strlen(names[i]));
        u32(p + 8, (uint32_t)(i == 2 ? memory : section->size));
        u32(p + 12, rva[i]);
        u32(p + 16, file[i]);
        u32(p + 20, file[i] ? pos : 0);
        u32(p + 36, flags[i]);
        if (section->size) memcpy(out + pos, section->p, section->size);
        pos += file[i];
        p += 40;
    }
    return out;
}

unsigned char *amd64_finish(size_t *bytes) {
    if (!code.size || !text_rva) fail("empty native program");
    padding(&data, (8 - data.size % 8) % 8);
    uint64_t start = text_rva + align_size(code.size, PAGE);
    uint64_t memory = (uint64_t)data.size + zero;
    int64_t bases[] = {0, text_rva, (int64_t)start, (int64_t)(start + data.size), 0};
    for (Ref *r = refs; r; r = r->next) {
        Symbol *s = r->target;
        while (s->alias) s = s->alias;
        if (!s->kind) fail("unresolved native label %s", s->name);
        int64_t address = bases[s->kind] + (int64_t)s->offset;
        patch(code.p + r->pos, address - text_rva - (int64_t)r->pos - 4);
    }
    return win ? pe_image(bytes, start, memory) : elf_image(bytes, start, memory);
}

/* A cached function carries no image addresses. Its internal branches
   retain their displacements. The remaining references use an external
   label, a literal value, or a local byte offset into its BSS allocation.
   CLF1: magic, total size, code size, BSS size, code, then (pos,tag,arg).
   All sizes and positions are little-endian uint32. */
enum { UNIT_HEADER = 16, REF_NAME = 1, REF_TEXT = 2, REF_LOCAL = 3 };

static uint32_t read32(const unsigned char *p) {
    return p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

void fragment_begin(void) {
    if (unit.first) fail("nested native fragment");
    unit.first = pending;
    unit.begin = code.size;
    unit.base = zero;
}

const unsigned char *fragment_end(size_t *bytes) {
    if (!unit.first || code.size == unit.begin) fail("empty native fragment");
    Buffer out = {0};
    size_t n = code.size - unit.begin;
    padding(&out, UNIT_HEADER);
    append(&out, code.p + unit.begin, n);
    for (Ref *r = *unit.first; r; r = r->next) {
        Symbol *s = r->target;
        uint32_t pos = (uint32_t)(r->pos - unit.begin);
        if (s->name[0] == '@' && s->kind == CODE) {
            if (s->offset < unit.begin) fail("nonlocal anonymous code label");
            patch(out.p + UNIT_HEADER + pos, (int64_t)s->offset - (int64_t)r->pos - 4);
            continue;
        }
        unsigned char *row = grow(&out, 5);
        u32(row, pos);
        if (s->name[0] != '@' || s->kind == IAT) {
            row[4] = REF_NAME;
            append(&out, s->name, strlen(s->name) + 1);
        } else if (s->kind == DATA) {
            row[4] = REF_TEXT;
            append(&out, s->name + 2, strlen(s->name + 2) + 1);
        } else if (s->kind == BSS && s->offset >= unit.base) {
            row[4] = REF_LOCAL;
            u32(grow(&out, 4), (uint32_t)(s->offset - unit.base));
        } else fail("nonlocal anonymous storage reference");
    }
    memcpy(out.p, "CLF1", 4);
    u32(out.p + 4, (uint32_t)out.size);
    u32(out.p + 8, (uint32_t)n);
    u32(out.p + 12, (uint32_t)(zero - unit.base));
    unit.first = NULL;
    *bytes = out.size;
    return out.p;
}

int fragment_replay(const unsigned char *p, size_t bytes) {
    if (unit.first || !p || bytes < UNIT_HEADER || memcmp(p, "CLF1", 4)
        || read32(p + 4) != bytes) return 0;
    size_t n = read32(p + 8), space = read32(p + 12);
    if (!n || n > bytes - UNIT_HEADER || n > INT32_MAX - code.size
        || space % 8 || (uint64_t)space + zero > UINT64_C(2147483648)) return 0;
    size_t start = code.size, base = zero;
    /* Validate the entire record before appending any bytes or symbols. */
    for (int apply = 0; apply < 2; ++apply) {
        if (apply) {
            append(&code, p + UNIT_HEADER, n);
            zero += space;
        }
        size_t i = UNIT_HEADER + n, previous = 0;
        while (i < bytes) {
            if (bytes - i < 5) return 0;
            size_t pos = read32(p + i);
            unsigned tag = p[i + 4];
            i += 5;
            if (pos < previous || pos > n || n - pos < 4
                || read32(p + UNIT_HEADER + pos)) return 0;
            previous = pos + 4;
            if (tag == REF_LOCAL) {
                if (bytes - i < 4) return 0;
                size_t off = read32(p + i);
                if (off % 8 || off >= space) return 0;
                if (apply) reference(start + pos, define(fresh(), BSS, base + off));
                i += 4;
            } else {
                const unsigned char *end = memchr(p + i, 0, bytes - i);
                if (!end) return 0;
                const char *s = (const char *)(p + i);
                if (tag == REF_NAME) {
                    if (!*s || (*s == '@' && (!win || strncmp(s, "@api:", 5)))) return 0;
                } else if (tag != REF_TEXT || end - (p + i) > 4096) return 0;
                if (apply) reference(start + pos, symbol(tag == REF_TEXT ? literal(s) : s));
                i = (size_t)(end - p) + 1;
            }
        }
    }
    return 1;
}
