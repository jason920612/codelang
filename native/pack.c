#include "pack.h"
#include "host.h"
#include <stdio.h>

/* The pack contains no proofs. A digest detects accidental corruption in
   a trusted local build directory. The bootstrap never reads a pack. */
enum { LIMIT = 8 * 1024 * 1024, HASH = 64, HEADER = 8 + 4*HASH, ROW = HASH + 5 };
static const char magic[] = "CLPACKC1";

static const char *hash_text(const char *s) { return digest(s,strlen(s)); }
static const char *hash_node(Node *v) { return v ? digest(v->start,v->len) : "-"; }

static const char *signature(Unit *u) {
    if (u->kind == CHECKED)
        return hash_text(format("%s/%s/%s",u->label,hash_node(u->params),hash_node(get(u->row,"output"))));
    return hash_text(format("%s/%zu",u->label,u->kind == PROCEDURE ? u->params->n : u->width));
}

/* The caller embeds the callee's argument layout and result representation,
   never its body. Recheck contracts separately and relink the boundary when
   a precondition changes, even if every machine code fragment is reusable. */
static const char *keys(Plan *p, Fragment *parts) {
    char *recipe = alloc(HASH * (p->count + p->storage + 1));
    size_t used = 0;
    memcpy(recipe,hash_text(p->entry->label),HASH);
    used += HASH;
    for (size_t i = 0; i < p->storage; ++i) {
        memcpy(recipe+used,signature(p->buffers[i]),HASH);
        used += HASH;
    }
    for (size_t i = 0; i < p->count; ++i) {
        Unit *u = p->definitions[i];
        Node *r = u->row, *edges = get(r,"uses");
        char *deps = alloc(HASH * edges->n);
        EACH(j,edges) memcpy(deps+j*HASH,signature(dependency(u,j)),HASH);
        parts[i].key = hash_text(format("%s/%s/%s/%s/%s/%s",signature(u),hash_node(u->params),
            hash_node(get(r,"arithmetic")),hash_node(get(r,"nodes")),
            hash_node(get(r,"body")),digest(deps,HASH*edges->n)));
        const char *item = parts[i].key;
        if (u->direct || u == p->entry)
            item = hash_text(format("%s/%s/%s",item,hash_node(get(r,"requires")),hash_node(get(r,"updates"))));
        memcpy(recipe+used,item,HASH);
        used += HASH;
    }
    return digest(recipe,used);
}

static uint32_t size_field(const unsigned char *p) {
    return p[0] | (uint32_t)p[1]<<8 | (uint32_t)p[2]<<16 | (uint32_t)p[3]<<24;
}

static void restore(const unsigned char *data, size_t length, Fragment *parts, size_t n) {
    size_t count = 0;
    for (size_t i = HEADER; i < length;) {
        if (length-i < ROW || ++count > MAX_UNITS || data[i+HASH] > 31) return;
        uint32_t size = size_field(data+i+HASH+1);
        if (!size || size > length-i-ROW) return;
        i += ROW + size;
    }
    for (size_t i = HEADER; i < length;) {
        uint32_t size = size_field(data+i+HASH+1);
        for (size_t j = 0; j < n; ++j) {
            if (memcmp(data+i,parts[j].key,HASH)) continue;
            parts[j].helpers = data[i+HASH];
            parts[j].data = data+i+ROW;
            parts[j].size = size;
            break;
        }
        i += ROW + size;
    }
}

static const char *save(const char *file, const char *stamp, const char *recipe,
                        const char *image, const unsigned char *old, size_t previous,
                        Fragment *parts, size_t n) {
    size_t length = HEADER;
    for (size_t i = 0; i < n; ++i) {
        if (length > LIMIT-ROW || parts[i].size > LIMIT-length-ROW) return NULL;
        length += ROW + parts[i].size;
    }
    unsigned char *data = alloc(length);
    memcpy(data,magic,8);
    memcpy(data+8+HASH,stamp,HASH);
    memcpy(data+8+2*HASH,recipe,HASH);
    memcpy(data+8+3*HASH,image,HASH);
    size_t next = HEADER;
    for (size_t i = 0; i < n; ++i) {
        Fragment *f = &parts[i];
        memcpy(data+next,f->key,HASH);
        data[next+HASH] = (unsigned char)f->helpers;
        for (int j = 0; j < 4; ++j) data[next+HASH+1+j] = (unsigned char)(f->size>>(8*j));
        memcpy(data+next+ROW,f->data,f->size);
        next += ROW + f->size;
    }
    memcpy(data+8,digest(data+8+HASH,length-8-HASH),HASH);
    if (previous == length && !memcmp(data,old,length)) return NULL;
    return stage_file(file,data,length,0);
}

void build_image(Plan *p, int windows, const char *output, const char *stamp,
                 const char *expected, int clean) {
    const char *file = format("%s.clpack",output);
    Fragment *parts = alloc(p->count * sizeof *parts);
    const char *recipe = keys(p,parts);
    size_t previous = 0, bytes = 0;
    const unsigned char *pack = clean ? NULL : (const unsigned char *)read_file(file,LIMIT,&previous);
    const char *existing = executable(output) ? read_file(output,64*1024*1024,&bytes) : NULL;
    const char *prior = existing ? digest(existing,bytes) : NULL;
    int link = 1, replace = 0;
    size_t hits = 0;
    if (pack && previous > HEADER && !memcmp(pack,magic,8) &&
        !memcmp(pack+8+HASH,stamp,HASH) &&
        !memcmp(pack+8,digest(pack+8+HASH,previous-8-HASH),HASH)) {
        if (prior && (!expected || SAME(expected,prior)) &&
            !memcmp(pack+8+2*HASH,recipe,HASH) && !memcmp(pack+8+3*HASH,prior,HASH)) {
            hits = p->count;
            link = 0;
        } else restore(pack,previous,parts,p->count);
    }
    if (link) {
        unsigned char *image = lower(p,windows,parts,&bytes);
        const char *hash = digest(image,bytes);
        if (expected && !SAME(expected,hash)) fail("compiler image differs from reviewed output");
        for (size_t i = 0; i < p->count; ++i) hits += parts[i].reused != 0;
        replace = !prior || !SAME(prior,hash);
        make_parents(output);
        const char *exe = replace ? stage_file(output,image,bytes,1) : NULL;
        const char *next = save(file,stamp,recipe,hash,pack,previous,parts,p->count);
        if (exe) publish_file(exe,output);
        if (next) publish_file(next,file);
    }
    fprintf(stderr,"native target=%s-amd64 compiled=%zu reused=%zu linked=%d bytes=%zu %s\n",
            windows ? "windows" : "linux",p->count-hits,hits,link,bytes,replace ? "written" : "unchanged");
}
