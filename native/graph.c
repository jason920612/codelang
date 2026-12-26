/* Select only dependencies named in the graph returned by clc. Recursive
   procedures have stack frames. Checked calls must admit a static order. */
#include "graph.h"
#include <limits.h>

static Unit *names[4096], *intents[4096];
static const struct { const char *name; size_t arity; } builtins[] = {
    {"arg",1},{"nargs",0},{"len",1},{"byte",2},{"part",3},{"number",1},
    {"put",1},{"num",1},{"read",1},{"capture",0},{"finish",0},{"warn",1},
    {"warnNum",1},{"failAt",3},{"quote",1},{"decode",1},{"matchFile",1},
    {"cacheOpen",1},{"cacheGet",3},{"cachePut",4},{"cacheCommit",0}
};

size_t extent(Node *value) {
    int64_t n = number(value);
    if (n <= 0 || n > INT32_MAX / 8) fail("invalid array extent");
    return (size_t)n;
}

static Unit **find(Unit **table, const char *key) {
    unsigned h = 0;
    for (const unsigned char *s = (const unsigned char *)key; *s; ++s) h = h * 31 + *s;
    for (unsigned i = 0; i < 4096; ++i) {
        Unit **p = table + ((h+i) & 4095);
        if (!*p || SAME(table == names ? (*p)->name : str(get((*p)->row,"intent")),key)) return p;
    }
    fail("symbol table full");
}

Unit *lookup(const char *name) {
    Unit *u = *find(names,name);
    if (!u) fail("unknown entry or dependency %s",name);
    return u;
}

Unit *dependency(Unit *caller, size_t index) {
    const char *key = str(at(get(caller->row,"uses"),index));
    if (caller->kind == PROCEDURE) return lookup(key);
    Unit *callee = *find(intents,key);
    if (!callee) fail("missing contract %s",key);
    return callee;
}

static Unit *install(const char *name, enum Kind kind, Node *row) {
    Unit **cell = find(names,name);
    if (*cell) fail("duplicate definition %s",name);
    Unit *u = *cell = alloc(sizeof *u);
    u->name = name;
    u->row = row;
    u->kind = kind;
    const char *prefix[] = {"fn:", "proc:", "buffer:", "rt_"};
    u->label = format("%s%s",prefix[kind],name);
    if (kind == CHECKED || kind == PROCEDURE) {
        u->params = get(row,kind == CHECKED ? "inputs" : "args");
        if (!is_array(u->params) || u->params->n > MAX_ARGS || !is_array(get(row,"uses")))
            fail("invalid interface for %s",name);
    }
    return u;
}

static void register_graph(Node *graph, int procedures) {
    int64_t version = number(get(graph,"version"));
    Node *functions = get(graph,"functions");
    if (!is_array(functions) || functions->n > MAX_UNITS) fail("bad function table");
    if (!procedures && (version != 1 || get(graph,"procedures") || get(graph,"buffers")))
        fail("AMD64 requires a verified program without raw procedures or buffers");
    EACH(i,functions) {
        Node *row = at(functions,i);
        if (!is_false(get(row,"unverified"))) fail("cannot compile unverified functions");
        Unit *u = install(str(get(row,"fn")),CHECKED,row);
        Unit **intent = find(intents,str(get(row,"intent")));
        if (*intent) fail("duplicate contract");
        *intent = u;
    }
    if (!procedures) return;
    Node *raw = get(graph,"procedures"), *buffers = get(graph,"buffers");
    if (version != 2 || !is_array(raw) || !is_array(buffers) ||
        functions->n + raw->n > MAX_UNITS || buffers->n > MAX_UNITS) fail("expected a v2 procedure graph");
    EACH(i,raw) {
        Node *row = at(raw,i);
        if (!is_true(get(row,"unverified"))) fail("missing procedure exemption");
        install(str(get(row,"proc")),PROCEDURE,row);
    }
    EACH(i,buffers) {
        Node *row = at(buffers,i);
        install(str(at(row,0)),BUFFER,row)->width = extent(at(row,1));
    }
    for (size_t i = 0; i < sizeof builtins / sizeof *builtins; ++i)
        install(builtins[i].name,BUILTIN,NULL)->width = builtins[i].arity;
}

/* The graph contains at most 65535 edge slots. Each visited vertex adds
   its edges once. Preserve insertion order within each dependency layer. */
enum { WORK = 65536 + MAX_UNITS };
static Unit *todo[WORK];
static size_t top;
static void enqueue(Unit *u) {
    if (top == WORK) fail("too many dependencies");
    todo[top++] = u;
}

static void insert(Unit **order, size_t *used, Unit *u) {
    if (!u->inserted) {
        order[(*used)++] = u;
        u->inserted = 1;
    }
}

Plan *schedule(Node *graph, const char *entry, int procedures) {
    register_graph(graph,procedures);
    Plan *p = alloc(sizeof *p);
    p->entry = lookup(entry);
    Unit *procs[MAX_UNITS], *roots[MAX_UNITS], *order[MAX_UNITS];
    size_t nproc = 0, nroot = 0, n = 0;
    if (procedures) {
        if (p->entry->kind != PROCEDURE || p->entry->params->n)
            fail("expected a procedure entry without parameters");
        enqueue(p->entry);
        while (top) {
            Unit *u = todo[--top];
            if (u->visited) continue;
            procs[nproc++] = u;
            u->visited = 1;
            Node *edges = get(u->row,"uses");
            EACH(i,edges) {
                Unit *v = dependency(u,i);
                if (v->kind == PROCEDURE) enqueue(v);
                else if (v->kind == CHECKED && !v->direct) {
                    roots[nroot++] = v;
                    v->direct = 1;
                } else if (v->kind == BUFFER && !v->visited) {
                    p->buffers[p->storage++] = v;
                    v->visited = 1;
                }
            }
        }
    } else roots[nroot++] = p->entry;
    for (size_t i = 0; i < nroot; ++i) enqueue(roots[i]);
    while (top) {
        Unit *u = todo[--top];
        if (u->visited) continue;
        u->visited = 1;
        insert(order,&n,u);
        Node *edges = get(u->row,"uses");
        EACH(i,edges) {
            Unit *v = dependency(u,i);
            enqueue(v);
            insert(order,&n,v);
            Edge *e = alloc(sizeof *e);
            e->caller = u;
            if (v->last) v->last->next = e;
            else v->first = e;
            v->last = e;
            ++u->pending;
        }
    }
    for (size_t i = 0; i < n; ++i)
        if (!order[i]->pending) p->definitions[p->checked++] = order[i];
    for (size_t i = 0; i < p->checked; ++i)
        for (Edge *e = p->definitions[i]->first; e; e = e->next)
            if (!--e->caller->pending) p->definitions[p->checked++] = e->caller;
    if (p->checked != n) fail("cyclic checked definitions");
    p->count = n + nproc;
    memcpy(p->definitions+n,procs,nproc*sizeof *procs);
    return p;
}
