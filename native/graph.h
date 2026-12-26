#ifndef CL_GRAPH_H
#define CL_GRAPH_H

#include "common.h"
#include <string.h>

#define SAME(a,b) (strcmp((a),(b)) == 0)
#define EACH(i,seq) for (size_t i = 0; i < (seq)->n; ++i)

enum { MAX_UNITS = 1024, MAX_ARGS = 8, MAX_LOCALS = 64 };

typedef struct Unit Unit;
typedef struct Edge Edge;
struct Edge {
    Unit *caller;
    Edge *next;
};

enum Kind { CHECKED, PROCEDURE, BUFFER, BUILTIN };
struct Unit {
    const char *name, *label;
    Node *row, *params;
    enum Kind kind;
    size_t width; /* buffer length, or builtin arity */
    int direct, visited, inserted;
    size_t pending;
    Edge *first, *last;
};

typedef struct {
    Unit *definitions[MAX_UNITS], *buffers[MAX_UNITS];
    size_t checked, count, storage;
    Unit *entry;
} Plan;

Plan *schedule(Node *graph, const char *entry, int procedures);
Unit *lookup(const char *name);
Unit *dependency(Unit *caller, size_t index);
size_t extent(Node *value);

#endif
