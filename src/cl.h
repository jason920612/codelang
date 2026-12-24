#ifndef CL_H
#define CL_H
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MAX_FN=64, MAX_ARGS=8, MAX_VARS=32, MAX_EXPR=8192,
       MAX_DEPTH=64, MAX_STEPS=1000000 };
typedef struct { const char *name; int line; } Id;
typedef struct Ref { Id id; struct Ref *next; bool used; } Ref;
typedef struct { int32_t lo, hi; } Range;
typedef struct { Id id; Range domain; } Param;
typedef struct Intent {
    Id id;
    Param params[MAX_ARGS];
    int argc;
    Range output;
    Ref *uses;
    struct Expr *pre, *post;
    struct Fn *impl;
} Intent;

enum { NUM=256, VAR, CALL, EQ, NE, LE, GE, AND, OR, NEG, SELECT };
typedef struct Expr {
    int op, line, depth;
    int32_t value;
    Id id;
    int slot, count;
    struct Fn *callee;
    struct Expr *child[MAX_ARGS];
} Expr;
typedef struct {
    Id id;
    Ref *deps;
    Expr *expr;
    int state;
} Node;
typedef struct Fn {
    Id id, contract;
    Intent *spec;
    bool unverified;
    Node nodes[MAX_VARS];
    int count, order[MAX_VARS], ordered, state;
    Id split;
    int32_t cut;
    int paths;
} Fn;

extern Fn funcs[MAX_FN], *schedule[MAX_FN];
extern Intent intents[MAX_FN];
extern int nfunc, nintent;
extern const char *path;
_Noreturn void fail(int line, const char *code, const char *fmt, ...);
static inline bool same(const char *a, const char *b) { return strcmp(a,b)==0; }
void parse(FILE *file);
void parse_text(const char *data,size_t n);
void resolve(void);
void verify(void);
int32_t lookup(Fn *fn, int32_t *args, int line);
void graph(void);
void print_source(void);
void emit_c(Fn *entry);
const char *operator_name(int op);
#endif
