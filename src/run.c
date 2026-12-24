#include "cl.h"

// Only the run command evaluates concrete arguments.
static size_t steps;
static int32_t eval(Expr *e, int32_t *slots);
int32_t lookup(Fn *fn, int32_t *args, int line) {
    int32_t slots[MAX_ARGS+MAX_VARS];
    int a=fn->spec->argc;
    for (int i=0;i<a;i++) {
        Param p=fn->spec->params[i];
        if (args[i]<p.domain.lo || args[i]>p.domain.hi)
            fail(line,"argument-range","%s.%s=%ld outside %ld..%ld",fn->id.name,p.id.name,
                 (long)args[i],(long)p.domain.lo,(long)p.domain.hi);
        slots[i]=args[i];
    }
    if (fn->spec->pre && !eval(fn->spec->pre,slots))
        fail(line,"precondition","call violates %s.requires",fn->contract.name);
    for (int j=0;j<fn->ordered;j++) {
        int i=fn->order[j];
        slots[a+i]=eval(fn->nodes[i].expr,slots);
    }
    return slots[a+fn->count-1];
}

static int32_t eval(Expr *e, int32_t *slots) {
    if (++steps>MAX_STEPS) fail(e->line,"budget","runtime exceeded %d expression steps",MAX_STEPS);
    if (e->op==NUM) return e->value;
    if (e->op==VAR) return slots[e->slot];
    if (e->op==CALL) {
        int32_t args[MAX_ARGS]={0};
        for (int i=0;i<e->count;i++) args[i]=eval(e->child[i],slots);
        return lookup(e->callee,args,e->line);
    }
    int64_t x=eval(e->child[0],slots), y=0, z=0;
    if (e->op==SELECT) return eval(e->child[x?1:2],slots);
    if (e->op==AND && !x) return 0;
    if (e->op==OR && x) return 1;
    if (e->count==2) y=eval(e->child[1],slots);
    if (e->op=='/' || e->op=='%') {
        if (!y) { fail(e->line,"division-by-zero","i32"); }
        if (x==INT32_MIN && y==-1) { fail(e->line,"overflow","i32 division"); }
    }
    switch (e->op) {
    case NEG: z=-x; break;
    case '!': return !x;
    case '+': z=x+y; break;
    case '-': z=x-y; break;
    case '*': z=x*y; break;
    case '/': z=x/y; break;
    case '%': z=x%y; break;
    case '<': return x<y;
    case '>': return x>y;
    case LE: return x<=y;
    case GE: return x>=y;
    case EQ: return x==y;
    case NE: return x!=y;
    case OR: case AND: return (int32_t)y;
    default: fail(e->line,"internal","bad opcode");
    }
    if (z<INT32_MIN || z>INT32_MAX) { fail(e->line,"overflow","i32 %s",operator_name(e->op)); }
    return (int32_t)z;
}
