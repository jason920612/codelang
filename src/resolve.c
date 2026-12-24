#include "cl.h"

Fn *schedule[MAX_FN];
static int scheduled;
static Fn *find_fn(const char *name) {
    for (int i=0;i<nfunc;i++) if (same(name,funcs[i].id.name)) return &funcs[i];
    return NULL;
}
static void require_edge(Ref *list, Id id, const char *owner) {
    for (Ref *r=list;r;r=r->next) if (same(id.name,r->id.name)) {
        r->used=true;
        return;
    }
    fail(id.line,"missing-dependency","%s needs '%s'",owner,id.name);
}
static void exact(Ref *list, const char *owner) {
    for (Ref *r=list;r;r=r->next) if (!r->used)
        fail(r->id.line,"unused-dependency","%s does not use '%s'",owner,r->id.name);
}
static const char *slot_name(Fn *f, int i) {
    int a=f->spec->argc;
    return i<a ? f->spec->params[i].id.name : f->nodes[i-a].id.name;
}
static void visit(Fn *, int);
static void order_fn(Fn *);

// Contracts can mention only inputs and (in ensures) result. Calls in bodies
// must satisfy both the local dependency list and the parent intent's uses.
enum Mode { PRE, POST, BODY };
static bool saw_result;
static bool bind_expr(Fn *f, Node *node, Expr *e, enum Mode mode) {
    Intent *s=f->spec;
    bool types[MAX_ARGS];
    for (int i=0;i<e->count;i++) types[i]=bind_expr(f,node,e->child[i],mode);
    if (e->op==NUM) return false;
    if (e->op==VAR) {
        if (mode==POST && same(e->id.name,"result")) {
            saw_result=true;
            e->slot=s->argc+f->count-1;
            return false;
        }
        int limit=s->argc+(mode==BODY ? f->count-1 : 0);
        for (int i=0;i<limit;i++) if (same(slot_name(f,i),e->id.name)) {
            e->slot=i;
            if (node) {
                require_edge(node->deps,e->id,node->id.name);
                if (i>=s->argc) visit(f,i-s->argc);
            }
            return false;
        }
        fail(e->line,"unknown-value","%s",e->id.name);
    }
    if (e->op==CALL) {
        if (!node) fail(e->line,"contract","calls are forbidden in contracts");
        Fn *g=find_fn(e->id.name);
        if (!g) fail(e->line,"unknown-function","%s",e->id.name);
        require_edge(node->deps,e->id,node->id.name);
        require_edge(s->uses,(Id){g->spec->id.name,e->line},s->id.name);
        if (e->count!=g->spec->argc) fail(e->line,"arity","%s",g->id.name);
        for (int i=0;i<e->count;i++) if (types[i]) fail(e->line,"type","expected integer argument");
        e->callee=g;
        return false;
    }
    if (e->op==SELECT) {
        if (!types[0] || types[1]!=types[2])
            fail(e->line,"type","?: expects a boolean guard and matching branches");
        return types[1];
    }
    bool logical=e->op==AND || e->op==OR || e->op=='!';
    for (int i=0;i<e->count;i++) if (types[i]!=logical)
        fail(e->line,"type","invalid operand of %s",operator_name(e->op));
    return logical || e->op==EQ || e->op==NE || e->op=='<' || e->op=='>' || e->op==LE || e->op==GE;
}
static void visit(Fn *f, int i) {
    Node *n=&f->nodes[i];
    if (n->state==2) return;
    if (n->state==1) fail(n->id.line,"cycle","%s.%s",f->id.name,n->id.name);
    n->state=1;
    if (bind_expr(f,n,n->expr,BODY)) fail(n->id.line,"type","%s must produce an integer",n->id.name);
    exact(n->deps,n->id.name);
    n->state=2;
    f->order[f->ordered++]=i;
}
static void order_fn(Fn *f) {
    if (f->state==2) return;
    if (f->state==1) fail(f->id.line,"cycle","recursive intent %s",f->spec->id.name);
    f->state=1;
    for (Ref *r=f->spec->uses;r;r=r->next)
        for (int i=0;i<nfunc;i++) if (same(r->id.name,funcs[i].spec->id.name)) order_fn(&funcs[i]);
    schedule[scheduled++]=f;
    f->state=2;
}
void resolve(void) {
    for (int i=0;i<nintent;i++) for (int j=0;j<i;j++)
        if (same(intents[i].id.name,intents[j].id.name))
            fail(intents[i].id.line,"duplicate","intent %s",intents[i].id.name);
    for (int i=0;i<nfunc;i++) {
        Fn *f=&funcs[i];
        if (find_fn(f->id.name)!=f) fail(f->id.line,"duplicate","fn %s",f->id.name);
        for (int j=0;j<nintent;j++) if (same(f->contract.name,intents[j].id.name)) f->spec=&intents[j];
        if (!f->spec) fail(f->contract.line,"unknown-intent","%s",f->contract.name);
        if (f->spec->impl) fail(f->id.line,"duplicate","implementation of %s",f->contract.name);
        f->spec->impl=f;
    }
    for (int i=0;i<nintent;i++) if (!intents[i].impl)
        fail(intents[i].id.line,"missing-implementation","%s",intents[i].id.name);
    for (int i=0;i<nfunc;i++) {
        Fn *f=&funcs[i];
        Intent *s=f->spec;
        for (int k=0;k<s->argc+f->count-1;k++) {
            const char *name=slot_name(f,k);
            if (same(name,"result") || find_fn(name)) fail(f->id.line,"reserved","%s",name);
            for (int j=0;j<k;j++) if (same(name,slot_name(f,j))) fail(f->id.line,"duplicate","%s",name);
        }
        if (s->pre && !bind_expr(f,NULL,s->pre,PRE)) fail(s->pre->line,"type","requires must be boolean");
        saw_result=false;
        if (!bind_expr(f,NULL,s->post,POST) || !saw_result)
            fail(s->post->line,"contract","ensures must be boolean and mention result");
        visit(f,f->count-1);
        for (int j=0;j<f->count;j++) if (!f->nodes[j].state)
            fail(f->nodes[j].id.line,"dead-node","%s",f->nodes[j].id.name);
        exact(s->uses,s->id.name);
    }
    for (int i=0;i<nfunc;i++) order_fn(&funcs[i]);
}
