#include "cl.h"

// A linear value is base + sum(delta[i]*t[i]), where t[i] is the
// normalized position in input i's interval. All coefficients are exact
// integers. Interval-only values never participate in algebraic cancellation.
typedef struct {
    int64_t base, delta[MAX_ARGS], lo, hi;
    bool opaque;
} Value;
typedef struct { Value expr; int sign, last; } Fact;
enum { MAX_FACTS=32, MAX_PATHS=1024 };
static Fact facts[MAX_FACTS];
static int depth, replay, steps;
static Fn *root;
static Range box[MAX_ARGS];
static bool origin, admitted, nonempty;
static const int64_t limit=INT64_C(1)<<54;

static int64_t min64(int64_t a,int64_t b) { return a<b?a:b; }
static int64_t max64(int64_t a,int64_t b) { return a>b?a:b; }
static int sign64(int64_t x) { return (x>0)-(x<0); }
static Value constant(int64_t x) { return (Value){.base=x,.lo=x,.hi=x}; }
static Value interval(int64_t lo,int64_t hi) {
    return (Value){.base=lo,.lo=lo,.hi=hi,.opaque=lo!=hi};
}
static void narrow(Value *a,int64_t lo,int64_t hi) {
    a->lo=max64(a->lo,lo);
    a->hi=min64(a->hi,hi);
}
static void bound(int64_t x,int line) {
    if (x < -limit || x > limit) fail(line,"proof-required","coefficient limit");
}
static bool parallel(Value *a,Value *b,int k) {
    for (int i=0;i<MAX_ARGS;i++) if (a->delta[i]!=k*b->delta[i]) return false;
    return true;
}
static Value refine(Value a,int line) {
    if (a.opaque) return a;
    bound(a.base,line);
    int64_t lo=a.base, hi=a.base;
    for (int i=0;i<MAX_ARGS;i++) {
        bound(a.delta[i],line);
        lo+=min64(0,a.delta[i]);
        hi+=max64(0,a.delta[i]);
    }
    narrow(&a,lo,hi);
    for (int j=0;j<depth;j++) {
        Value *b=&facts[j].expr;
        int k=parallel(&a,b,1)?1:parallel(&a,b,-1)?-1:0;
        if (!k) continue;
        int64_t shift=a.base-k*b->base;
        int sign=k*facts[j].sign;
        if (sign<0) a.hi=min64(a.hi,shift-1);
        else if (sign>0) a.lo=max64(a.lo,shift+1);
        else narrow(&a,shift,shift);
    }
    return a;
}
static Value add(Value a,Value b,int k,int line) {
    Value c={.base=a.base+k*b.base,.opaque=a.opaque||b.opaque,
             .lo=a.lo+(k>0?b.lo:-b.hi),.hi=a.hi+(k>0?b.hi:-b.lo)};
    if (c.opaque) return interval(c.lo,c.hi);
    for (int i=0;i<MAX_ARGS;i++) c.delta[i]=a.delta[i]+k*b.delta[i];
    return refine(c,line);
}
static int64_t scale(int64_t a,int64_t b,int line) {
    // b is a checked i32. Guard the multiplication before performing it.
    if (b && (a>limit/llabs(b) || a< -limit/llabs(b)))
        fail(line,"proof-required","coefficient limit");
    return a*b;
}
static Value multiply(Value a,Value b,int line) {
    if (a.lo==a.hi) { Value tmp=a; a=b; b=tmp; }
    if (b.lo==b.hi && !a.opaque) {
        int64_t k=b.lo, l=a.lo*k, h=a.hi*k;
        a.base=scale(a.base,k,line);
        for (int i=0;i<MAX_ARGS;i++) a.delta[i]=scale(a.delta[i],k,line);
        a.lo=min64(l,h); a.hi=max64(l,h);
        return refine(a,line);
    }
    int64_t x=a.lo*b.lo,y=a.lo*b.hi,z=a.hi*b.lo,w=a.hi*b.hi;
    return interval(min64(min64(x,y),min64(z,w)),max64(max64(x,y),max64(z,w)));
}
static Value checked(Value a,int line) {
    if (a.lo>a.hi) fail(line,"proof-required","inconsistent path constraints");
    if (a.lo<INT32_MIN || a.hi>INT32_MAX)
        fail(line,"overflow","cannot prove intermediate i32 range in %s",root->id.name);
    return a;
}

// Trichotomy partitions a comparison into at most three symbolic cases.
// Only uncertain tests are split. Facts are replayed in depth-first order.
static int compare(Value d,int op,int line) {
    if (d.lo>d.hi) fail(line,"proof-required","inconsistent comparison");
    switch (op) {
    case '<': if (d.hi<0 || d.lo>=0) return d.hi<0; break;
    case '>': if (d.lo>0 || d.hi<=0) return d.lo>0; break;
    case LE: if (d.hi<=0 || d.lo>0) return d.hi<=0; break;
    case GE: if (d.lo>=0 || d.hi<0) return d.lo>=0; break;
    default:
        if (d.lo>0 || d.hi<0 || d.lo==d.hi)
            return (op==EQ)==(d.lo==0 && d.hi==0);
    }
    if (d.opaque) fail(line,"proof-required","interval too wide in %s; supply a split or stronger contract",root->id.name);
    if (depth==MAX_FACTS) fail(line,"budget","too many independent conditions");
    // Only the prefix's choices survive a replay. Rebuild each affine
    // expression from scratch before adding it to the active premises.
    int sign=depth<replay ? facts[depth].sign : sign64(d.lo);
    if (sign<sign64(d.lo) || sign>sign64(d.hi))
        fail(line,"proof-required","inconsistent replay");
    facts[depth]=(Fact){d,sign,sign64(d.hi)};
    depth++;
    origin=origin && sign64(d.base)==sign;
    switch (op) {
    case '<': return sign<0;
    case '>': return sign>0;
    case LE: return sign<=0;
    case GE: return sign>=0;
    case EQ: return sign==0;
    default: return sign!=0;
    }
}
static bool advance(void) {
    while (depth) {
        Fact *f=&facts[depth-1];
        if (f->sign<f->last) { f->sign++; return true; }
        depth--;
    }
    return false;
}
static Value expr(Expr *,Value *);
static bool mentions(Expr *e,int slot) {
    if (e->op==VAR && e->slot==slot) return true;
    for (int i=0;i<e->count;i++) if (mentions(e->child[i],slot)) return true;
    return false;
}
static Value call(Expr *e,Value *env) {
    Fn *f=e->callee;
    Intent *s=f->spec;
    Value args[MAX_ARGS];
    for (int i=0;i<s->argc;i++) {
        args[i]=expr(e->child[i],env);
        Range r=s->params[i].domain;
        if (args[i].lo<r.lo || args[i].hi>r.hi)
            fail(e->line,"argument-range","cannot prove %s.%s",f->id.name,s->params[i].id.name);
    }
    if (s->pre && !expr(s->pre,args).lo)
        fail(e->line,"precondition","cannot prove %s.requires",s->id.name);
    // Reuse only checked public equalities. Never inline the callee body,
    // and never take an exempt postcondition as a theorem.
    Value out=interval(s->output.lo,s->output.hi);
    int slot=s->argc+f->count-1;
    if (!f->unverified && s->post->op==EQ) {
        for (int i=0;i<2;i++) {
            Expr *lhs=s->post->child[i], *rhs=s->post->child[1-i];
            if (lhs->op==VAR && lhs->slot==slot && !mentions(rhs,slot)) {
                out=expr(rhs,args);
                narrow(&out,s->output.lo,s->output.hi);
                break;
            }
        }
    }
    return checked(out,e->line);
}
static Value expr(Expr *e,Value *env) {
    if (++steps>MAX_STEPS) fail(e->line,"budget","symbolic step limit");
    int op=e->op;
    if (op==NUM) return constant(e->value);
    if (op==VAR) return checked(refine(env[e->slot],e->line),e->line);
    if (op==CALL) return call(e,env);
    Value x=expr(e->child[0],env);
    if (op==SELECT) return expr(e->child[x.lo?1:2],env);
    if (op==AND || op==OR)
        return (op==AND ? x.lo : !x.lo) ? expr(e->child[1],env) : x;
    if (op=='!') return constant(!x.lo);
    if (op==NEG) return checked(add(constant(0),x,-1,e->line),e->line);
    Value y=expr(e->child[1],env);
    if (op=='+' || op=='-') return checked(add(x,y,op=='+'?1:-1,e->line),e->line);
    if (op=='*') return checked(multiply(x,y,e->line),e->line);
    if (op=='/' || op=='%') {
        if (y.lo<=0 && y.hi>=0) fail(e->line,"division-by-zero","cannot prove nonzero divisor");
        if (x.lo==INT32_MIN && y.lo<=-1 && y.hi>=-1) fail(e->line,"overflow","i32 division");
        if (x.lo==x.hi && y.lo==y.hi) return constant(op=='/'?x.lo/y.lo:x.lo%y.lo);
        if (op=='%') {
            int64_t m=max64(llabs(y.lo),llabs(y.hi))-1;
            return interval(x.lo<0?-m:0,x.hi>0?m:0);
        }
        if (y.lo==1 && y.hi==1) return x;
        // (v*v)/v == v only after both multiply and divide were checked.
        Expr *mul=e->child[0], *v=e->child[1];
        if (mul->op=='*' && v->op==VAR && mul->child[0]->op==VAR && mul->child[1]->op==VAR &&
            mul->child[0]->slot==v->slot && mul->child[1]->slot==v->slot) return y;
        int64_t a=x.lo/y.lo,b=x.lo/y.hi,c=x.hi/y.lo,d=x.hi/y.hi;
        return interval(min64(min64(a,b),min64(c,d)),max64(max64(a,b),max64(c,d)));
    }
    return constant(compare(add(x,y,-1,e->line),op,e->line));
}
// Definitional equality within one function. Expressions on the right of
// an ensures clause cannot call other functions or read local variables.
// The return expression has already passed all safety checks on this path.
static bool identical(Expr *a,Expr *b) {
    if (a->op!=b->op || a->count!=b->count || a->op==CALL) return false;
    if (a->op==NUM) return a->value==b->value;
    if (a->op==VAR) return a->slot==b->slot;
    for (int i=0;i<a->count;i++) if (!identical(a->child[i],b->child[i])) return false;
    return true;
}
static bool definition(Fn *f) {
    Expr *post=f->spec->post;
    if (post->op!=EQ) return false;
    for (int i=0;i<2;i++) {
        Expr *lhs=post->child[i];
        if (lhs->op==VAR && lhs->slot==f->spec->argc+f->count-1 &&
            identical(f->nodes[f->count-1].expr,post->child[1-i])) return true;
    }
    return false;
}

// Construct one integer witness for the entry conditions on this path.
// All comparisons stored in facts are affine. Each delta describes a full
// input width, so a single integer step has slope delta / width. Even over
// a whole width its contribution is bounded by the checked coefficient.
static bool entry_witness(const Value *env,int argc,int line) {
    int64_t lo[MAX_ARGS], hi[MAX_ARGS], offset[MAX_ARGS];
    steps+=3*depth*argc;
    if (steps>MAX_STEPS) fail(line,"budget","symbolic step limit");
    for (int i=0;i<argc;i++) {
        Value a=refine(env[i],line);
        if (a.lo>a.hi) return false;
        lo[i]=a.lo-env[i].base;
        hi[i]=a.hi-env[i].base;
        offset[i]=lo[i];
    }
    // An adjustment can invalidate a previous equation. The final pass
    // checks every sign against a single fixed candidate, without moving it.
    for (int pass=0;pass<2;pass++) {
        for (int j=0;j<depth;j++) {
            const Value *a=&facts[j].expr;
            int64_t value=a->base, slope[MAX_ARGS]={0};
            for (int i=0;i<argc;i++) {
                if (!a->delta[i]) continue;
                int64_t width=env[i].delta[i];
                if (!width || a->delta[i]%width) return false;
                slope[i]=a->delta[i]/width;
                value+=slope[i]*offset[i];
            }
            int target=facts[j].sign;
            if (sign64(value)==target) continue;
            if (pass) return false;
            for (int i=0;i<argc && sign64(value)!=target;i++) {
                if (!slope[i]) continue;
                int64_t gap=target-value, move=gap/slope[i];
                // Strict signs must cross zero. For equality, leave any
                // remainder available to a subsequent coordinate.
                if (target && gap%slope[i]) move+=sign64(gap)*sign64(slope[i]);
                int64_t next=max64(lo[i],min64(hi[i],offset[i]+move));
                value+=(next-offset[i])*slope[i];
                offset[i]=next;
            }
        }
    }
    return true;
}

static void check_box(Fn *f) {
    Intent *s=f->spec;
    bool by_definition=definition(f);
    do {
        if (++f->paths>MAX_PATHS) fail(f->id.line,"budget","symbolic path limit");
        replay=depth;
        depth=0;
        origin=true;
        Value env[MAX_ARGS+MAX_VARS];
        for (int i=0;i<s->argc;i++) {
            env[i]=constant(box[i].lo);
            env[i].hi=box[i].hi;
            env[i].delta[i]=(int64_t)box[i].hi-box[i].lo;
        }
        if (s->pre && !expr(s->pre,env).lo) continue;
        admitted=true;
        if (!nonempty && (origin || entry_witness(env,s->argc,s->id.line))) nonempty=true;
        for (int j=0;j<f->ordered;j++) {
            int k=f->order[j];
            env[s->argc+k]=expr(f->nodes[k].expr,env);
        }
        Value out=env[s->argc+f->count-1];
        if (out.lo<s->output.lo || out.hi>s->output.hi)
            fail(f->id.line,"output-range","proof required for %s: inferred [%lld,%lld], expected [%ld,%ld]",
                 s->id.name,(long long)out.lo,(long long)out.hi,(long)s->output.lo,(long)s->output.hi);
        if (!f->unverified && !by_definition && !expr(s->post,env).lo) {
            if (origin) {
                fprintf(stderr,"counterexample: %s(",f->id.name);
                for (int i=0;i<s->argc;i++) fprintf(stderr,"%s%s=%ld",i?", ":"",s->params[i].id.name,(long)box[i].lo);
                fprintf(stderr,")\n");
            }
            fail(s->post->line,origin?"postcondition":"proof-required","%s.ensures not established",s->id.name);
        }
    } while (advance());
}
void verify(void) {
    for (int k=0;k<nfunc;k++) {
        Fn *f=root=schedule[k];
        Intent *s=f->spec;
        admitted=false;
        nonempty=false;
        int idx=-1;
        for (int i=0;i<s->argc;i++) {
            box[i]=s->params[i].domain;
            if (f->split.name && same(s->params[i].id.name,f->split.name)) idx=i;
        }
        if (f->unverified) fprintf(stderr,"warning: unverified %s skips %s.ensures\n",f->id.name,s->id.name);
        if (f->split.name) {
            if (idx<0 || f->cut<=box[idx].lo || f->cut>box[idx].hi)
                fail(f->split.line,"invalid-proof","split must partition an input into two nonempty ranges");
            int32_t hi=box[idx].hi;
            box[idx].hi=f->cut-1;
            check_box(f);
            box[idx]=(Range){f->cut,hi};
        }
        check_box(f);
        if (!admitted) fail(s->id.line,"empty-domain","no legal input for %s",s->id.name);
        if (!nonempty) fail(s->id.line,"domain-unproved","no proven legal input for %s",s->id.name);
    }
}
