/* Translate a validated program graph directly to AMD64. Static cells are
   safe for the acyclic checked call graph. Raw recursion uses RBP frames.
   Both evaluate operands from left to right and return results in RAX. */
#include "graph.h"
#include "amd64.h"
#include "runtime.h"
#include "lower.h"

enum { TEXT_SIZE = 4097, LENGTH = 1, COPY = 2, JOIN = 4, SPAN = 8, COMPARE = 16 };
static unsigned helpers;
typedef struct {
    const char *name;
    Label cell, length;
    int text, offset;
    size_t width;
} Slot;
typedef struct {
    Unit *unit;
    Slot vars[MAX_LOCALS];
    size_t n;
    int procedure;
    int64_t minimum;
} Env;

static Slot *find_slot(Env *e, const char *name) {
    for (size_t i = e->n; i; --i)
        if (SAME(name,e->vars[i-1].name)) return &e->vars[i-1];
    return NULL;
}

static Slot *resolve(Env *e, const char *name) {
    Slot *s = find_slot(e,name);
    if (!s) fail("unknown local %s",name);
    return s;
}

static Slot *declare(Env *e, const char *name) {
    if (e->n == MAX_LOCALS || find_slot(e,name)) fail("invalid local %s",name);
    Slot *s = &e->vars[e->n++];
    *s = (Slot){.name = name};
    return s;
}

static int text_type(Node *type) {
    return is_array(type) && type->n == 1 && SAME(str(at(type,0)),"string");
}

static size_t width(Node *param) {
    return param->n == 3 ? extent(at(at(param,2),0)) : 0;
}

static Label argument(Unit *u, size_t i) {
    return format("arg:%s:%zu",u->name,i);
}

static void environment(Env *e, Unit *u) {
    e->n = 0;
    e->unit = u;
    e->procedure = u->kind == PROCEDURE;
    Node *arith = get(u->row,"arithmetic");
    e->minimum = e->procedure || (arith && SAME(str(arith),"i64")) ? INT64_MIN : INT32_MIN;
    EACH(i,u->params) {
        Node *p = at(u->params,i);
        if (e->procedure) {
            Slot *s = declare(e,str(p));
            s->offset = 16 + 8 * (int)(u->params->n-1-i);
        } else {
            Slot *s = declare(e,str(at(p,0)));
            s->cell = argument(u,i);
            s->width = width(p);
            s->text = text_type(at(p,1));
        }
    }
}

static int written(Unit *u, const char *name) {
    Node *changes = get(u->row,"updates");
    if (!changes || !changes->n) return 0;
    if (is_string(at(changes,0))) return SAME(str(at(changes,0)),name);
    EACH(i,changes)
        if (SAME(str(at(at(changes,i),0)),name)) return 1;
    return 0;
}

static void snapshot(void) {
    helpers |= COPY;
    addr(RDI,bss(TEXT_SIZE));
    call("copy");
}

static void read_local(int offset) { raw("48 8b 85"); disp32(offset); }
static void write_local(int offset) { raw("48 89 85"); disp32(offset); }
static int expression(Env *e, Node *x);

/* Check the whole view before forming a pointer. Unsigned comparison
   also rejects a negative offset. Local arrays may have a live length
   smaller than their statically proven allocation. */
static void view(Slot *s, size_t span) {
    if (!span || span > s->width) fail("invalid view width");
    if (s->length) {
        load(RCX,s->length); imm(RDX,span); sub(RCX,RDX); jcc("b","bad");
    } else imm(RCX,s->width-span);
    cmp(RAX,RCX); jcc("a","bad");
    load(RCX,s->cell); raw("48 8d 04 c1");
}

static void buffer(Env *e, Node *x, size_t span) {
    Unit *b = lookup(str(at(x,1)));
    if (b->kind != BUFFER || !span || span > b->width) fail("invalid procedure buffer width");
    expression(e,at(x,2));
    imm(RCX,b->width-span); cmp(RAX,RCX); jcc("a","fault:buffer bounds");
    addr(RCX,b->label); raw("48 8d 04 c1");
}

static void procedure_call(Env *e, Node *x, int stream) {
    Unit *f = lookup(str(at(x,1)));
    if (f->kind == BUFFER) fail("invalid procedure call");
    size_t n = f->kind == BUILTIN ? f->width : f->params->n;
    if (x->n != n+2 || (stream && (f->kind != CHECKED || !text_type(get(f->row,"output")))))
        fail("invalid procedure arguments");
    for (size_t i = 0; i < n; ++i) {
        Node *v = at(x,i+2);
        size_t w = f->kind == CHECKED ? width(at(f->params,i)) : 0;
        if (!w) expression(e,v);
        else if (is_string(v)) {
            Unit *b = lookup(str(v));
            if (b->kind != BUFFER || w != b->width) fail("expected a matching buffer");
            addr(RAX,b->label);
        } else if (is_array(v) && SAME(str(at(v,0)),"slice") && extent(at(v,3)) == w)
            buffer(e,v,w);
        else fail("expected a checked buffer argument");
        push(RAX);
    }
    if (f->kind == BUILTIN) {
        const int reg[] = {RAX,RCX,RDX,R8};
        for (size_t j = n; j; --j) pop(reg[j-1]);
    }
    call(f->kind == CHECKED ? format("%s:%s",stream ? "stream" : "checked",f->name) : f->label);
    if (f->kind != BUILTIN && n) { raw("48 83 c4"); byte((unsigned)n * 8); }
}

static int invoke(Env *e, Node *x) {
    if (e->procedure) { procedure_call(e,x,0); return 0; }
    Unit *f = lookup(str(at(x,1)));
    if (f->kind != CHECKED || x->n != f->params->n+2) fail("invalid checked call");
    /* A later argument can itself call f, so delay writing f's slots. */
    for (size_t i = 2; i < x->n; ++i) { expression(e,at(x,i)); push(RAX); }
    for (size_t j = f->params->n; j; --j) { pop(RAX); store(argument(f,j-1),RAX); }
    call(f->label);
    if (!text_type(get(f->row,"output"))) return 0;
    snapshot();
    return 1;
}

static int pair(Env *e, Node *left, Node *right) {
    int text = expression(e,left);
    push(RAX);
    if (expression(e,right) != text) fail("mixed operand types");
    mov(RCX,RAX); pop(RAX);
    return text;
}

static void arithmetic(Env *e, const char *op) {
    if (SAME(op,"/") || SAME(op,"%")) {
        int rem = SAME(op,"%");
        Label fault = e->procedure ? (rem ? "fault:invalid remainder" : "fault:invalid division") : "bad";
        Label safe = fresh();
        test(RCX); jcc("e",fault);
        raw("48 83 f9 ff"); jcc("ne",safe);
        imm(RDX,e->minimum); cmp(RAX,RDX); jcc("e",fault);
        mark(safe); raw("48 99 48 f7 f9");
        if (rem) mov(RAX,RDX);
        return;
    }
    Label fault = "fault:subtraction overflow";
    if (SAME(op,"neg")) raw("48 f7 d8");
    else if (SAME(op,"+")) { add(RAX,RCX); fault = "fault:addition overflow"; }
    else if (SAME(op,"-")) sub(RAX,RCX);
    else if (SAME(op,"*")) { raw("48 0f af c1"); fault = "fault:multiplication overflow"; }
    else fail("unknown operation %s",op);
    jcc("o",e->procedure ? fault : "bad");
    if (e->minimum == INT32_MIN) {
        raw("48 63 c8"); cmp(RAX,RCX); jcc("ne","bad");
    }
}

static const char *comparison(const char *op) {
    const char *ops[] = {"==","!=","<","<=",">",">="};
    const char *cc[] = {"e","ne","l","le","g","ge"};
    for (size_t i = 0; i < 6; ++i) if (SAME(op,ops[i])) return cc[i];
    return NULL;
}

static int expression(Env *e, Node *x) {
    if (!is_array(x)) {
        Slot *s = is_string(x) ? find_slot(e,str(x)) : NULL;
        if (!s) imm(RAX,number(x));
        else if (e->procedure) read_local(s->offset);
        else { load(RAX,s->cell); return s->text; }
        return 0;
    }
    const char *op = str(at(x,0));
    Node *a = at(x,1);
    if (SAME(op,"text")) {
        const char *value = str(a);
        if (!e->procedure) { addr(RAX,literal(value)); return 1; }
        /* Raw text values are handles. Intern only on the first execution. */
        if (!*value) imm(RAX,0);
        else {
            Label cell = bss(8), done = fresh();
            load(RAX,cell); test(RAX); jcc("ne",done);
            addr(RAX,literal(value)); call("cstr"); store(cell,RAX); mark(done);
        }
    } else if (SAME(op,"call")) return invoke(e,x);
    else if (SAME(op,"span")) {
        if (e->procedure) fail("invalid raw span");
        pair(e,at(x,2),at(x,3)); load(RSI,resolve(e,str(a))->cell);
        addr(RDI,bss(TEXT_SIZE)); call("span"); helpers |= SPAN;
        return 1;
    } else if (SAME(op,"at") || SAME(op,"slice")) {
        int slice = SAME(op,"slice");
        if (e->procedure) {
            if (slice) fail("raw slice outside call");
            buffer(e,x,1); raw("48 8b 00");
        } else {
            Slot *s = resolve(e,str(a));
            expression(e,at(x,2));
            if (s->text) {
                mov(RDX,RAX); load(RAX,s->cell); mov(RSI,RAX);
                call("length"); helpers |= LENGTH;
                cmp(RDX,RAX); jcc("ae","bad"); raw("0f b6 04 16");
            } else {
                view(s,slice ? extent(at(x,3)) : 1);
                if (!slice) raw("48 8b 00");
            }
        }
    } else if (SAME(op,"&&") || SAME(op,"||")) {
        Label done = fresh();
        expression(e,a); test(RAX); jcc(SAME(op,"&&") ? "e" : "ne",done);
        expression(e,at(x,2)); mark(done);
        if (e->procedure) { test(RAX); boolean_cc("ne"); }
    } else if (SAME(op,"?:")) {
        Label other = fresh(), done = fresh();
        expression(e,a); test(RAX); jcc("e",other);
        int text = expression(e,at(x,2)); jmp(done); mark(other);
        if (text != expression(e,at(x,3))) fail("conditional type mismatch");
        mark(done);
        return text;
    } else if (x->n == 2) {
        expression(e,a);
        if (SAME(op,"#") && !e->procedure) { call("length"); helpers |= LENGTH; }
        else if (SAME(op,"!")) { test(RAX); boolean_cc("e"); }
        else if (SAME(op,"-")) arithmetic(e,"neg");
        else fail("invalid unary operator %s",op);
    } else {
        int text = pair(e,a,at(x,2));
        const char *cc = comparison(op);
        if (cc) {
            if (text) { call("compare"); helpers |= COMPARE; }
            else cmp(RAX,RCX);
            boolean_cc(cc);
        } else if (text && SAME(op,"+")) {
            addr(RDI,bss(TEXT_SIZE)); call("join"); helpers |= JOIN;
            return 1;
        } else arithmetic(e,op);
    }
    return 0;
}

static void variable(Env *e, Node *stmt) {
    const char *name = str(at(stmt,2));
    if (e->procedure) {
        expression(e,at(stmt,3));
        Slot *s = declare(e,name);
        s->offset = -(int)e->n * 8;
        write_local(s->offset);
        return;
    }
    Node *size = at(at(stmt,3),0);
    if (is_string(size) || number(size)) {
        Label length = NULL;
        size_t w;
        if (is_string(size)) {
            Slot *owner = resolve(e,str(size));
            size_t index = (size_t)(owner - e->vars);
            length = owner->cell;
            w = extent(at(at(at(e->unit->params,index),1),1));
        } else w = extent(size);
        Slot *s = declare(e,name);
        s->width = w; s->length = length; s->cell = bss(8);
        addr(RDI,bss(8*w)); store(s->cell,RDI); imm(RCX,w);
        raw("31 c0 f3 48 ab"); /* clear the backing array on every entry */
    } else {
        int text = expression(e,at(stmt,4));
        Slot *s = declare(e,name);
        s->text = text; s->cell = bss(8);
        if (text) snapshot();
        store(s->cell,RAX);
    }
}

static void assign(Env *e, Node *dest, Node *rhs) {
    if (is_string(dest)) {
        Slot *s = resolve(e,str(dest));
        int text = expression(e,rhs);
        if (e->procedure) write_local(s->offset);
        else {
            if (text) snapshot();
            store(s->cell,RAX);
        }
        return;
    }
    /* Bounds failure must precede all effects on the right-hand side. */
    if (e->procedure) buffer(e,dest,1);
    else {
        expression(e,at(dest,2));
        view(resolve(e,str(at(dest,1))),1);
    }
    push(RAX); expression(e,rhs); pop(RCX); raw("48 89 01");
}

static void block(Env *e, Node *body) {
    size_t saved = e->n;
    EACH(i,body) {
        Node *s = at(body,i);
        const char *op = str(at(s,1));
        if (!e->procedure && (SAME(op,"assert") || SAME(op,"seal") || SAME(op,"release"))) continue;
        Node *a = at(s,2);
        if (SAME(op,"var")) variable(e,s);
        else if (SAME(op,"set")) assign(e,a,at(s,3));
        else if (SAME(op,"return")) {
            expression(e,a);
            if (e->procedure) {
                load(RCX,"depth"); raw("48 ff c9"); store("depth",RCX); raw("c9");
            }
            ret();
        } else if (SAME(op,"if")) {
            Label other = fresh(), done = fresh();
            expression(e,a); test(RAX); jcc("e",other);
            block(e,at(s,3));
            if (at(s,4)->n) jmp(done);
            mark(other); block(e,at(s,4)); mark(done);
        } else if (SAME(op,"while")) {
            Label again = fresh(), done = fresh();
            mark(again); expression(e,a); test(RAX); jcc("e",done);
            block(e,at(s,e->procedure ? 3 : 4)); jmp(again); mark(done);
        } else if (e->procedure && SAME(op,"do")) procedure_call(e,a,0);
        else if (e->procedure && SAME(op,"stream")) procedure_call(e,at(a,2),1);
        else fail("unsupported statement %s",op);
    }
    e->n = saved;
}

static void function(Unit *u) {
    Env e;
    environment(&e,u);
    if (e.procedure) {
        load(RAX,"depth"); imm(RCX,384); cmp(RAX,RCX); jcc("ae","fault:call depth");
        raw("48 ff c0"); store("depth",RAX);
        push(RBP); mov(RBP,RSP); raw("48 81 ec 00 02 00 00");
    }
    Node *body = get(u->row,"body");
    if (body) {
        block(&e,body);
        jmp("bad");
        return;
    }
    Node *nodes = get(u->row,"nodes");
    if (!is_array(nodes)) fail("expected function body");
    EACH(i,nodes) {
        Node *node = at(nodes,i);
        const char *id = str(get(node,"id"));
        int text = expression(&e,get(node,"expr"));
        if (SAME(id,"result")) { ret(); return; }
        Slot *s = declare(&e,id);
        s->cell = bss(8); s->text = text; store(s->cell,RAX);
    }
    fail("missing result in %s",u->name);
}

static void guard(Node *bounds, Label fault) {
    int64_t lo = number(at(bounds,0)), hi = number(at(bounds,1));
    if (lo > INT64_MIN) { imm(RCX,lo); cmp(RAX,RCX); jcc("l",fault); }
    if (hi < INT64_MAX) { imm(RCX,hi); cmp(RAX,RCX); jcc("g",fault); }
}

static void precondition(Env *e, Label fault) {
    Node *condition = get(e->unit->row,"requires");
    if (!is_null(condition)) {
        expression(e,condition);
        test(RAX); jcc("e",fault);
    }
}

static void elements(Slot *s, Node *bounds) {
    load(R13,s->cell); imm(R14,s->width);
    Label again = fresh();
    mark(again);
    if (bounds) {
        io_argument(0); guard(bounds,"bad"); raw("49 89 45 00");
    } else {
        io_space(); raw("49 8b 45 00"); io_append(0);
    }
    raw("49 83 c5 08 49 ff ce"); jcc("ne",again);
}

static void application(Unit *u, int windows) {
    Env e;
    environment(&e,u);
    size_t argc = 1, changed = 0;
    EACH(i,u->params) argc += e.vars[i].width ? e.vars[i].width : 1;
    if (argc > INT32_MAX) fail("too many arguments");
    io_start(windows,(int)argc);
    EACH(i,u->params) {
        Slot *s = &e.vars[i];
        Node *bounds = at(at(u->params,i),1);
        if (s->width) {
            addr(RAX,bss(8*s->width)); store(s->cell,RAX); elements(s,bounds);
            if (written(u,s->name)) changed += s->width;
        } else {
            io_argument(s->text);
            if (!s->text) guard(bounds,"bad");
            store(s->cell,RAX);
        }
    }
    precondition(&e,"bad");
    call(u->label);
    int text = text_type(get(u->row,"output"));
    io_begin((text ? 4096 : 20) + 21*changed);
    io_append(text);
    EACH(i,u->params) if (written(u,e.vars[i].name)) elements(&e.vars[i],NULL);
    io_finish();
}

/* Reject mutable overlaps before reading elements or testing the
   precondition. The call site has bounded each complete view. */
static void boundary(Unit *u) {
    Env e;
    environment(&e,u);
    int text = text_type(get(u->row,"output"));
    Label common = fresh();
    if (text) {
        mark(format("stream:%s",u->name)); imm(RAX,1); jmp(common);
    }
    mark(format("checked:%s",u->name));
    if (text) { imm(RAX,0); mark(common); }
    push(RBP); mov(RBP,RSP);
    if (text) push(RAX);
    EACH(i,u->params) {
        Slot *s = &e.vars[i];
        if (!s->width) continue;
        read_local(16 + (int)(e.n-1-i)*8); store(s->cell,RAX);
        for (size_t j = 0; j < i; ++j) {
            Slot *t = &e.vars[j];
            if (!t->width || !(written(u,t->name) || written(u,s->name))) continue;
            Label apart = fresh();
            load(RCX,t->cell); imm(RDX,8*t->width); add(RDX,RCX);
            cmp(RDX,RAX); jcc("be",apart);
            imm(RDX,8*s->width); add(RDX,RAX); cmp(RDX,RCX); jcc("a","fault:update-alias");
            mark(apart);
        }
    }
    EACH(i,u->params) {
        Slot *s = &e.vars[i];
        Node *bounds = at(at(u->params,i),1);
        if (s->width) {
            load(RAX,s->cell); mov(RSI,RAX); imm(RDI,s->width);
            Label again = fresh();
            mark(again); raw("48 ad"); guard(bounds,"fault:argument-range");
            raw("48 ff cf"); jcc("ne",again);
        } else {
            read_local(16 + (int)(e.n-1-i)*8);
            if (s->text) {
                call("ptr"); imm(RDX,4096); cmp(RCX,RDX); jcc("a","fault:string-length");
            } else guard(bounds,"fault:argument-range");
            store(s->cell,RAX);
        }
    }
    precondition(&e,"fault:precondition");
    call(u->label);
    if (text) {
        pop(RCX); test(RCX); pop(RBP); jcc("ne","stream"); jmp("cstr");
    } else { pop(RBP); ret(); }
}

static void procedures(Plan *p, int windows) {
    alias_label("argc",bss(8)); alias_label("argv",bss(8)); alias_label("depth",bss(8));
    for (size_t i = 0; i < p->storage; ++i) {
        Unit *b = p->buffers[i];
        alias_label(b->label,bss(b->width*8));
    }
    Label finishing = bss(8);
    call("sys_init"); call(p->entry->label);
    push(RAX); imm(RAX,1); store(finishing,RAX); call("flush"); pop(RAX); jmp("sys_exit");
    mark("bad"); load(RAX,finishing); raw("48 ff c0"); jmp("sys_exit");
    const char *errors[] = {"subtraction overflow","addition overflow","multiplication overflow",
                            "invalid division","invalid remainder","call depth","buffer bounds",
                            "argument-range","string-length","precondition","update-alias"};
    for (size_t i = 0; i < sizeof errors / sizeof *errors; ++i) {
        mark(format("fault:%s",errors[i]));
        addr(RAX,literal(format("runtime: %s\n",errors[i]))); jmp("panic");
    }
    /* The machine code cache is separate from proof validation. */
    mark("rt_cacheOpen"); mark("rt_cacheGet"); mark("rt_cachePut"); mark("rt_cacheCommit");
    imm(RAX,0); ret();
    mark("rt_nargs"); load(RAX,"argc"); ret();
    emit_system(windows);
    emit_pool();
    emit_stream();
    for (size_t i = 0; i < p->checked; ++i)
        if (p->definitions[i]->direct) boundary(p->definitions[i]);
}

static void strings(unsigned used) {
    if (used & (LENGTH | COPY | JOIN | SPAN)) {
        mark("length"); mov(RDI,RAX); imm(RCX,TEXT_SIZE);
        raw("31 c0 f2 ae"); jcc("ne","bad");
        imm(RAX,TEXT_SIZE-1); sub(RAX,RCX); ret();
    }
    if (used & (COPY | JOIN)) {
        if (used & COPY) { mark("copy"); addr(RCX,literal("")); }
        mark("join"); mov(RSI,RAX); mov(R8,RDI); mov(R9,RCX);
        call("length"); mov(RDX,RAX); mov(RAX,R9); call("length");
        mov(RCX,RDX); add(RDX,RAX); raw("48 81 fa 00 10 00 00"); jcc("a","bad");
        mov(RDI,R8); raw("f3 a4"); mov(RSI,R9); mov(RCX,RAX);
        raw("48 ff c1 f3 a4"); mov(RAX,R8); ret();
    }
    if (used & SPAN) {
        mark("span"); mov(R8,RDI); mov(R9,RCX); mov(RDX,RAX); mov(RAX,RSI);
        call("length"); cmp(R9,RAX); jcc("a","bad");
        mov(RDI,R8); mov(RCX,R9); sub(RCX,RDX); jcc("b","bad"); add(RSI,RDX);
        raw("f3 a4 c6 07 00"); mov(RAX,R8); ret();
    }
    if (used & COMPARE) {
        Label again = fresh(), done = fresh();
        mark("compare"); mov(RSI,RAX); mark(again);
        raw("0f b6 06 0f b6 11"); sub(RAX,RDX); jcc("ne",done);
        test(RDX); jcc("e",done); raw("48 ff c6 48 ff c1"); jmp(again);
        mark(done); test(RAX); ret();
    }
}

unsigned char *lower(Plan *p, int windows, Fragment *parts, size_t *length) {
    int raw_entry = p->entry->kind == PROCEDURE;
    amd64_init(windows,raw_entry);
    for (size_t i = 0; i < p->checked; ++i) {
        Unit *u = p->definitions[i];
        EACH(j,u->params) alias_label(argument(u,j),bss(8));
    }
    if (raw_entry) procedures(p,windows);
    else application(p->entry,windows);
    unsigned used = helpers;
    for (size_t i = 0; i < p->count; ++i) {
        Unit *u = p->definitions[i];
        mark(u->label);
        Fragment *f = parts ? &parts[i] : NULL;
        if (f && f->data && fragment_replay(f->data,f->size)) {
            f->reused = 1;
            used |= f->helpers;
        } else {
            if (f) fragment_begin();
            helpers = 0;
            function(u);
            used |= helpers;
            if (f) {
                f->helpers = helpers;
                f->data = fragment_end(&f->size);
            }
        }
    }
    strings(used);
    return amd64_finish(length);
}
