#include "cl.h"
#include <ctype.h>

Fn funcs[MAX_FN];
Intent intents[MAX_FN];
int nfunc, nintent;

static char source[262145], words[262145];
static char *p=source, token[66];
static bool graph_mode;
static int line=1, used, ne, nr;
static Expr pool[MAX_EXPR];
static Ref refs[MAX_EXPR];

static void next(void) {
    for (;;) {
        while (*p==' ' || *p=='\t' || *p=='\r' || *p=='\n') if (*p++=='\n') line++;
        if (graph_mode || *p!='/' || p[1]!='/') break;
        while (*p && *p!='\n') p++;
    }
    char *start=p;
    if (graph_mode && *p=='"') {
        p++;
        while (*p && *p!='"') {
            if (*p=='\\' || (unsigned char)*p<32) fail(line,"graph","expected unescaped ASCII");
            p++;
        }
        if (!*p) fail(line,"graph","unterminated string");
        p++;
    } else if (isalpha((unsigned char)*p) || *p=='_') {
        do { p++; } while (isalnum((unsigned char)*p) || *p=='_');
    } else if (isdigit((unsigned char)*p)) {
        do { p++; } while (isdigit((unsigned char)*p));
    } else if (*p) {
        char c=*p++;
        if (graph_mode && c=='-' && !isdigit((unsigned char)*p)) fail(line,"syntax","graph punctuation");
        if ((strchr("=!<>",c) && *p=='=') || (c=='-' && *p=='>')
            || (strchr(".&|",c) && *p==c)) p++;
        if (!strchr("(){}[],:;.+-*/%!?=<>&|",c)) fail(line,"syntax","invalid character");
    }
    size_t n=(size_t)(p-start);
    if (n>63+2*(size_t)(*start=='"')) fail(line,"limit","token exceeds 63 bytes");
    memcpy(token,start,n);
    token[n]=0;
}
static bool take(const char *s) {
    if (!same(token,s)) return false;
    next();
    return true;
}
static void need(const char *s) {
    if (!take(s)) fail(line,"syntax","expected '%s', got '%s'",s,token);
}
static Id ident(void) {
    if (graph_mode) {
        if (*token!='"') fail(line,"graph","expected quoted name");
        size_t len=strlen(token)-2;
        memmove(token,token+1,len);
        token[len]=0;
        for (size_t i=0;i<len;i++) if (!isalnum((unsigned char)token[i]) && token[i]!='_')
            fail(line,"graph","invalid identifier");
    }
    if (!isalpha((unsigned char)*token) && *token!='_')
        fail(line,"syntax","expected identifier, got '%s'",token);
    int n=(int)strlen(token)+1;
    if (used+n>(int)sizeof words) fail(line,"limit","identifier pool exhausted");
    Id id={words+used,line};
    memcpy(words+used,token,n);
    used+=n;
    next();
    return id;
}
static Ref *list(void) {
    Ref *head=NULL, **tail=&head;
    need("[");
    if (take("]")) return NULL;
    do {
        if (nr==MAX_EXPR) fail(line,"limit","too many dependencies");
        Ref *r=&refs[nr++];
        r->id=ident();
        for (Ref *q=head;q;q=q->next)
            if (same(q->id.name,r->id.name)) fail(r->id.line,"duplicate","%s",r->id.name);
        *tail=r;
        tail=&r->next;
    } while (take(","));
    need("]");
    return head;
}
static int32_t number(bool negative) {
    if (!isdigit((unsigned char)*token)) fail(line,"syntax","expected integer");
    if (graph_mode && *token=='0' && (negative || token[1])) fail(line,"range","invalid graph integer");
    long long v=strtoll(token,NULL,10);
    if (negative) v=-v;
    if (v<INT32_MIN || v>INT32_MAX) fail(line,"range","literal outside i32");
    next();
    return (int32_t)v;
}
static Range bounds(void) {
    Range r;
    r.lo=number(take("-"));
    need("..");
    r.hi=number(take("-"));
    if (r.lo>r.hi) fail(line,"range","empty range");
    return r;
}

typedef struct { const char *text; int op, prec; } Operator;
static const Operator ops[]={
    {"||",OR,2},{"&&",AND,3},{"==",EQ,4},{"!=",NE,4},
    {"<",'<',5},{">",'>',5},{"<=",LE,5},{">=",GE,5},
    {"+",'+',6},{"-",'-',6},{"*",'*',7},{"/",'/',7},{"%",'%',7},
    {"!",'!',0},{"-",NEG,0},{"?:",SELECT,0},{NULL,0,0}
};
const char *operator_name(int op) {
    for (const Operator *o=ops;o->text;o++) if (o->op==op) return o->text;
    return "?";
}
static Expr *make(int op, int at) {
    if (ne==MAX_EXPR) fail(at,"limit","too many expressions");
    Expr *e=&pool[ne++];
    e->op=op;
    e->line=at;
    e->depth=1;
    return e;
}
static void append(Expr *e, Expr *arg) {
    if (e->count==MAX_ARGS) fail(e->line,"limit","too many arguments");
    if (arg->depth>=MAX_DEPTH) fail(e->line,"limit","expression too deep");
    if (arg->depth>=e->depth) e->depth=arg->depth+1;
    e->child[e->count++]=arg;
}
static Expr *expression(int min, int depth) {
    // Printed source may spend one recursive call on an operator and
    // one on its parentheses. append still bounds the actual tree.
    if (depth>2*MAX_DEPTH) fail(line,"limit","expression nesting");
    int at=line;
    Expr *lhs;
    if (take("(")) {
        lhs=expression(1,depth+1);
        need(")");
    } else if (take("!")) {
        lhs=make('!',at);
        append(lhs,expression(8,depth+1));
    } else if (take("-")) {
        if (isdigit((unsigned char)*token)) {
            lhs=make(NUM,at);
            lhs->value=number(true);
        } else {
            lhs=make(NEG,at);
            append(lhs,expression(8,depth+1));
        }
    } else if (isdigit((unsigned char)*token)) {
        lhs=make(NUM,at);
        lhs->value=number(false);
    } else {
        lhs=make(VAR,at);
        lhs->id=ident();
        if (take("(")) {
            lhs->op=CALL;
            if (!take(")")) {
                do { append(lhs,expression(1,depth+1)); } while (take(","));
                need(")");
            }
        }
    }
    for (;;) {
        const Operator *o=ops;
        while (o->text && !same(o->text,token)) o++;
        if (o->prec<min) break;
        Expr *e=make(o->op,line);
        next();
        append(e,lhs);
        append(e,expression(o->prec+1,depth+1));
        lhs=e;
    }
    if (min==1 && take("?")) {
        Expr *e=make(SELECT,at);
        append(e,lhs);
        append(e,expression(1,depth+1));
        need(":");
        append(e,expression(1,depth+1));
        lhs=e;
    }
    return lhs;
}

static void spec(void) {
    if (nintent==MAX_FN) fail(line,"limit","too many intents");
    Intent *s=&intents[nintent++];
    s->id=ident();
    need("(");
    if (!take(")")) {
        do {
            if (s->argc==MAX_ARGS) fail(line,"limit","too many parameters");
            Param *a=&s->params[s->argc++];
            a->id=ident();
            need(":");
            a->domain=bounds();
        } while (take(","));
        need(")");
    }
    need("->");
    s->output=bounds();
    need("{");
    need("uses");
    s->uses=list();
    need(";");
    if (take("requires")) { s->pre=expression(1,0); need(";"); }
    need("ensures");
    s->post=expression(1,0);
    need(";");
    need("}");
}
static void function(void) {
    if (nfunc==MAX_FN) fail(line,"limit","too many functions");
    Fn *f=&funcs[nfunc++];
    f->unverified=take("unverified");
    need("fn");
    f->id=ident();
    need("implements");
    f->contract=ident();
    need("{");
    for (;;) {
        if (f->count==MAX_VARS) fail(line,"limit","too many nodes");
        Node *n=&f->nodes[f->count++];
        bool last=same(token,"return");
        if (last) {
            n->id=(Id){"result",line};
            next();
        } else { need("let"); n->id=ident(); }
        n->deps=list();
        need("=");
        n->expr=expression(1,0);
        need(";");
        if (last) break;
    }
    if (take("proof")) {
        need("{"); need("split"); f->split=ident();
        need("at"); f->cut=number(take("-")); need(";"); need("}");
    }
    need("}");
}
// The wire format is the ordered JSON subset written by graph(). Decode
// into the same IR as source, never accepting precomputed proof status.
static void field(const char *key) { need(key); need(":"); }
static Range graph_range(void) {
    Range r;
    need("[");
    r.lo=number(take("-"));
    need(",");
    r.hi=number(take("-"));
    need("]");
    if (r.lo>r.hi) fail(line,"range","empty range");
    return r;
}
static Expr *graph_expr(int depth) {
    if (depth>MAX_DEPTH) fail(line,"limit","expression nesting");
    int at=line;
    if (*token=='"') {
        Expr *e=make(VAR,at);
        e->id=ident();
        return e;
    }
    if (!take("[")) {
        Expr *e=make(NUM,at);
        e->value=number(take("-"));
        return e;
    }
    if (take("\"call\"")) {
        Expr *e=make(CALL,at);
        need(",");
        e->id=ident();
        while (take(",")) append(e,graph_expr(depth+1));
        need("]");
        return e;
    }
    const Operator *o=ops;
    for (;o->text;o++) {
        char key[8];
        snprintf(key,sizeof key,"\"%s\"",o->text);
        if (take(key)) break;
    }
    if (!o->text) fail(at,"graph","expected operator");
    Expr *e=make(o->op,at);
    while (take(",")) append(e,graph_expr(depth+1));
    need("]");
    if (e->op=='-' && e->count==1) e->op=NEG;
    int arity=(e->op==NEG || e->op=='!') ? 1 : e->op==SELECT ? 3 : 2;
    if (arity!=e->count) fail(at,"arity","%s",o->text);
    return e;
}
static void graph_function(void) {
    if (nfunc==MAX_FN) fail(line,"limit","too many functions");
    Fn *f=&funcs[nfunc++];
    Intent *s=&intents[nintent++];
    need("{");
    field("\"fn\""); f->id=ident();
    need(","); field("\"intent\""); s->id=f->contract=ident();
    need(","); field("\"unverified\"");
    f->unverified=take("true");
    if (!f->unverified) need("false");
    need(","); field("\"uses\""); s->uses=list();
    need(","); field("\"inputs\""); need("[");
    if (!take("]")) {
        do {
            if (s->argc==MAX_ARGS) fail(line,"limit","too many parameters");
            Param *a=&s->params[s->argc++];
            need("["); a->id=ident(); need(","); a->domain=graph_range(); need("]");
        } while (take(","));
        need("]");
    }
    need(","); field("\"output\""); s->output=graph_range();
    need(","); field("\"requires\""); if (!take("null")) s->pre=graph_expr(1);
    need(","); field("\"ensures\""); s->post=graph_expr(1);
    need(","); field("\"nodes\""); need("[");
    do {
        if (f->count==MAX_VARS) fail(line,"limit","too many nodes");
        Node *n=&f->nodes[f->count++];
        need("{"); field("\"id\""); n->id=ident();
        need(","); field("\"depends\""); n->deps=list();
        need(","); field("\"expr\""); n->expr=graph_expr(1);
        need("}");
    } while (take(","));
    if (!same(f->nodes[f->count-1].id.name,"result")) fail(line,"graph","missing final result");
    need("]");
    if (take(",")) {
        field("\"split\""); need("["); f->split=ident(); need(",");
        f->cut=number(take("-")); need("]");
    }
    need("}");
}
void parse(FILE *file) {
    size_t n=fread(source,1,sizeof source,file);
    if (ferror(file) || n==sizeof source || memchr(source,0,n))
        fail(1,"input","expected text up to 256 KiB without NUL");
    parse_text(source,n);
}
void parse_text(const char *data,size_t n) {
    if (n>=sizeof source) fail(1,"limit","source");
    if (data!=source) memcpy(source,data,n);
    source[n]=0;
    if (n>=3 && memcmp(source,"\xef\xbb\xbf",3)==0) p+=3;
    // A leading comment commits to source syntax. Leave whitespace for next to count lines.
    graph_mode=p[strspn(p," \t\r\n")]=='{';
    next();
    if (graph_mode) {
        need("{"); field("\"version\""); need("1");
        need(","); field("\"functions\""); need("[");
        do { graph_function(); } while (take(","));
        need("]"); need("}");
        if (*token) fail(line,"graph","unexpected trailing data");
        return;
    }
    while (*token) {
        if (take("intent")) spec();
        else function();
    }
    if (!nintent) fail(1,"syntax","missing intent");
}
