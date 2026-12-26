/* Standalone AMD64 build driver. Except for the pinned seed, all input to
   the code generator must pass through the Codelang verifier first. */
#include "host.h"
#include "pack.h"
#include "review.h"
#include <stdio.h>
#include <stdlib.h>
#include <ctype.h>

#ifdef _WIN32
#define WINDOWS 1
#define HOST "build/clc-native.exe"
#else
#define WINDOWS 0
#define HOST "build/clc-native"
#endif

typedef struct {
    const char *source, *entry, *out, *clc, *contracts, *effects;
    int strict, procedures, windows, clean;
} Options;

static _Noreturn void usage(void) {
    fail("Usage: clbuild bootstrap [-o PATH]\n"
         "       clbuild SOURCE ENTRY -o PATH [--target windows-amd64|linux-amd64]\n"
         "               [--strict | --allow-procedures] [--clc PATH] [--clean]\n"
         "               [--require-contracts FILE] [--require-effects FILE]");
}

static Options options(int argc, char **argv) {
    if (argc < 5) usage();
    Options opt = {.source=argv[1], .entry=argv[2], .windows=WINDOWS};
    const char *target = NULL;
    for (int i = 3; i < argc; ++i) {
        const char *flag = argv[i];
        if (SAME(flag,"--strict")) opt.strict = 1;
        else if (SAME(flag,"--clean")) opt.clean = 1;
        else if (SAME(flag,"--allow-procedures")) opt.procedures = 1;
        else {
            const char **value = NULL;
            if (SAME(flag,"-o") || SAME(flag,"--output")) value = &opt.out;
            else if (SAME(flag,"--clc")) value = &opt.clc;
            else if (SAME(flag,"--target")) value = &target;
            else if (SAME(flag,"--require-contracts")) value = &opt.contracts;
            else if (SAME(flag,"--require-effects")) value = &opt.effects;
            else usage();
            if (*value) fail("duplicate %s",flag);
            if (++i == argc || !*argv[i]) usage();
            *value = argv[i];
        }
    }
    if (target) {
        if (SAME(target,"windows-amd64")) opt.windows = 1;
        else if (SAME(target,"linux-amd64")) opt.windows = 0;
        else fail("unsupported target %s",target);
    }
    if (!opt.out) usage();
    if (opt.procedures && opt.strict) fail("--allow-procedures cannot be combined with --strict");
    return opt;
}

static const char *fingerprint(const char *file) {
    size_t n;
    const char *bytes = read_file(file,64*1024*1024,&n);
    if (!bytes) fail("cannot read compiler file %s",file);
    return digest(bytes,n);
}

static const char *reviewed(int full, size_t *length) {
    const char *seed = NULL;
    for (size_t i = 0; i < sizeof pins / sizeof *pins; ++i) {
        const char *path = pins[i].file;
        if (!full && (SAME(path,SEED) || SAME(path,CONTRACTS) || SAME(path,EFFECTS) ||
                      SAME(path,"bootstrap/exemptions.json"))) continue;
        size_t size;
        const char *data = read_file(path,1024*1024,&size);
        if (!data || !SAME(digest(data,size),pins[i].hash))
            fail("%s differs from reviewed release input",pins[i].file);
        if (SAME(path,SEED)) { seed = data; *length = size; }
    }
    if (full && !seed) fail("missing reviewed seed");
    return seed;
}

/* Newlines between records differ between graph output and the review
   copy. Embedded line breaks in string values are escaped by clc. */
static void compare_graph(const char *seed, const char *graph) {
    while (1) {
        seed += strspn(seed,"\r\n");
        graph += strspn(graph,"\r\n");
        if (*seed != *graph) fail("compiler graph differs from reviewed source or seed");
        if (!*seed) return;
        ++seed; ++graph;
    }
}

static const char *verify(const Options *opt, size_t *n) {
    const char *cmd[10] = {opt->clc,"graph",opt->source};
    size_t i = 3;
    if (opt->contracts) { cmd[i++] = "--require-contracts"; cmd[i++] = opt->contracts; }
    if (opt->effects) { cmd[i++] = "--require-effects"; cmd[i++] = opt->effects; }
    if (opt->strict) cmd[i++] = "--strict";
    return run_graph(cmd,n);
}

static int protected_suffix(const char *out) {
    const char *ext = strrchr(out,'.');
    if (!ext) return 0;
    const char *types[] = {".cl",".clproj",".json",".c",".h",".o",".obj",".a",".lib",
                           ".clpack",".clcache",".py",".cmake",".manifest",".rc"};
    for (size_t i = 0; i < sizeof types / sizeof *types; ++i) {
        const char *a = ext, *b = types[i];
        while (*a && tolower((unsigned char)*a) == *b) { ++a; ++b; }
        if (!*a && !*b) return 1;
    }
    return 0;
}

static void protect(const char *out, const char *pack, const char *file) {
    if (file && (same_file(out,file) || (pack && same_file(pack,file))))
        fail("output would overwrite a build input: %s",file);
}

/* Check aliases of project members as well as the manifest. This is only
   an output guard. clc owns project parsing and enforces the path rules. */
static void members(const char *out, const char *pack, const char *source) {
    size_t bytes;
    const char *p = read_file(source,1024*1024,&bytes);
    if (!p) return;
    if (bytes >= 3 && !memcmp(p,"\xef\xbb\xbf",3)) p += 3;
    const char *dir = source;
    for (const char *s = source; *s; ++s)
        if (*s == '/' || (WINDOWS && *s == '\\')) dir = s+1;
    int first = 1;
    while (*p) {
        if (isspace((unsigned char)*p)) { ++p; continue; }
        if (p[0] == '/' && p[1] == '/') { p += strcspn(p,"\n"); continue; }
        if (first) {
            if (strncmp(p,"project",7)) return;
            first = 0; p += 7;
        } else if (*p == '"') {
            const char *begin = ++p;
            while (*p && *p != '"') { if (*p == '\\' && p[1]) ++p; ++p; }
            if (!*p) return;
            char *name = alloc((size_t)(p-begin)+1), *dest = name;
            for (const char *s = begin; s < p; ++s) {
                if (*s == '\\' && s+1 < p) ++s;
                *dest++ = *s;
            }
            protect(out,pack,format("%.*s%s",(int)(dir-source),source,name));
            ++p;
        } else ++p;
    }
}

static void outputs(const Options *o, const char *driver, int boot) {
    const char *out = o->out, *pack = boot ? NULL : format("%s.clpack",out);
    if (protected_suffix(out) || !regular_output(out) ||
        (pack && (!regular_output(pack) || same_file(out,pack)))) fail("unsafe output or cache path");
    protect(out,pack,driver);
    protect(out,pack,o->clc);
    protect(out,pack,o->contracts);
    protect(out,pack,o->effects);
    protect(out,pack,o->source);
    members(out,pack,o->source);
    for (size_t i = 0; i < sizeof pins / sizeof *pins; ++i) protect(out,pack,pins[i].file);
}

static void bootstrap(const char *driver, const char *out) {
    Options o = {.source=PROJECT, .out=out, .contracts=CONTRACTS, .effects=EFFECTS};
    outputs(&o,driver,1);
    size_t length;
    const char *seed = reviewed(1,&length);
    Plan *p = schedule(parse_json(seed,length),"main",1);
    unsigned char *image = lower(p,WINDOWS,NULL,&length);
    if (!SAME(digest(image,length),images[WINDOWS])) fail("unexpected bootstrap image");
    make_parents(out);
    o.clc = stage_file(out,image,length,1);
    compare_graph(seed,verify(&o,&length));
    o.source = SEED;
    compare_graph(seed,verify(&o,&length));
    const char *projects[] = {"compiler/amd64.clproj","compiler/images.clproj"};
    for (size_t i = 0; i < 2; ++i) {
        const char *cmd[] = {o.clc,"check",projects[i],"--strict",NULL};
        run_graph(cmd,&length);
    }
    if (!executable(out) || !SAME(fingerprint(out),images[WINDOWS])) publish_file(o.clc,out);
    fprintf(stderr,"Verified %s-amd64 compiler from source and seed: %s\n",
            WINDOWS ? "windows" : "linux",out);
}

int main(int argc, char **argv) {
    if (argc < 2) usage();
    const char *driver = driver_path(argv[0]);
    if (SAME(argv[1],"bootstrap")) {
        if (argc != 2 && !(argc == 4 && SAME(argv[2],"-o"))) usage();
        bootstrap(driver,argc == 2 ? HOST : argv[3]);
        return 0;
    }
    Options o = options(argc,argv);
    int local = !o.clc;
    if (local) o.clc = HOST;
    int compiler = same_file(o.source,PROJECT) || same_file(o.source,SEED);
    if (compiler) {
        if ((o.contracts && !same_file(o.contracts,CONTRACTS)) ||
            (o.effects && !same_file(o.effects,EFFECTS))) fail("use the compiler's reviewed baselines");
        o.contracts = CONTRACTS;
        o.effects = EFFECTS;
    }
    outputs(&o,driver,0);
    size_t length;
    const char *seed = NULL;
    if (compiler || local || file_present(PROJECT))
        seed = reviewed(compiler,&length);
    if (local && !executable(o.clc)) {
        /* Use a separate compilation so stage zero has its own encoder
           and never imports application fragments or proof snapshots. */
        const char *cmd[] = {driver,"bootstrap",NULL};
        run_graph(cmd,&length);
        outputs(&o,driver,0);
    }
    const char *verifier = fingerprint(o.clc);
    if (local && !SAME(verifier,images[WINDOWS]))
        fail("%s differs from reviewed image, run clbuild bootstrap",HOST);
    const char *graph = verify(&o,&length);
    if (compiler) compare_graph(seed,graph);
    Plan *p = schedule(parse_json(graph,length),o.entry,o.procedures);
    if (compiler) {
        if (!SAME(o.entry,"main")) fail("expected compiler entry main");
        printf("Compiler graph: %zu checked definitions, %zu exempt procedures\n",
               p->checked,p->count-p->checked);
    }
    const char *tool = format("%s/%s/%d",fingerprint(driver),verifier,o.windows);
    build_image(p,o.windows,o.out,digest(tool,strlen(tool)),compiler ? images[o.windows] : NULL,o.clean);
    return 0;
}
