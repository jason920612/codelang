#include "cl.h"
#include <errno.h>

static int usage(void) {
    fputs("Pure function reference checker. Checks relations without proving result uniqueness.\n"
          "clc-reference check|graph|source FILE\nclc-reference run FILE FUNCTION [INTEGER ...]\n"
          "clc-reference emit-c FILE FUNCTION > program.c\n",stderr);
    return 2;
}
int main(int argc, char **argv) {
    if (argc<3) return usage();
    bool check=same(argv[1],"check"), json=same(argv[1],"graph");
    bool run=same(argv[1],"run"), emit=same(argv[1],"emit-c");
    bool source=same(argv[1],"source");
    if (!(((check || json || source) && argc==3) || (run && argc>=4) || (emit && argc==4))) return usage();
    path=argv[2];
    FILE *input=fopen(path,"rb");
    if (!input) { perror(path); return 2; }
    parse(input);
    if (fclose(input)!=0) { perror(path); return 2; }
    resolve();
    verify();
    if (check) {
        for (int i=0;i<nfunc;i++) {
            Fn *f=schedule[i];
            printf("%s %s implements %s (%d symbolic path%s%s)\n",
                   f->unverified?"EXEMPT":"REFERENCE-RELATION",f->id.name,f->spec->id.name,
                   f->paths,f->paths==1?"":"s",f->split.name?", checked split":"");
        }
    } else if (json) graph();
    else if (source) print_source();
    else {
        Fn *entry=NULL;
        for (int i=0;i<nfunc;i++) if (same(argv[3],funcs[i].id.name)) entry=&funcs[i];
        if (!entry) fail(1,"entry","unknown function %s",argv[3]);
        if (emit) emit_c(entry);
        else {
            if (argc-4!=entry->spec->argc) return usage();
            int32_t args[MAX_ARGS]={0};
            for (int i=0;i<argc-4;i++) {
                char *end;
                errno=0;
                long long n=strtoll(argv[4+i],&end,10);
                if (errno || end==argv[4+i] || *end || n<INT32_MIN || n>INT32_MAX)
                    fail(1,"input","expected i32, got '%s'",argv[4+i]);
                args[i]=(int32_t)n;
            }
            printf("%ld\n",(long)lookup(entry,args,entry->id.line));
        }
    }
    return (fflush(stdout) || ferror(stdout)) ? 2 : 0;
}
