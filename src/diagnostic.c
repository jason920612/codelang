#include "cl.h"
#include <stdarg.h>

const char *path;
_Noreturn void fail(int line, const char *code, const char *fmt, ...) {
    fprintf(stderr,"%s:%d: %s: ",path,line,code);
    va_list args;
    va_start(args,fmt);
    vfprintf(stderr,fmt,args);
    va_end(args);
    fputc('\n',stderr);
    exit(1);
}
