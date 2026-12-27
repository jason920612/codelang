/* C11 host for the independent modules produced by backend_parity.sh. */
#include "heap_api.h"
#include <stdlib.h>

static unsigned calls, live, peak, fail_at;
static unsigned long long requested;
static long long *blocks[2];
static int expecting_failure;

long long *cl_heap_acquire(unsigned long long cells) {
    if (!cells || cells>1048576) abort();
    requested=cells;
    if (++calls==fail_at) return NULL;
    if (live==2) abort();
    long long *p=malloc(cells*sizeof *p);
    if (!p) abort();
    for (unsigned long long i=0; i<cells; ++i) p[i]=-77;
    blocks[live++]=p;
    if (peak<live) peak=live;
    return p;
}

void cl_heap_release(long long *data) {
    unsigned i=0;
    while (i<live && blocks[i]!=data) ++i;
    if (!data || i==live) abort();
    blocks[i]=blocks[--live];
    free(data);
}

_Noreturn void cl_heap_failure(void) {
    /* Only the first allocation of a serial call may take this path. */
    if (!expecting_failure || live || calls!=1) abort();
    exit(0);
}

static void begin(unsigned fail) {
    if (live) abort();
    calls=peak=0;
    fail_at=fail;
}

#define CHECK(name, args, status_code, answer, fail, count, high) do { \
    begin(fail); \
    struct cl_result_##name r=cl_api_##name args; \
    if (r.status!=(status_code) || r.value!=(answer) || live || \
        calls!=(count) || peak!=(high)) return __LINE__; \
} while (0)

int main(void) {
    CHECK(heapBack,(0,0,42),0,0,0,1,1);
    if (requested!=1) return __LINE__;
    CHECK(heapBack,(1000000,999999,-42),0,-42,0,1,1);
    CHECK(heapBack,(-1,0,42),1,0,0,0,0);
    CHECK(entry,(),0,0,0,1,1);
    CHECK(last,(1048576),0,100,0,1,1);
    CHECK(churn,(64,1000),0,1000,0,2000,2);
    CHECK(take,(4,93),0,93,0,1,1);
    CHECK(window,(0,2),0,0,0,1,1);
    CHECK(window,(3,5),0,73,0,1,1);
    CHECK(probe,(8,10,4,1.5),0,1.75,0,1,1);
    CHECK(probe,(0,2,1,0.5),0,-1.0,0,1,1);
    CHECK(probe,(8,9,4,1.5),2,0,0,0,0);
    CHECK(batch,(2,3,8,40),0,42,2,1,1);
    CHECK(resize,(3,4,4,8,40),0,42,0,2,2);
    CHECK(resize,(3,4,4,8,40),0,-1,1,1,0);
    CHECK(resize,(3,4,4,8,40),0,40,2,2,1);
    CHECK(resize,(3,4,4,4,40),0,42,2,1,1);
    CHECK(resize,(3,4,4,9223372036854775807LL,40),0,40,0,1,1);
    begin(1);
    expecting_failure=1;
    (void)cl_api_heapBack(1,0,42);
    return __LINE__;
}
