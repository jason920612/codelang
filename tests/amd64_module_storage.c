/* Independent host for floating loans and named heap results. */
#include "storage_api.h"
#include <assert.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>

static struct slot { void *p; unsigned kind; } blocks[8];
static unsigned calls, live, fail;

static void begin(unsigned failed_call) {
    assert(live==0);
    calls=0;
    fail=failed_call;
}

static void *acquire(unsigned long long cells, unsigned kind, size_t width) {
    assert(cells>=1 && cells<=1048576 && live<8);
    if (++calls==fail) return NULL;
    void *p=malloc(cells*width);
    assert(p);
    memset(p,0x55,cells*width);
    blocks[live++]=(struct slot){p,kind};
    return p;
}
static void drop(void *p, unsigned kind) {
    unsigned i=0;
    while (i<live && blocks[i].p!=p) ++i;
    assert(i<live && blocks[i].kind==kind);
    blocks[i]=blocks[--live];
    free(p);
}
long long *cl_heap_acquire(unsigned long long n) { return acquire(n,0,sizeof(long long)); }
void cl_heap_release(long long *p) { drop(p,0); }
double *cl_heap_acquire_f64(unsigned long long n) { return acquire(n,1,sizeof(double)); }
void cl_heap_release_f64(double *p) { drop(p,1); }
float *cl_heap_acquire_f32(unsigned long long n) { return acquire(n,2,sizeof(float)); }
void cl_heap_release_f32(float *p) { drop(p,2); }
_Noreturn void cl_heap_failure(void) { abort(); }

int main(void) {
    double cells[]={-7,-2,0.25,2,7};
    struct cl_arg_shift_1 part={cells+1,3};
    struct cl_arg_shift_1 none={NULL,0};
    begin(0);
    assert(!cl_api_shift(0,none).status && !calls);
    assert(cl_api_shift(2,part).status==1 && !calls);
    cells[3]=NAN;
    assert(cl_api_shift(3,part).status==1 && !calls);
    cells[3]=INFINITY;
    assert(cl_api_shift(3,part).status==1 && !calls);
    cells[3]=2;
    begin(1);
    assert(cl_api_shift(3,part).status==3 && calls==1);
    assert(cells[1]==-2 && cells[2]==0.25 && cells[3]==2);
    begin(0);
    struct cl_result_shift r=cl_api_shift(3,part);
    assert(!r.status && r.value==3 && calls==1);
    assert(cells[0]==-7 && cells[1]==0 && cells[2]==1.125 && cells[3]==2 && cells[4]==7);

    float a[]={1,0x1.000002p0f};
    double b[]={-1.25,4};
    struct cl_arg_adjust_1 first={a,2};
    struct cl_arg_adjust_2 second={b,2};
    /* The addresses differ, but the last four bytes overlap. Only
       the active float member may be read before rejecting the loan. */
    union { float narrow[2]; double wide[1]; } shared={{1,2}};
    struct cl_arg_adjust_1 tail={shared.narrow+1,1};
    struct cl_arg_adjust_2 wide={shared.wide,1};
    begin(0);
    assert(cl_api_adjust(1,tail,wide,0.5f).status==1 && !calls);
    assert(shared.narrow[1]==2);
    b[1]=11;
    assert(cl_api_adjust(2,first,second,0.5f).status==1 && !calls);
    assert(a[1]==0x1.000002p0f);
    b[1]=4;
    for (unsigned i=1; i<=2; ++i) {
        begin(i);
        assert(cl_api_adjust(2,first,second,0.5f).status==3 && calls==i);
        assert(a[1]==0x1.000002p0f && b[0]==-1.25);
    }
    begin(0);
    assert(cl_api_adjust(2,first,second,0.0f).status==2 && calls==2);
    assert(a[1]==0x1.000002p0f && b[0]==-1.25);
    begin(0);
    struct cl_result_adjust adjusted=cl_api_adjust(2,first,second,0.5f);
    assert(!adjusted.status && adjusted.value==0x1.000002p-1f);
    assert(a[0]==1 && a[1]==adjusted.value && b[0]==-0.625 && b[1]==4);

    begin(0);
    assert(cl_api_create(1,101).status==1 && !calls);
    begin(1);
    struct cl_result_create bad=cl_api_create(3,8);
    assert(bad.status==3 && !bad.data && !bad.value);
    begin(0);
    struct cl_result_create x=cl_api_create(1048576,73);
    struct cl_result_create y=cl_api_create(2,42);
    assert(!x.status && !y.status && x.value==1048576 && y.value==2 && live==2);
    assert(x.data[0]==0 && x.data[1048575]==73 && y.data[0]==0 && y.data[1]==42);
    cl_heap_release(x.data);
    assert(y.data[1]==42);
    cl_heap_release(y.data);
    begin(0);
    struct cl_result_init empty=cl_api_init(0);
    assert(!empty.status && !empty.value && empty.data && live==1);
    cl_heap_release(empty.data);

    struct cl_arg_snapshot_1 src={b,2};
    for (unsigned i=1; i<=3; ++i) {
        begin(i);
        struct cl_result_snapshot result=cl_api_snapshot(2,src);
        assert(result.status==3 && !result.data && !result.value && calls==i);
    }
    begin(0);
    struct cl_result_snapshot d=cl_api_snapshot(2,src);
    assert(!d.status && d.value==2 && d.data[0]==0 && d.data[1]==-0.625 && live==1);
    assert(b[0]==-0.625 && b[1]==4);
    cl_heap_release_f64(d.data);
    begin(0);
    struct cl_result_paint p=cl_api_paint(7,-0x1p-149f);
    assert(!p.status && p.value==7 && p.data[0]==0 && p.data[6]==-0x1p-149f && live==1);
    cl_heap_release_f32(p.data);
    assert(!live);
    return 0;
}
