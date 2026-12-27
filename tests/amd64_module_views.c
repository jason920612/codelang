/* Independent C11 caller. The module must check every loan before writing. */
#include "views_api.h"
#include <assert.h>

static long long full[1048576];

int main(void) {
    long long cells[]={-1,27,0,100,1,-2};
    struct cl_arg_reflect_1 part={cells+1,4};
    struct cl_result_reflect r=cl_api_reflect(4,part);
    assert(!r.status && r.value==4);
    assert(cells[0]==-1 && cells[1]==73 && cells[2]==100);
    assert(cells[3]==0 && cells[4]==99 && cells[5]==-2);
    assert(cl_api_reflect(3,part).status==1);
    assert(cl_api_reflect(-1,part).status==1);
    assert(cl_api_reflect(100001,part).status==1);
    cells[4]=101;
    assert(cl_api_reflect(4,part).status==1);
    assert(cells[1]==73 && cells[2]==100 && cells[3]==0 && cells[4]==101);
    part.data=0;
    assert(cl_api_reflect(4,part).status==1);
    assert(cl_api_reflect(0,part).status==1);
    part.length=0;
    r=cl_api_reflect(0,part);
    assert(!r.status && r.value==0);

    long long shared[]={17,18,42,43};
    struct cl_arg_mark_1 dest={shared,2};
    struct cl_arg_mark_2 src={shared+1,2};
    assert(cl_api_mark(2,dest,src).status==1);
    dest.data=shared+1;
    assert(cl_api_mark(2,dest,src).status==1);
    src.data=shared;
    assert(cl_api_mark(2,dest,src).status==1);
    assert(shared[0]==17 && shared[1]==18 && shared[2]==42 && shared[3]==43);
    dest.data=shared;
    src.data=shared+2;
    assert(!cl_api_mark(2,dest,src).status);
    assert(shared[0]==17 && shared[1]==42 && shared[2]==42 && shared[3]==43);

    struct cl_arg_ends_1 a={full,1048576};
    struct cl_arg_ends_3 b={full+2,3};
    full[1048575]=71;
    full[2]=29;
    struct cl_result_ends e=cl_api_ends(1048576,a,3,b);
    assert(!e.status && e.value==100);
    assert(cl_api_ends(1048576,a,2,b).status==1);

    struct cl_arg_assign_0 pair={{38,7}};
    struct cl_arg_assign_2 out={shared,3};
    assert(cl_api_assign(pair,3,out,3.0).status==1 && shared[2]==42);
    assert(cl_api_assign(pair,3,out,0.5).status==2 && shared[2]==42);
    struct cl_result_assign result=cl_api_assign(pair,3,out,1.5);
    assert(!result.status && result.value==1.5 && shared[2]==38);
    assert(pair.data[1]==7 && result.updated0.data[1]==38);
    return 0;
}
