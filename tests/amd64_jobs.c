// Optional Linux pthread caller. The compiler and libraries are built
// independently by clself. No C toolchain is required for those builds.
#define _POSIX_C_SOURCE 200809L
#include "../tools/codelang.h"
#include <assert.h>
#include <dlfcn.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

enum { points = 262147 };
enum { start, stop, arrive, join, read_scene, drop };
enum { normal, cancel, failure };
static cl_entry gate, vertex;
static double input[points][3], reference[points][3], staging[points][3];
static const double affine[12] = {0,-1,0,3, 1,0,0,4, 0,0,1,5};
static atomic_int stopped, first;

static int transition(cl_slot *group,int op,int lane,int ok) {
    group[5].integer=op;
    group[6].integer=lane;
    group[7].integer=ok;
    assert(gate(1,18,group)==CL_OK);
    return group[17].integer;
}
struct lane {
    int lo, hi, ticket, mode, done;
    double (*out)[3];
};
static void *run(void *arg) {
    struct lane *lane=arg;
    cl_slot cells[23]={0};
    cells[0].integer=lane->ticket;
    cells[1].integer=lane->lo;
    cells[2].integer=lane->hi;
    memcpy(cells+4,affine,sizeof affine);
    for (int i=lane->lo;i<lane->hi;i++) {
        if (atomic_load(&stopped)) return NULL;
        cells[3].integer=i;
        memcpy(cells+16,input[i],sizeof input[i]);
        if (lane->mode==failure && i==points/2) cells[16].real=NAN;
        int code=vertex(1,23,cells);
        if (code!=CL_OK) {
            assert(lane->mode==failure && code==CL_RANGE);
            atomic_store(&stopped,1);
            return NULL;
        }
        memcpy(lane->out[i],cells+19,sizeof lane->out[i]);
        if (lane->mode==cancel && i==0) {
            atomic_store(&first,1);
            while (!atomic_load(&stopped)) sched_yield();
            return NULL;
        }
    }
    lane->done=1;
    return NULL;
}
static double elapsed(void) {
    struct timespec time;
    assert(clock_gettime(CLOCK_MONOTONIC,&time)==0);
    return time.tv_sec*1000.0+time.tv_nsec/1.0e6;
}
static double batch(int workers,int mode,double (*out)[3],double (**scene)[3]) {
    pthread_t threads[4];
    struct lane lanes[4];
    cl_slot group[18]={0};
    double before=elapsed();
    atomic_store(&first,0);
    atomic_store(&stopped,0);
    for (int i=0;i<4;i++) {
        int lo=i>=workers ? points : points*i/workers;
        int hi=i>=workers ? points : points*(i+1)/workers;
        lanes[i]=(struct lane){lo,hi,0,mode,i>=workers,out};
        group[8+i].integer=lo;
        group[12+i].integer=hi;
    }
    group[16].integer=points;
    int ticket=transition(group,start,0,1);
    assert(ticket==1);
    for (int i=0;i<workers;i++) {
        lanes[i].ticket=ticket;
        assert(pthread_create(&threads[i],NULL,run,lanes+i)==0);
    }
    if (mode==cancel) {
        while (!atomic_load(&first)) {
            assert(elapsed()-before<10000);
            sched_yield();
        }
        assert(transition(group,stop,0,1)==2);
        atomic_store(&stopped,1);
    }
    for (int i=0;i<workers;i++) assert(pthread_join(threads[i],NULL)==0);
    for (int i=0;i<4;i++) transition(group,arrive,i,lanes[i].done);
    int phase=transition(group,join,0,1);
    if (phase==3) {
        assert(mode==normal && transition(group,read_scene,0,1)==3);
        *scene=out;
    } else assert(phase==4 && mode!=normal);
    assert(transition(group,drop,0,1)==5);
    return elapsed()-before;
}
int main(int argc,char **argv) {
    assert(argc==3);
    void *a=dlopen(argv[1],RTLD_NOW), *b=dlopen(argv[2],RTLD_NOW);
    assert(a && b);
    gate=(cl_entry)dlsym(a,"jobGate");
    vertex=(cl_entry)dlsym(b,"jobVertex");
    assert(gate && vertex);
    cl_slot cells[23]={0};
    cells[0].integer=1;
    cells[1].integer=2;
    cells[2].integer=4;
    cells[3].integer=4;
    assert(vertex(1,23,cells)==CL_PRECONDITION);
    cells[3].integer=1;
    assert(vertex(1,23,cells)==CL_PRECONDITION);
    for (int i=0;i<points;i++) {
        input[i][0]=i;
        input[i][1]=i%257;
        input[i][2]= -i;
    }
    double (*scene)[3]=NULL;
    double one=batch(1,normal,reference,&scene);
    assert(scene==reference);
    batch(4,cancel,staging,&scene);
    assert(scene==reference);
    batch(4,failure,staging,&scene);
    assert(scene==reference);
    double four=batch(4,normal,staging,&scene);
    assert(scene==staging && memcmp(reference,staging,sizeof reference)==0);
    for (int i=0;i<points;i++) {
        assert(scene[i][0]==3-i%257 && scene[i][1]==4+i && scene[i][2]==5-i);
    }
    printf("%d vertices, 1 worker %.2f ms, 4 workers %.2f ms. pthread comparison, cancellation and failure passed\n",points,one,four);
    assert(dlclose(b)==0 && dlclose(a)==0);
    return 0;
}
