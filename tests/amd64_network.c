// Optional Linux caller. All traffic stays on 127.0.0.1 using an OS-picked port.
#define _GNU_SOURCE
#include "../tools/codelang.h"
#include <arpa/inet.h>
#include <assert.h>
#include <dlfcn.h>
#include <errno.h>
#include <poll.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

enum { idle, listen_op, connect_op, accept_op, adopt, receive_op, send_op, cancel_op, close_op };
enum { again=-1, ended=-2, timeout=-3, cancelled=-4, failed=-5 };
typedef struct { int fd; cl_slot frame[6]; } channel;
static struct sockaddr_in local;
static cl_import_entry dispatch;
// This test has no concurrent callbacks. The binding is borrowed for one call.
static channel *current;
static int accepted=-1, calls, budget;
static unsigned char *payload;

static int result(int n) {
    if (n>=0) return n;
    if (errno==EAGAIN || errno==EWOULDBLOCK || errno==EINPROGRESS || errno==EALREADY) return again;
    return failed;
}
static int transfer(int state, int op, int length) {
    int fd=current->fd;
    socklen_t size=sizeof local;
    switch (op) {
        case listen_op:
            if (bind(fd,(struct sockaddr *)&local,size)<0 || listen(fd,4)<0) return failed;
            return result(getsockname(fd,(struct sockaddr *)&local,&size));
        case connect_op: {
            if (state==0) return result(connect(fd,(struct sockaddr *)&local,size));
            struct pollfd wait={fd,POLLOUT,0};
            int ready=poll(&wait,1,0);
            if (ready<0) return failed;
            if (!ready) return again;
            int error=0;
            size=sizeof error;
            if (getsockopt(fd,SOL_SOCKET,SO_ERROR,&error,&size)<0 || error) return failed;
            return 0;
        }
        case accept_op:
            accepted=accept4(fd,NULL,NULL,SOCK_NONBLOCK);
            return accepted<0 ? result(accepted) : 0;
        case adopt: return 0;
        case receive_op: {
            if (budget==timeout || budget==cancelled) return budget;
            int n=recv(fd,payload,length,0);
            return n==0 ? ended : result(n);
        }
        case send_op:
            if (!budget) return again;
            return result(send(fd,payload,budget<length ? budget : length,MSG_NOSIGNAL));
        case cancel_op: return cancelled;
        case close_op:
            current->fd=-1;
            return fd<0 ? 0 : result(close(fd));
        default: return failed;
    }
}
static int64_t tcp(const cl_slot *request,uint64_t n,cl_slot *reply,uint64_t capacity) {
    assert(current && n==5 && capacity==1);
    calls++;
    reply[0].integer=transfer(request[0].integer,request[3].integer,request[4].integer);
    return 1;
}
static int event(channel *ch,int op,unsigned char *data,int length,int allowance) {
    const cl_provider source={CL_PROVIDER_VERSION,1,"tcpStream",tcp};
    ch->frame[3].integer=op;
    ch->frame[4].integer=length;
    current=ch;
    payload=data;
    budget=allowance;
    int status=dispatch(2,6,ch->frame,&source);
    current=NULL;
    payload=NULL;
    if (status==CL_PRECONDITION) return -100;
    assert(status==CL_OK && !ch->frame[3].integer && !ch->frame[4].integer);
    return ch->frame[5].integer;
}
static channel fresh(void) {
    channel ch={0};
    ch.fd=socket(AF_INET,SOCK_STREAM|SOCK_NONBLOCK,0);
    assert(ch.fd>=0);
    return ch;
}
static channel pair(channel *server,channel *client) {
    int r;
    while ((r=event(client,connect_op,NULL,0,0))==again) usleep(100);
    assert(r==0);
    while ((r=event(server,accept_op,NULL,0,0))==again) usleep(100);
    assert(r==0 && accepted>=0);
    channel child={0};
    child.fd=accepted;
    accepted=-1;
    assert(event(&child,adopt,NULL,0,0)==0);
    return child;
}
static void pump(channel *client,channel *peer,unsigned char *input,unsigned char *output,int len,int credit) {
    int sent=client->frame[2].integer, got=peer->frame[1].integer;
    if (sent<len) {
        int n=event(client,send_op,input+sent,len-sent,credit);
        assert(n==again || (n>0 && n<=credit));
    }
    if (got<len) {
        int n=event(peer,receive_op,output+got,len-got>2 ? 2 : len-got,1);
        assert(n==again || n>0);
    }
}
int main(int argc,char **argv) {
    assert(argc==2);
    alarm(10);
    void *lib=dlopen(argv[1],RTLD_NOW);
    assert(lib);
    dispatch=(cl_import_entry)dlsym(lib,"socketEvent");
    assert(dispatch);
    local.sin_family=AF_INET;
    local.sin_addr.s_addr=htonl(INADDR_LOOPBACK);
    channel server=fresh(),slow=fresh(),fast=fresh();
    assert(event(&server,listen_op,NULL,0,0)==0);
    assert(event(&server,accept_op,NULL,0,0)==again);
    channel left=pair(&server,&slow),right=pair(&server,&fast);
    unsigned char a[79],b[]={0,255,8,7,0,9},x[79]={0},y[6]={0},byte;
    for (int i=0;i<79;i++) a[i]=(i*13)%256;
    assert(event(&left,receive_op,&byte,1,1)==again);
    assert(event(&left,receive_op,&byte,1,timeout)==timeout);
    while (slow.frame[2].integer<3) pump(&slow,&left,a,x,79,1);
    while (right.frame[1].integer<6) {
        pump(&slow,&left,a,x,79,0);
        pump(&fast,&right,b,y,6,2);
        assert(slow.frame[2].integer==3);
        usleep(100);
    }
    while (left.frame[1].integer<79) {
        pump(&slow,&left,a,x,79,3);
        usleep(100);
    }
    assert(!memcmp(a,x,79) && !memcmp(b,y,6));
    assert(event(&slow,close_op,NULL,0,0)==0);
    int r;
    while ((r=event(&left,receive_op,&byte,1,1))==again) usleep(100);
    assert(r==ended);
    assert(event(&right,receive_op,&byte,1,1)==again);
    assert(event(&right,receive_op,&byte,1,cancelled)==cancelled);
    int before=calls;
    assert(event(&right,send_op,&byte,1,1)==-100 && calls==before);
    channel *all[]={&server,&slow,&left,&fast,&right};
    for (int i=0;i<5;i++) assert(event(all[i],close_op,NULL,0,0)==0);
    assert(dlclose(lib)==0);
    puts("Linux TCP loopback, two concurrent clients, partial transfer, cancellation and close passed");
    return 0;
}
