/* Exercise the private Windows store in fresh processes. The row fixture
   is synthetic and never written to the filesystem. */
#define CLC_LOCAL_CACHE
#include "cl_runtime.h"

static int parse(unsigned char *bytes, size_t n) {
    store.old.pbData=bytes;
    store.old.cbData=(DWORD)n;
    store.count=0;
    return cache_parse();
}

static int rows(void) {
    static unsigned char bytes[CACHE_BYTES+1];
    const unsigned char first[]={2,'b',0,'k',0,'v',0};
    memcpy(bytes,first,sizeof first);
    for (size_t n=0;n<sizeof first;n++) if (parse(bytes,n)) return 1;
    if (!parse(bytes,sizeof first) || store.count!=1 || cache_parse()) return 2;
    for (size_t i=0;i<sizeof first;i++) {
        if (!first[i]) continue;
        bytes[i]=0;
        if (parse(bytes,sizeof first)) return 3;
        bytes[i]=first[i];
    }
    bytes[0]=CACHE_GROUPS;
    if (parse(bytes,sizeof first)) return 4;
    bytes[0]=first[0];
    memcpy(bytes+sizeof first,first,sizeof first);
    bytes[sizeof first+5]='w';
    if (parse(bytes,2*sizeof first)) return 5; /* same group and name */
    bytes[sizeof first+1]='a';
    if (!parse(bytes,2*sizeof first) || strcmp(store.rows[0].name,"a") ||
        strcmp(store.rows[0].data,"w") || memcmp(bytes,first,sizeof first)) return 6;

    memset(bytes,'v',sizeof bytes);
    memcpy(bytes,first,sizeof first-1);
    bytes[CACHE_BYTES-1]=0;
    if (!parse(bytes,CACHE_BYTES) || parse(bytes,CACHE_BYTES+1)) return 7;
    size_t used=0;
    for (int i=0;i<=CACHE_RECORDS;i++) {
        bytes[used++]=1;
        if (snprintf((char *)bytes+used,5,"%04d",i)!=4) return 8;
        used+=5;
        memcpy(bytes+used,"k\0v",4);
        used+=4;
        if (i+1==CACHE_RECORDS && (!parse(bytes,used) || store.count!=CACHE_RECORDS)) return 9;
    }
    return parse(bytes,used) ? 10 : 0;
}

/* Use one valid row at the threshold and at maximum capacity. Exercise
   the Windows APIs in memory and verify the exact bytes before indexing. */
static int snapshot(DWORD n,int compressed) {
    unsigned char *raw=store.next;
    memcpy(raw,"\2a\0k\0",5);
    memset(raw+5,'v',n-6);
    raw[n-1]=0;
    DATA_BLOB plain={n,raw},sealed={0};
    if (!cache_seal(plain,&sealed)) return 1;
    int ok=CryptUnprotectData(&sealed,NULL,&store.image,NULL,NULL,CRYPTPROTECT_UI_FORBIDDEN,&store.old);
    LocalFree(sealed.pbData);
    if (!ok || !store.old.cbData || (store.old.pbData[0]==0)!=compressed) return 2;
    if (compressed) {
        DATA_BLOB saved=store.old;
        if (saved.cbData<=5 || saved.cbData>=n) return 3;
        for (DWORD i=0;i<=5;i++) {
            store.old.cbData=i;
            if (cache_expand()) return 4;
        }
        store.old=saved;
        DWORD bad[]={0,4095,saved.cbData,CACHE_BYTES+1,n==4096 ? n+1 : n-1};
        for (size_t i=0;i<sizeof bad/sizeof bad[0];i++) {
            memcpy(saved.pbData+1,&bad[i],4);
            if (cache_expand() || store.old.pbData!=saved.pbData || store.old.cbData!=saved.cbData) return 5;
        }
        memcpy(saved.pbData+1,&n,4);
    }
    if (!cache_expand() || store.old.cbData!=n || memcmp(store.old.pbData,raw,n)) return 6;
    if (!cache_parse() || store.count!=1 || strcmp(store.rows[0].name,"a")) return 7;
    store.count=0;
    LocalFree(store.old.pbData);
    store.old=(DATA_BLOB){0};
    return 0;
}

int main(int argc,char **argv) {
    if (argc==2 && !strcmp(argv[1],"rows")) return rows();
    if (argc!=3) return 11;
    V opened=z_cacheOpen(cl_s(argv[2]));
    if (!strcmp(argv[1],"unknown"))
        return opened || store.next || z_cacheCommit() ? 12 : 0;
    if (!opened || !store.next) return 13;
    if (!strcmp(argv[1],"snapshot")) {
        int status=snapshot(4095,0);
        if (status) return 20+status;
        status=snapshot(4096,1);
        if (status) return 30+status;
        status=snapshot(CACHE_BYTES,1);
        return status ? 40+status : 0;
    }
    V a=cl_s("a"), b=cl_s("b"), k=cl_s("key"), v=cl_s("value");
    if (!strcmp(argv[1],"empty")) {
        z_cachePut(1,a,k,0);
        return !store.overflow || z_cacheCommit() ? 14 : 0;
    }
    if (!strcmp(argv[1],"first")) {
        z_cachePut(1,a,k,v);
        z_cachePut(1,b,k,v);
        return z_cacheCommit()!=1 || z_cacheCommit()!=0 ? 15 : 0;
    }
    if (z_cacheGet(1,a,k)!=v || z_cacheGet(1,b,k)!=v) return 16;
    z_cachePut(1,b,k,v);
    z_cachePut(1,a,k,v);
    if (z_cacheCommit()!=2 || z_cacheCommit()!=0) return 17;
    if (!strcmp(argv[1],"late-read")) z_cacheGet(1,a,k);
    if (!strcmp(argv[1],"late-write")) z_cachePut(1,a,k,v);
    return 0;
}
