// Direct-address keys. A cell stores the unsigned value plus one.
// Zero means absent. Keep meta[0] (count) and meta[1] (revision) with
// the table. Initially both arrays must be zero.
intent MapGet<i64>(n:1..1048576,cells[n]:0..4294967296,key:0..1048575) -> -1..4294967295 {
    uses [];
    ensures result==(key<n ? cells[key]-1 : -1);
}
proc mapGet implements MapGet {
    [key,n,cells] return key<n ? cells[key]-1 : -1;
}

// Pass -1 to remove. 0 unchanged, 1 inserted, 2 replaced, 3 removed,
// -1 needs growth, -2 exhausted revision or local count conflict.
intent MapChange<i64>(n:1..1048576,cells[n]:0..4294967296,meta[2]:0..2147483647,
        key:0..1048575,value:-1..4294967295) -> -2..3 {
    uses [];
    updates cells[key<n ? key : 0]=key<n && cells[key]!=value+1 && meta[1]<2147483647 &&
        (cells[key]==0 ? meta[0]<n : meta[0]>0 && meta[0]<=n) ? value+1 : cells[key<n ? key : 0];
    updates meta[0]=key<n && cells[key]!=value+1 && meta[1]<2147483647 &&
        (cells[key]==0 ? meta[0]<n : meta[0]>0 && meta[0]<=n) ?
        (value+1==0 ? meta[0]-1 : cells[key]==0 ? meta[0]+1 : meta[0]) : meta[0];
    updates meta[1]=key<n && cells[key]!=value+1 && meta[1]<2147483647 &&
        (cells[key]==0 ? meta[0]<n : meta[0]>0 && meta[0]<=n) ? meta[1]+1 : meta[1];
    ensures result==(key>=n ? (value+1==0 ? 0 : -1) : cells[key]==value+1 ? 0 :
        meta[1]==2147483647 || (cells[key]==0 ? meta[0]>=n : meta[0]==0 || meta[0]>n) ? -2 :
        value+1==0 ? 3 : cells[key]==0 ? 1 : 2);
}
proc mapChange implements MapChange {
    [key,n] var pos=key<n ? key : 0;
    [cells,pos] var old=cells[pos];
    [value] var word=value+1;
    [key,n,word,old,meta] var status=key>=n ? (word==0 ? 0 : -1) : old==word ? 0 :
        meta[1]==2147483647 || (old==0 ? meta[0]>=n : meta[0]==0 || meta[0]>n) ? -2 :
        word==0 ? 3 : old==0 ? 1 : 2;
    [cells,pos,status,word,old] cells[pos]=status>0 ? word : old;
    [meta,status] meta[0]=status==3 ? meta[0]-1 : status==1 ? meta[0]+1 : meta[0];
    [meta,status] meta[1]=status>0 ? meta[1]+1 : meta[1];
    [status] return status;
}

// A cursor is a saved revision and an ascending key. The first
// differing write invalidates it. Check the revision even at the end.
// -3 stale, -2 end, -1 hole, otherwise the unsigned value.
intent MapVisit<i64>(n:1..1048576,cells[n]:0..4294967296,meta[2]:0..2147483647,
        revision:0..2147483647,key:0..1048576) -> -3..4294967295 {
    uses [];
    ensures result==(revision!=meta[1] ? -3 : key>=n ? -2 : cells[key]-1);
}
proc mapVisit implements MapVisit {
    [revision,meta,key,n,cells] return revision!=meta[1] ? -3 : key>=n ? -2 : cells[key]-1;
}
