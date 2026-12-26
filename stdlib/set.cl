// Store membership as the map value 0. A duplicate does not change
// the count or invalidate an iterator. Do not mix other map values in.
intent SetChange<i64>(n:1..1048576,cells[n]:0..4294967296,meta[2]:0..2147483647,
        key:0..1048575,present:0..1) -> -2..3 {
    uses [MapChange];
    updates cells[key<n ? key : 0]=key<n && cells[key]!=present && meta[1]<2147483647 &&
        (cells[key]==0 ? meta[0]<n : meta[0]>0 && meta[0]<=n) ? present : cells[key<n ? key : 0];
    updates meta[0]=key<n && cells[key]!=present && meta[1]<2147483647 &&
        (cells[key]==0 ? meta[0]<n : meta[0]>0 && meta[0]<=n) ?
        (present==0 ? meta[0]-1 : cells[key]==0 ? meta[0]+1 : meta[0]) : meta[0];
    updates meta[1]=key<n && cells[key]!=present && meta[1]<2147483647 &&
        (cells[key]==0 ? meta[0]<n : meta[0]>0 && meta[0]<=n) ? meta[1]+1 : meta[1];
    ensures result==(key>=n ? (present==0 ? 0 : -1) : cells[key]==present ? 0 :
        meta[1]==2147483647 || (cells[key]==0 ? meta[0]>=n : meta[0]==0 || meta[0]>n) ? -2 :
        present==0 ? 3 : cells[key]==0 ? 1 : 2);
}
proc setChange implements SetChange {
    [mapChange,n,cells,meta,key,present] var status=mapChange(n,cells[0,n],meta,key,present-1);
    [status] return status;
}

intent SetHas<i64>(n:1..1048576,cells[n]:0..4294967296,key:0..1048575) -> 0..1 {
    uses [MapGet];
    ensures result==(key<n && cells[key]>0 ? 1 : 0);
}
proc setHas implements SetHas {
    [mapGet,n,cells,key] var value=mapGet(n,cells[0,n],key);
    [value] return value<0 ? 0 : 1;
}

// A closed triangular row per larger endpoint. The smaller endpoint
// is the offset within that row. Self loops occupy the final slot.
intent EdgeKey(a:0..1446,b:0..1446) -> 0..1047627 {
    uses [];
    ensures result==(a<b ? b*(b+1)/2+a : a*(a+1)/2+b);
}
proc edgeKey implements EdgeKey {
    [a,b] return a<b ? b*(b+1)/2+a : a*(a+1)/2+b;
}
