// data is a named output. Its storage is zeroed before entry.
// The caller receives the array. In ensures, result is its length.
intent Create(n:1..1048576, item:0..100, data[n]:0..100) -> heap data {
    uses [];
    updates data[n-1]=item;
    ensures result==n;
}
proc create implements Create {
    [data] assert data[0]==0;
    [data,n,item] data[n-1]=item;
    [data] return data;
}

intent Take(n:1..1048576, item:0..100) -> 0..100 {
    uses [Create];
    ensures result==item;
}
proc take implements Take {
    [n,item,create] var data[heap n]:0..100=create(n,item);
    [n] if (n>1) { [data] assert data[0]==0; }
    [data,n] var moved[move n]:0..100=data;
    [moved,n] var last=moved[n-1];
    [moved] release moved;
    [last] return last;
}

// A pre-reserved mapping is used directly. A failed reservation
// never calls create and leaves the fallback path available.
intent TryTake(n:1..1048576, room:1..1048576, item:0..100) -> 0..100 {
    uses [Create];
    ensures result==item;
}
proc tryTake implements TryTake {
    [reserve,n,room] if (reserve(n,room)) {
        [create,n,item] var ready[heap n]:0..100=create(n,item);
        [ready,n] return ready[n-1];
    }
    [item] return item;
}
