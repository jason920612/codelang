// The last parameter of Seed is its only writable view. In a heap
// initializer the caller provides the destination directly.
intent Seed(n:1..1048576, item:0..100, data[n]:0..100) -> 0..0 {
    uses [];
    updates data[n-1]=item;
    ensures result==0;
}
proc seed implements Seed {
    [data,n,item] data[n-1]=item;
    [] return 0;
}

// A failed reservation skips construction and preserves the fallback.
intent Make(n:1..1048576, item:0..100) -> 0..100 {
    uses [Seed];
    ensures result==item;
}
proc make implements Make {
    [reserve,n] if (reserve(n)) {
        [n,item,seed] var data[heap n]:0..100=seed(n,item);
        [n] if (n>1) { [data] assert data[0]==0; }
        [data,n] var next[move n]:0..100=data;
        [next,n] return next[n-1];
    }
    [item] return item;
}

// Whole-view updates also start with zero-filled storage.
intent Fill(n:0..1048576, data[n]:0..100) -> 0..0 {
    uses [];
    updates data[each]=100-data[each];
    ensures result==0;
}
proc fill implements Fill {
    [] var each:0..1048576=0;
    [each,n] while (each<n)
        invariant [each,n] each<=n;
        decreases [n,each] n-each;
    {
        [each,data] data[each]=100-data[each];
        [each] each=each+1;
    }
    [] return 0;
}
intent Last(n:0..1048576) -> 0..100 {
    uses [Fill];
    ensures result==(n==0 ? 0 : 100);
}
proc last implements Last {
    [fill,n] var data[heap n]:0..100=fill(n);
    [n] if (n==0) { [] return 0; }
    [data,n] return data[n-1];
}
