// Reserve room for two batches. Only the first n cells can be read
// until the second batch is accepted. Equal capacities reuse the mapping.
intent Batch(n:1..1048576, count:1..1048576, capacity:1..1048576, item:0..98) -> -1..100 {
    uses [];
    requires n<count && count<=capacity;
    allows result==-1 || result==item+2;
}
proc batch implements Batch {
    [reserve,n,capacity] if (reserve(n,capacity)) {
        [n] var first[heap n]:0..100=0;
        [first,n,item] first[n-1]=item;
        [first,n] var saved[move n]:0..100=first;
        [reserve,saved,count,capacity] if (reserve(saved,count,capacity)) {
            [saved,count] var next[move count]:0..100=saved;
            [next,n] assert next[n]==0;
            [next,count,n] next[count-1]=next[n-1]+2;
            [next,count] return next[count-1];
        }
        // With enough space this fallback must be unreachable.
        [saved,n] return saved[n-1];
    }
    [] return -1;
}

// A different capacity may require a new mapping. A failed request
// leaves the original last item readable.
intent Resize<i64>(n:1..1048576, oldCap:1..1048576, m:0..1048576,
    newCap:0..9223372036854775807, item:0..98) -> -1..100 {
    uses [];
    requires n<=oldCap;
    allows result==-1 || result==item || result==item+2;
}
proc resize implements Resize {
    [reserve,n,oldCap] if (reserve(n,oldCap)) {
        [n] var a[heap n]:0..100=0;
        [a,n,item] a[n-1]=item;
        [reserve,a,m,newCap] if (reserve(a,m,newCap)) {
            [a,m] var b[move m]:0..100=a;
            [m,n,newCap,oldCap] assert n<=m && m<=newCap && oldCap<=newCap && newCap<=1048576;
            [m,n] if (m>n) { [b,n] assert b[n]==0; }
            [b,n] return b[n-1]+2;
        }
        [a,n] return a[n-1];
    }
    [] return -1;
}
