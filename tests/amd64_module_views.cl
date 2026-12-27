// Read-only loans may overlap. Each one uses its own length argument.
intent Ends(n:1..1048576, a[n]:0..100, m:1..1048576, b[m]:0..100) -> 0..200 {
    uses [];
    ensures result==a[n-1]+b[0];
}
proc ends implements Ends {
    [a,n,b] return a[n-1]+b[0];
}

// Only the fixed array needs a result field. The dynamic write is
// visible to the caller after all inputs and the precondition pass.
intent Assign<i64>(pair[2]:0..100, n:1..10, dest[n]:0..100, x:0.0..2.0) -> 0.0..2.0 {
    uses [];
    requires x>=1.0;
    updates dest[n-1]=pair[0];
    updates pair[1]=pair[0];
    ensures result==x;
}
proc assign implements Assign {
    [dest,n,pair] dest[n-1]=pair[0];
    [pair] pair[1]=pair[0];
    [x] return x;
}
