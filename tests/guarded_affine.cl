// The incoming i64 interval cannot be represented by one coefficient.
// After the guard both products must use the same scalar coordinate.
intent GuardedExtent<i64>(room:0..9223372036854775807) -> 0..8388616 {
    uses [];
    ensures result==(room>1048576 ? 0 : (room+1)*8);
}
proc guardedExtent implements GuardedExtent {
    [room] if (room>1048576) { [] return 0; }
    [room] return 8*room+8;
}

// A later branch may change bounds, but cannot change the basis of
// an earlier product. Both endpoints of the signed i32 box are live.
intent GuardedSigned<i64>(n:-9223372036854775808..9223372036854775807) -> -6442450944..6442450944 {
    uses [];
    ensures result==(n< -2147483648 || n>2147483647 ? 0 : (n+1)*3);
}
proc guardedSigned implements GuardedSigned {
    [n] if (n< -2147483648 || n>2147483647) { [] return 0; }
    [n] var product=3*n;
    [n] if (n<0) {
        [product,n] assert product+3==(n+1)*3;
    }
    [product] return product+3;
}

// Neither the view nor the singleton may cause two equal-width
// parameters to share a column. Their values remain independent.
intent GuardedPair<i64>(cell[1]:0..1, fixed:1..1,
        x:0..9223372036854775807, y:0..9223372036854775807) -> -120..122 {
    uses [];
    ensures result==(x>60 || y>60 ? 0 : 2*(x-y)+cell[0]+fixed);
}
proc guardedPair implements GuardedPair {
    [x,y] if (x>60 || y>60) { [] return 0; }
    [x,y,cell,fixed] return 2*x-2*y+cell[0]+fixed;
}

// Retain the comparison with the entire expression, including prior.
intent GuardedSpace<i64>(prior:0..1024, needed:0..9223372036854775807) -> -1..1024 {
    uses [];
    ensures result==(needed>1024-prior ? -1 : prior+needed);
}
proc guardedSpace implements GuardedSpace {
    [needed,prior] if (needed>1024-prior) { [] return -1; }
    [prior,needed] return prior+needed;
}

// The comparison was recorded before either scalar had a usable basis.
// Their new, independent coordinates alone cannot prove the lower bound.
intent GuardedDelta<i64>(x:0..9223372036854775807,y:0..9223372036854775807) -> 0..60 {
    uses [];
    ensures result==(x>y || x>60 || y>60 ? 0 : y-x);
}
proc guardedDelta implements GuardedDelta {
    [x,y] if (x>y || x>60 || y>60) { [] return 0; }
    [x,y] return y-x;
}

// The edge x<=y can precede the recovery of y's linear representation.
// A shifted endpoint must keep the same coefficients and sign.
intent GuardedLast<i64>(x:1..1048576, y:0..9223372036854775807) -> 0..1048575 {
    uses [];
    ensures result==(x>y || y>1048576 ? 0 : x-1);
}
proc guardedLast implements GuardedLast {
    [x,y] if (x>y || y>1048576) { [] return 0; }
    [x,y] assert x-1<y;
    [x,y] assert y>x-1;
    [x] return x-1;
}
