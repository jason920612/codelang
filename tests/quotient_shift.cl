// Both the scale and offset are signed. An exact offset can cross zero.
intent ShiftByThree<i64>(n:-1152921504606846976..1152921504606846972) ->
        -1152921504606846973..1152921504606846975 {
    uses [];
    ensures result==n+3;
}
proc shiftByThree implements ShiftByThree {
    [n] var value=n*8+24;
    [value] assert value%8==0;
    [value] return value/8;
}

// Match a nonconstant negative divisor by the value saved on this path.
// A sum can commute. A difference must keep the product on its left.
intent ShiftByUnit<i64>(n:-1000..1000, d:-100..-2) -> -999..1001 {
    uses [];
    ensures result==n+1;
}
proc shiftByUnit implements ShiftByUnit {
    [d,n] var product=d*n;
    [product,d] var left=product-d;
    [d,product] var right=d+product;
    [left,d,n] assert left/d==n-1;
    [left,d] assert left%d==0;
    [right,d] assert right%d==0;
    [right,d] return right/d;
}

intent NegativeScale<i64>(x:-1000..1000) -> -1002..998 {
    uses [];
    ensures result==x-2;
}
proc negativeScale implements NegativeScale {
    [x] var scaled=12+x*(-6);
    [scaled] assert scaled%(-6)==0;
    [scaled] return scaled/(-6);
}

// A positive product with a small positive residual and a negative
// product with a small negative residual use truncation toward zero.
intent SignedResidual<i64>(m:0..100, r:1..7) -> 0..100 {
    uses [];
    ensures result==m;
}
proc signedResidual implements SignedResidual {
    [m,r] var positive=m*8+r;
    [m,r] var negative=m*(-8)-r;
    [positive,r] assert positive%8==r;
    [negative,r] assert negative%(-8)== -r;
    [negative,m] assert negative/(-8)==m;
    [positive] return positive/8;
}

// Preserve a tighter bound on the dividend even if the saved factor
// keeps its full range. A speculative shift must never overflow.
intent GuardValue<i64>(n:0..1152921504606846974) -> 0..11 {
    uses [];
    ensures result==(n*8>80 ? 0 : (n*8+8)/8);
}
proc guardValue implements GuardValue {
    [n] var p=n*8;
    [p] if(p>80){ [] return 0; }
    [p] return (p+8)/8;
}

intent GuardOuter<i64>(n:0..9223372036854775807) -> 0..9223372036854775807 {
    uses [];
    ensures result==(n*(-1)<= -9223372036854775807 ? 0 : (n*(-1)-1)/(-1));
}
proc guardOuter implements GuardOuter {
    [n] var p=n*(-1);
    [p] if(p<= -9223372036854775807){ [] return 0; }
    [p] return (p-1)/(-1);
}

// MIN/-1 would overflow for the offset by itself. The original
// dividend never reaches MIN, so its division remains defined.
intent MinOffset<i64>(n:-5..-1) -> 9223372036854775803..9223372036854775807 {
    uses [];
    ensures result==(n*(-1)+(-9223372036854775808))/(-1);
}
proc minOffset implements MinOffset {
    [n] var combined=n*(-1)+(-9223372036854775808);
    [combined] return combined/(-1);
}
