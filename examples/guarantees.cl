// The caller can use the order guarantees without inlining the maximum.
intent Larger(a: 0..100, b: 0..100) -> 0..100 {
    uses [];
    ensures result >= a && b <= result && (result == a || result == b);
}
fn larger implements Larger {
    return [a,b] = a >= b ? a : b;
}
intent Gap(x: 0..100, y: 0..100) -> 0..100 {
    uses [Larger];
    allows result + x >= y;
}
fn gap implements Gap {
    let bound [larger,x,y] = larger(x,y);
    return [bound,x] = bound - x;
}
