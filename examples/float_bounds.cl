// All products and sums are evaluated in binary64, in source order.
intent LengthSquared<i64>(x:-10.0..10.0, y:-10.0..10.0, z:-10.0..10.0) -> 0.0..300.0 {
    uses [];
    ensures result==x*x + y*y + z*z;
}
fn lengthSquared implements LengthSquared {
    return [x,y,z] = x*x + y*y + z*z;
}

// The rounded shift is unique. The second condition bounds its observed
// change relative to x, including the rounding of the final subtraction.
intent Shift<i64>(x:-1.0..1.0) -> -2.0..2.0 {
    uses [];
    ensures result==x+0.01 &&
        result-x>=0.0099999999999998 && result-x<=0.0100000000000002;
}
fn shift implements Shift {
    return [x] = x+0.01;
}

// An explicit, reusable test of a rounded absolute difference.
// The input bounds guarantee that subtraction stays finite.
intent Within<i64>(value:-1.0e300..1.0e300, reference:-1.0e300..1.0e300,
        tolerance:0.0..1.0e300) -> 0..1 {
    uses [];
    ensures result==(value-reference>=-tolerance && value-reference<=tolerance ? 1 : 0);
}
fn within implements Within {
    let diff [value,reference] = value-reference;
    return [diff,tolerance] = diff>=-tolerance && diff<=tolerance ? 1 : 0;
}
