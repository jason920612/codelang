// Compare full-width signed measurements without subtracting endpoints.
intent Larger<i64>(a: -9223372036854775808..9223372036854775807,
                   b: -9223372036854775808..9223372036854775807)
    -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result >= a && b <= result && (result == a || result == b);
}
fn larger implements Larger {
    return [a,b] = a >= b ? a : b;
}

// The maximum must be one of the readings. An arbitrary upper bound
// would also permit returning the largest integer on every input.
intent Peak<i64>(x: -9223372036854775808..9223372036854775807,
                 y: -9223372036854775808..9223372036854775807,
                 z: -9223372036854775808..9223372036854775807)
    -> -9223372036854775808..9223372036854775807 {
    uses [Larger];
    ensures result >= x && result >= y && result >= z &&
        (result == x || result == y || result == z);
}
fn peak implements Peak {
    let high [larger,x,y] = larger(x,y);
    return [larger,high,z] = larger(high,z);
}

// Subgroups have independent public contracts. The final merge never
// examines how a group computed its maximum.
intent PeakFour<i64>(
    a: -9223372036854775808..9223372036854775807, b: -9223372036854775808..9223372036854775807,
    c: -9223372036854775808..9223372036854775807, d: -9223372036854775808..9223372036854775807)
    -> -9223372036854775808..9223372036854775807 {
    uses [Larger];
    ensures result >= a && result >= b && result >= c && result >= d &&
            (result == a || result == b || result == c || result == d);
}
fn peakFour implements PeakFour {
    let left [larger,a,b] = larger(a,b);
    let right [larger,c,d] = larger(c,d);
    return [larger,left,right] = larger(left,right);
}

intent PeakEight<i64>(
    a: -9223372036854775808..9223372036854775807, b: -9223372036854775808..9223372036854775807,
    c: -9223372036854775808..9223372036854775807, d: -9223372036854775808..9223372036854775807,
    e: -9223372036854775808..9223372036854775807, f: -9223372036854775808..9223372036854775807,
    g: -9223372036854775808..9223372036854775807, h: -9223372036854775808..9223372036854775807)
    -> -9223372036854775808..9223372036854775807 {
    uses [Larger,PeakFour];
    ensures result >= a && result >= b && result >= c && result >= d &&
             result >= e && result >= f && result >= g && result >= h &&
            (result == a || result == b || result == c || result == d ||
             result == e || result == f || result == g || result == h);
}
fn peakEight implements PeakEight {
    let left [peakFour,a,b,c,d] = peakFour(a,b,c,d);
    let right [peakFour,e,f,g,h] = peakFour(e,f,g,h);
    return [larger,left,right] = larger(left,right);
}

