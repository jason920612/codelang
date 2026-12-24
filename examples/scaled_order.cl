// Both products and both sums must fit before the comparison can be reduced.
// The same positive factor and fixed offset preserve strict order.
intent ComesFirst<i64>(first: -1000000000..1000000000, second: -1000000000..1000000000,
                       scale: 1..1000000000) -> 0..1 {
    uses [];
    ensures result == (first < second ? 1 : 0);
}
fn comesFirst implements ComesFirst {
    return [first,scale,second] = (first * scale + 7) < (7 + scale * second) ? 1 : 0;
}

// A negative scale reverses strict order, including when the compared
// products are saved before the guard establishes the factor's sign.
intent Descending<i64>(x: -1000000000..1000000000, y: -1000000000..1000000000,
                       scale: -1000000000..1000000000) -> 0..1 {
    uses [];
    ensures result == (scale < 0 && x < y ? 1 : 0);
}
proc descending implements Descending {
    [x,scale] var first = x * scale;
    [scale,y] var second = scale * y;
    [scale,first,second] return scale < 0 && first > second ? 1 : 0;
}

// The rank decreases by k each step. A zero factor would make it constant.
intent Countdown<i64>(n: 0..1000000000, k: 1..1000000000) -> 0..1000000000 { uses []; ensures result == 0; }
proc countdown implements Countdown {
    [n] var w: 0..1000000000 = n;
    [w] while (w > 0) invariant [w] w >= 0; decreases [w,k] w * k; { [w] w = w - 1; }
    [w] return w;
}
