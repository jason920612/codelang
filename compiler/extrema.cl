// Equal symbolic operands make a square. Clamp the lower bound only
// after checking all endpoint products for signed overflow.
intent ProductFloor<i64>(prior: -9223372036854775808..9223372036854775807, same: 0..1)
    -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == (same == 1 && prior < 0 ? 0 : prior);
}
proc productFloor implements ProductFloor {
    [same] if (same == 0) { [prior] return prior; }
    [prior] return prior > 0 ? prior : 0;
}

// Equal coefficients fix a-b. Opposite coefficients fix a+b.
// Use the original affine constants even if guards narrowed the intervals.
intent ProductSpan<i64>(first: -18014398509481984..18014398509481984,
                        second: -18014398509481984..18014398509481984,
                        side: -1..1) -> 0..36028797018963968 {
    uses [Absolute];
    requires side != 0;
    ensures result == (side < 0 ?
        (first - second < 0 ? -(first - second) : first - second) :
        (first + second < 0 ? -(first + second) : first + second));
}
proc productSpan implements ProductSpan {
    [side] if (side < 0) { [abs,first,second] return abs(first - second); }
    [abs,first,second] return abs(first + second);
}

// floor(m^2/4) for integer m, without computing a square. The sentinel
// means the extremum is too large to justify clipping either endpoint.
intent ProductPeak<i64>(m: 0..36028797018963968) -> -1..9223372033963249500 {
    uses [];
    ensures result == (m > 6074000999 ? -1 : (m / 2) * ((m + 1) / 2));
}
proc productPeak implements ProductPeak {
    [m] if (m >= 6074001000) { [] return -1; }
    [m] return ((m + 1) / 2) * (m / 2);
}

// A negative peak gives no evidence. Only the selected end may change.
intent ProductClip<i64>(lowerCell[1]: -9223372036854775808..9223372036854775807,
                        upperCell[1]: -9223372036854775808..9223372036854775807,
                        side: -1..1, bound: -1..9223372033963249500) -> 0..0 {
    uses [Maximum,Minimum];
    updates lowerCell[0] = (side < 0 && bound >= 0 && lowerCell[0] < -bound ? -bound : lowerCell[0]);
    updates upperCell[0] = (side > 0 && bound >= 0 && upperCell[0] > bound ? bound : upperCell[0]);
    ensures result == 0;
}
proc productClip implements ProductClip {
    [lowerCell,side,bound,max] lowerCell[0] = side < 0 && bound >= 0 ? max(lowerCell[0],-bound) : lowerCell[0];
    [upperCell,side,bound,min] upperCell[0] = side > 0 && bound >= 0 ? min(upperCell[0],bound) : upperCell[0];
    [] return 0;
}

// On a nonzero divisor interval, the smaller endpoint magnitude minus
// one is the largest magnitude strictly below every possible divisor.
// Compare against that limit directly, never negating INT64_MIN.
intent RemainderIsInput<i64>(left: -9223372036854775808..9223372036854775807,
    right: -9223372036854775808..9223372036854775807, limit: 0..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (left >= -limit && right <= limit ? 1 : 0);
}
proc remainderIsInput implements RemainderIsInput {
    [right,limit] if (right > limit) { [] return 0; }
    [left,limit] return left < -limit ? 0 : 1;
}

// A signed remainder lies between the dividend and zero. Its magnitude
// also cannot exceed the largest possible divisor magnitude minus one.
intent RemainderEdge<i64>(endpoint: -9223372036854775808..9223372036854775807,
    limit: 0..9223372036854775807, upperEdge: 0..1) -> -9223372036854775807..9223372036854775807 {
    uses [];
    ensures result == (upperEdge == 1 ?
        (endpoint > limit ? limit : endpoint < 0 ? 0 : endpoint) :
        (endpoint < -limit ? -limit : endpoint > 0 ? 0 : endpoint));
}
proc remainderEdge implements RemainderEdge {
    [upperEdge] if (upperEdge == 0) {
        [endpoint] if (endpoint >= 0) { [] return 0; }
        [endpoint,limit] return endpoint < -limit ? -limit : endpoint;
    }
    [endpoint] if (endpoint <= 0) { [] return 0; }
    [endpoint,limit] return endpoint > limit ? limit : endpoint;
}

// A numeric leaf with one or more minus signs must survive the first
// negation even when an even number of signs would restore its value.
// Zero cannot cancel a product and also marks an invalid coefficient.
intent SignedCoefficient<i64>(value: -9223372036854775808..9223372036854775807,
    signs: 0..64, wideMode: 0..1) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == (wideMode == 0 && (value < -2147483648 || value > 2147483647) ? 0 :
        signs == 0 ? value : value == -9223372036854775808 || wideMode == 0 && value == -2147483648
        ? 0 : signs % 2 == 1 ? -value : value);
}
proc signedCoefficient implements SignedCoefficient {
    [wideMode,value] if (wideMode == 0 && (value < -2147483648 || value > 2147483647)) { [] return 0; }
    [signs] if (signs == 0) { [value] return value; }
    [value,wideMode] if (value == -9223372036854775808 || wideMode == 0 && value == -2147483648) { [] return 0; }
    [signs,value] return signs % 2 == 1 ? -value : value;
}
