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
