// Signed 64-bit arithmetic used by the symbolic checker. The result
// of comparing two endpoints never requires subtracting one from the other.
intent Minimum<i64>(a: -9223372036854775808..9223372036854775807, b: -9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == (a <= b ? a : b);
}
fn min implements Minimum {
    return [a,b] = b < a ? b : a;
}

intent Maximum<i64>(a: -9223372036854775808..9223372036854775807, b: -9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == (a >= b ? a : b);
}
fn max implements Maximum {
    return [a,b] = b > a ? b : a;
}

intent CompareEndpoints<i64>(a: -9223372036854775808..9223372036854775807, b: -9223372036854775808..9223372036854775807) -> -1..1 {
    uses [];
    ensures result == (a < b ? -1 : a == b ? 0 : 1);
}
fn orderSign implements CompareEndpoints {
    return [a,b] = b < a ? 1 : b > a ? -1 : 0;
}

intent Sign<i64>(x: -9223372036854775808..9223372036854775807) -> -1..1 {
    uses [CompareEndpoints];
    ensures result == (x == 0 ? 0 : x < 0 ? -1 : 1);
}
fn sign implements Sign {
    return [orderSign,x] = orderSign(x,0);
}

// The negation of the minimum integer is not representable. Only bounded
// affine coefficients use abs. Remainders have a separate, total bound.
intent Absolute<i64>(x: -9223372036854775807..9223372036854775807) -> 0..9223372036854775807 {
    uses [];
    ensures result == (x < 0 ? -x : x);
}
fn abs implements Absolute {
    return [x] = x >= 0 ? x : -x;
}

intent RemainderBound<i64>(t: -9223372036854775808..9223372036854775807) -> -1..9223372036854775807 {
    uses [];
    ensures result == (t < 0 ? -(t + 1) : t - 1);
}
fn remainderBound implements RemainderBound {
    return [t] = t >= 0 ? t - 1 : -(t + 1);
}

intent AffineBox<i64>(a: -9223372036854775808..9223372036854775807, b: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (a >= -9007199254740992 && b <= 9007199254740992 ? 1 : 0);
}
fn smallBox implements AffineBox {
    return [a,b] = a < -9007199254740992 || b > 9007199254740992 ? 0 : 1;
}

intent JsonStringRequired<i64>(x: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (-9007199254740991 <= x && x <= 9007199254740991 ? 0 : 1);
}
fn quoteInteger implements JsonStringRequired {
    return [x] = x < -9007199254740991 || x > 9007199254740991 ? 1 : 0;
}

// The bounds below use truncation towards zero. Each guarded subtraction
// and division must itself be safe for every input in the chosen branch.
intent AdditionFits<i64>(a: -9223372036854775808..9223372036854775807, b: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (b > 0 ? (a <= 9223372036854775807 - b ? 1 : 0) :
                       b < 0 ? (a >= -9223372036854775808 - b ? 1 : 0) : 1);
}
proc additionFits implements AdditionFits {
    [b,a] if (b < 0 && a < -9223372036854775808 - b) { [] return 0; }
    [b,a] if (b > 0 && a > 9223372036854775807 - b) { [] return 0; }
    [] return 1;
}

intent SubtractionFits<i64>(a: -9223372036854775808..9223372036854775807, b: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (b > 0 ? (a >= -9223372036854775808 + b ? 1 : 0) :
                       b < 0 ? (a <= 9223372036854775807 + b ? 1 : 0) : 1);
}
proc subtractionFits implements SubtractionFits {
    [b,a] if (b < 0 && a > 9223372036854775807 + b) { [] return 0; }
    [b,a] if (b > 0 && a < -9223372036854775808 + b) { [] return 0; }
    [] return 1;
}

intent ProductFits<i64>(a: -9223372036854775808..9223372036854775807, b: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (a == 0 ? 1 :
        a > 0 ? (b > 0 ? (a <= 9223372036854775807 / b ? 1 : 0) : (b >= -9223372036854775808 / a ? 1 : 0)) :
                (b > 0 ? (a >= -9223372036854775808 / b ? 1 : 0) : (b >= 9223372036854775807 / a ? 1 : 0)));
}
proc productFits implements ProductFits {
    [a] if (a < 0) {
        [b] if (b > 0) { [a,b] return a < -9223372036854775808 / b ? 0 : 1; }
        [a,b] return b < 9223372036854775807 / a ? 0 : 1;
    }
    [a] if (a > 0) {
        [b] if (b > 0) { [a,b] return a > 9223372036854775807 / b ? 0 : 1; }
        [a,b] return b < -9223372036854775808 / a ? 0 : 1;
    }
    [] return 1;
}

// Accumulate the magnitude as a non-positive integer. A positive result
// signals an invalid digit at this position. Only a negative literal may
// use the extra unit of magnitude at the lower endpoint.
intent DecimalStep<i64>(x: -9223372036854775808..0, d: 0..9, neg: 0..1) -> -9223372036854775808..1 {
    uses [];
    ensures result == (x < -922337203685477580 ? 1 :
        x == -922337203685477580 && d >= 8 ?
        (d == 8 && neg == 1 ? -9223372036854775808 : 1) : x * 10 - d);
}
proc decimalStep implements DecimalStep {
    [x] if (x < -922337203685477580) { [] return 1; }
    [x,d] if (x == -922337203685477580 && d > 7) {
        [neg,d] if (neg == 0 || d == 9) { [] return 1; }
        [] return -9223372036854775808;
    }
    [x,d] return x * 10 - d;
}
