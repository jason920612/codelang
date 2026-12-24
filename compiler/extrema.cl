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

// A positive lower limit or negative upper limit means there is no
// certificate on that side yet. A fixed sum/difference supplies one
// side. A partial multiple is safe on both sides. The third cell
// accumulates the safety of all four corners.
intent BeginProduct<i64>(limits[3]: -9223372036854775808..9223372036854775807, covered: -1..2) -> 0..0 {
    uses [];
    updates limits[0] = covered == -1 || covered == 2 ? -9223372036854775808 : 1;
    updates limits[1] = covered > 0 ? 9223372036854775807 : -1;
    updates limits[2] = 1;
    ensures result == 0;
}
proc beginProduct implements BeginProduct {
    [limits,covered] limits[0] = covered == 2 || covered < 0 ? -9223372036854775808 : 1;
    [limits,covered] limits[1] = covered <= 0 ? -1 : 9223372036854775807;
    [limits] limits[2] = 1;
    [] return 0;
}

// The comparison is x versus n/d. A negative divisor reverses
// its direction. Unknown (3) never becomes a usable relation.
intent GuardDirection(sense: -1..1, cmp: -2..3) -> -2..3 {
    uses [];
    ensures result == (sense == 0 || cmp == 3 ? 3 : sense < 0 ? -cmp : cmp);
}
proc guardDirection implements GuardDirection {
    [cmp,sense] if (cmp == 3 || sense == 0) { [] return 3; }
    [cmp,sense] return cmp*sense;
}

// q = n/d truncates toward zero, so q*d lies between n and zero.
// The sign of d determines whether x compared to q bounds the low
// or high end of x*d. A strict gap is worth at least one integer.
intent LimitProduct<i64>(limits[3]: -9223372036854775808..9223372036854775807,
    numerLo: -9223372036854775808..9223372036854775807, numerHi: -9223372036854775808..9223372036854775807,
    way: -2..3) -> 0..0 {
    uses [];
    updates limits[0] = way == 3 || way < 0 ? limits[0] :
        limits[0] > 0 || limits[0] < (numerLo >= 0 ? 0 : way == 1 ? numerLo+1 : numerLo) ?
        (numerLo >= 0 ? 0 : way == 1 ? numerLo+1 : numerLo) : limits[0];
    updates limits[1] = way == 3 || way > 0 ? limits[1] :
        limits[1] < 0 || limits[1] > (numerHi <= 0 ? 0 : way == -1 ? numerHi-1 : numerHi) ?
        (numerHi <= 0 ? 0 : way == -1 ? numerHi-1 : numerHi) : limits[1];
    ensures result == 0;
}
proc limitProduct implements LimitProduct {
    [limits] var bottom = limits[0];
    [limits] var ceiling = limits[1];
    [way] if (way != 3) {
        [way] if (way >= 0) {
            [numerLo,way] var lowEnd = numerLo >= 0 ? 0 : way == 1 ? numerLo+1 : numerLo;
            [bottom,lowEnd] if (bottom > 0 || bottom < lowEnd) { [lowEnd] bottom = lowEnd; }
        }
        [way] if (way <= 0) {
            [numerHi,way] var highEnd = numerHi <= 0 ? 0 : way == -1 ? numerHi-1 : numerHi;
            [ceiling,highEnd] if (ceiling < 0 || ceiling > highEnd) { [highEnd] ceiling = highEnd; }
        }
    }
    [limits,bottom] limits[0] = bottom;
    [limits,ceiling] limits[1] = ceiling;
    [] return 0;
}

// Check before multiplying, including MIN times -1. A saturated
// endpoint encloses feasible products only when the corresponding
// side is certified. Failure on any corner persists across the rest.
intent ProductEnd<i64>(safe[1]: 0..1, lowerGuard: -9223372036854775808..1,
                       upperGuard: -1..9223372036854775807,
                       x: -9223372036854775808..9223372036854775807, y: -9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [ProductFits];
    updates safe[0] = x == 0 ? safe[0] : x > 0 ? (y > 0 ?
        (x <= 9223372036854775807/y || upperGuard >= 0 ? safe[0] : 0) :
        (y >= -9223372036854775808/x || lowerGuard <= 0 ? safe[0] : 0)) : y > 0 ?
        (x >= -9223372036854775808/y || lowerGuard <= 0 ? safe[0] : 0) :
        (y >= 9223372036854775807/x || upperGuard >= 0 ? safe[0] : 0);
    ensures result == (x == 0 ? 0 : x > 0 ? (y > 0 ?
        (x <= 9223372036854775807/y ? x*y : 9223372036854775807) :
        (y >= -9223372036854775808/x ? x*y : -9223372036854775808)) : y > 0 ?
        (x >= -9223372036854775808/y ? x*y : -9223372036854775808) :
        (y >= 9223372036854775807/x ? x*y : 9223372036854775807));
}
proc productEnd implements ProductEnd {
    [productFits,x,y] if (productFits(x,y) == 1) {
        [safe] safe[0] = safe[0];
        [x,y] return x*y;
    }
    [x,y] if (x < 0 && y < 0 || x > 0 && y > 0) {
        [upperGuard,safe] safe[0] = upperGuard < 0 ? 0 : safe[0];
        [] return 9223372036854775807;
    }
    [lowerGuard,safe] safe[0] = lowerGuard > 0 ? 0 : safe[0];
    [] return -9223372036854775808;
}

// Intersect the corner enclosure with the certified sides. An
// unavailable side must not constrain the result.
intent IntersectProduct<i64>(lowerCell[1]: -9223372036854775808..9223372036854775807,
    upperCell[1]: -9223372036854775808..9223372036854775807, limits[3]: -9223372036854775808..9223372036854775807) -> 0..0 {
    uses [Maximum,Minimum];
    updates lowerCell[0] = limits[0] <= 0 && limits[0] > lowerCell[0] ? limits[0] : lowerCell[0];
    updates upperCell[0] = limits[1] >= 0 && limits[1] < upperCell[0] ? limits[1] : upperCell[0];
    ensures result == 0;
}
proc intersectProduct implements IntersectProduct {
    [lowerCell,limits,max] lowerCell[0] = limits[0] > 0 ? lowerCell[0] : max(limits[0],lowerCell[0]);
    [upperCell,limits,min] upperCell[0] = limits[1] < 0 ? upperCell[0] : min(limits[1],upperCell[0]);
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
