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

// A single contract selects both extrema for products and quotients.
// Grouping the four corners in pairs preserves ties at both extremes.
intent Hull<i64>(ends[2]: -9223372036854775808..9223372036854775807,
    a: -9223372036854775808..9223372036854775807, b: -9223372036854775808..9223372036854775807,
    c: -9223372036854775808..9223372036854775807, d: -9223372036854775808..9223372036854775807) -> 0..0 {
    uses [Minimum,Maximum];
    updates ends[0] = (a <= b ? a : b) <= (c <= d ? c : d) ? (a <= b ? a : b) : (c <= d ? c : d);
    updates ends[1] = (a >= b ? a : b) >= (c >= d ? c : d) ? (a >= b ? a : b) : (c >= d ? c : d);
    ensures result == 0;
}
proc hull implements Hull {
    [ends,min,a,b,c,d] ends[0] = min(min(a,b),min(c,d));
    [ends,max,a,b,c,d] ends[1] = max(max(a,b),max(c,d));
    [] return 0;
}

// Keep evidence separate from the numeric bounds. A certified lower
// bound can be positive, a certified upper bound can be negative, and
// MIN and MAX must still be distinguishable from missing evidence.
// A partial multiple lies between zero and its dividend. A fixed sum
// or difference with a representable peak supplies exactly one bound.
intent BeginProduct<i64>(limits[5]: -9223372036854775808..9223372036854775807, covered: -1..2,
    bound: -1..9223372033963249500, lowX: -9223372036854775808..9223372036854775807,
    highX: -9223372036854775808..9223372036854775807) -> 0..0 {
    uses [Minimum,Maximum];
    updates limits[0] = covered == 2 ? (lowX < 0 ? lowX : 0) :
        covered == -1 && bound >= 0 ? -bound : -9223372036854775808;
    updates limits[1] = covered == 2 ? (highX > 0 ? highX : 0) :
        covered == 1 && bound >= 0 ? bound : 9223372036854775807;
    updates limits[2] = 1;
    updates limits[3] = covered == 2 || covered == -1 && bound >= 0 ? 1 : 0;
    updates limits[4] = covered == 2 || covered == 1 && bound >= 0 ? 1 : 0;
    ensures result == 0;
}
proc beginProduct implements BeginProduct {
    [covered] if (covered == 2) {
        [limits,min,lowX] limits[0] = min(lowX,0);
        [limits,max,highX] limits[1] = max(highX,0);
        [limits] limits[3] = 1;
        [limits] limits[4] = 1;
    } else {
        [covered,bound] var lowerKnown = covered < 0 && bound >= 0 ? 1 : 0;
        [covered,bound] var upperKnown = covered > 0 && bound >= 0 ? 1 : 0;
        [limits,lowerKnown,bound] limits[0] = lowerKnown == 1 ? -bound : -9223372036854775808;
        [limits,upperKnown,bound] limits[1] = upperKnown == 1 ? bound : 9223372036854775807;
        [limits,lowerKnown] limits[3] = lowerKnown;
        [limits,upperKnown] limits[4] = upperKnown;
    }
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

// Bound the magnitude of any remainder. When the interval spans
// zero, guardDirection rejects the comparison. No radius is needed.
intent ProductRadius<i64>(dLo: -9223372036854775808..9223372036854775807,
    dHi: -9223372036854775808..9223372036854775807) -> 0..9223372036854775807 {
    uses [RemainderBound];
    ensures result == (dLo > 0 && dHi > 0 ? dHi-1 : dHi < 0 && dLo < 0 ? -(dLo+1) : 0);
}
proc productRadius implements ProductRadius {
    [dLo,dHi] if (dLo > 0 && dHi > 0) { [remainderBound,dHi] return remainderBound(dHi); }
    [dHi,dLo] if (dHi < 0 && dLo < 0) { [remainderBound,dLo] return remainderBound(dLo); }
    [] return 0;
}

// In a non-strict comparison q*d differs from n by at most radius.
// In a strict one the gap from q is at least one, hence the gap from
// q*d is at least |d|, strictly larger than the entire remainder.
// At MIN/MAX a strict comparison may be infeasible. Weaken to equality
// instead of forming a non-representable bound.
intent LowerProduct<i64>(limits[5]: -9223372036854775808..9223372036854775807,
    n: -9223372036854775808..9223372036854775807, radius: 0..9223372036854775807, way: -2..3) -> 0..0 {
    uses [WholeEdge,Maximum];
    updates limits[0] = way < 0 || way == 3 ? limits[0] :
        (way == 1 ? (n == 9223372036854775807 ? n : n+1) : (n <= 0 ? n : n <= radius ? 0 : n-radius)) > limits[0] ?
        (way == 1 ? (n == 9223372036854775807 ? n : n+1) : (n <= 0 ? n : n <= radius ? 0 : n-radius)) : limits[0];
    updates limits[3] = way >= 0 && way <= 2 ? 1 : limits[3];
    ensures result == 0;
}
proc lowerProduct implements LowerProduct {
    [limits] var priorEnd = limits[0];
    [limits] var certified = limits[3];
    [way] if (way >= 0 && way != 3) {
        [way,n,wholeEdge,radius] var candidate = way != 1 ? wholeEdge(n,radius,0) :
            n < 9223372036854775807 ? n+1 : n;
        [priorEnd,max,candidate] priorEnd = max(priorEnd,candidate);
        [] certified = 1;
    }
    [limits,priorEnd] limits[0] = priorEnd;
    [limits,certified] limits[3] = certified;
    [] return 0;
}

intent UpperProduct<i64>(limits[5]: -9223372036854775808..9223372036854775807,
    n: -9223372036854775808..9223372036854775807, radius: 0..9223372036854775807, way: -2..3) -> 0..0 {
    uses [WholeEdge,Minimum];
    updates limits[1] = way > 0 ? limits[1] :
        (way == -1 ? (n == -9223372036854775808 ? n : n-1) : (n >= 0 ? n : n >= -radius ? 0 : n+radius)) < limits[1] ?
        (way == -1 ? (n == -9223372036854775808 ? n : n-1) : (n >= 0 ? n : n >= -radius ? 0 : n+radius)) : limits[1];
    updates limits[4] = way <= 0 ? 1 : limits[4];
    ensures result == 0;
}
proc upperProduct implements UpperProduct {
    [limits] var priorEnd = limits[1];
    [limits] var certified = limits[4];
    [way] if (way <= 0) {
        [way,n,wholeEdge,radius] var candidate = way != -1 ? wholeEdge(n,radius,1) :
            n > -9223372036854775808 ? n-1 : n;
        [priorEnd,min,candidate] priorEnd = min(priorEnd,candidate);
        [] certified = 1;
    }
    [limits,priorEnd] limits[1] = priorEnd;
    [limits,certified] limits[4] = certified;
    [] return 0;
}

// Check before multiplying, including MIN times -1. A saturated
// endpoint encloses feasible products only when the corresponding
// side is certified. Failure on any corner persists across the rest.
intent ProductEnd<i64>(safe[1]: 0..1, lowerGuard: 0..1, upperGuard: 0..1,
                       x: -9223372036854775808..9223372036854775807, y: -9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [ProductFits];
    updates safe[0] = x == 0 ? safe[0] : x > 0 ? (y > 0 ?
        (x <= 9223372036854775807/y || upperGuard == 1 ? safe[0] : 0) :
        (y >= -9223372036854775808/x || lowerGuard == 1 ? safe[0] : 0)) : y > 0 ?
        (x >= -9223372036854775808/y || lowerGuard == 1 ? safe[0] : 0) :
        (y >= 9223372036854775807/x || upperGuard == 1 ? safe[0] : 0);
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
        [upperGuard,safe] safe[0] = upperGuard == 0 ? 0 : safe[0];
        [] return 9223372036854775807;
    }
    [lowerGuard,safe] safe[0] = lowerGuard == 0 ? 0 : safe[0];
    [] return -9223372036854775808;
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
