// An exact product by a known constant can retain affine coordinates.
// Only two varying exact factors without partial-product evidence are
// candidates for the fixed-sum or fixed-difference bound.
intent ProductMode<i64>(partial: 0..32767, lowA: -9223372036854775808..9223372036854775807,
    highA: -9223372036854775808..9223372036854775807, lowB: -9223372036854775808..9223372036854775807,
    highB: -9223372036854775808..9223372036854775807, unknownA: 0..1, unknownB: 0..1) -> -1..1 {
    uses [];
    ensures result == (unknownA != 0 || unknownB != 0 ? 0 : lowB == highB ? 1 :
        partial == 0 && lowA != highA ? -1 : 0);
}
proc productMode implements ProductMode {
    [unknownA,unknownB] if (unknownA != 0 || unknownB != 0) { [] return 0; }
    [lowB,highB] if (lowB == highB) { [] return 1; }
    [partial,lowA,highA] return partial != 0 || lowA == highA ? 0 : -1;
}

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

// 0 keeps just the interval, 1 also tries the affine coefficients,
// 2 reuses the left row and 3 the right. Mode 0 records an offset.
// first and mode squared are nonnegative. Their sum vanishes exactly
// for a missing offset. The right row can replace 0 + b, never 0 - b.
intent SumShape<i64>(mode: -1..1, first: 0..32767, leftOpaque: 0..1, rightOpaque: 0..1,
    al: -9223372036854775808..9223372036854775807, ah: -9223372036854775808..9223372036854775807,
    bl: -9223372036854775808..9223372036854775807, bh: -9223372036854775808..9223372036854775807) -> 0..3 {
    uses [];
    ensures result == (first + mode*mode == 0 ? 3 :
        leftOpaque == 1 && bl == 0 && bh == 0 ? 2 :
        (mode+1)*rightOpaque > 0 && al == 0 && ah == 0 ? 3 :
        (1-leftOpaque)*(1-rightOpaque));
}
fn sumShape implements SumShape {
    return [mode,first,leftOpaque,bl,bh,rightOpaque,al,ah] =
        first + mode*mode == 0 ? 3 :
        leftOpaque == 1 && bl == 0 && bh == 0 ? 2 :
        (mode+1)*rightOpaque > 0 && al == 0 && ah == 0 ? 3 :
        (1-leftOpaque)*(1-rightOpaque);
}

// The two squares require k and side to be signed units. After the
// fit check fails, x >= 0 implies upward overflow (including 0 - MIN).
// Preserve safety only with a certificate for that same direction.
intent SumEnd<i64>(safe[1]: 0..1, x: -9223372036854775808..9223372036854775807,
    y: -9223372036854775808..9223372036854775807, k: -1..1, side: -1..1, certified: 0..1)
    -> -9223372036854775808..9223372036854775807 {
    uses [AdditionFits,SubtractionFits];
    requires k*k + side*side == 2;
    updates safe[0] = k > 0 ?
        (y > 0 && x > 9223372036854775807-y ? (side*certified == 1 ? safe[0] : 0) :
         y < 0 && x < -9223372036854775808-y ? (side*certified == -1 ? safe[0] : 0) : safe[0]) :
        (y > 0 && x < -9223372036854775808+y ? (side*certified == -1 ? safe[0] : 0) :
         y < 0 && x > 9223372036854775807+y ? (side*certified == 1 ? safe[0] : 0) : safe[0]);
    ensures result == (k > 0 ?
        (y > 0 && x > 9223372036854775807-y ? 9223372036854775807 :
         y < 0 && x < -9223372036854775808-y ? -9223372036854775808 : x+y) :
        (y > 0 && x < -9223372036854775808+y ? -9223372036854775808 :
         y < 0 && x > 9223372036854775807+y ? 9223372036854775807 : x-y));
}
proc sumEnd implements SumEnd {
    [k] if (k == 1) {
        [additionFits,x,y] if (additionFits(x,y) == 1) {
            [safe] safe[0] = safe[0];
            [x,y] return x+y;
        }
    } else {
        [subtractionFits,x,y] if (subtractionFits(x,y) == 1) {
            [safe] safe[0] = safe[0];
            [x,y] return x-y;
        }
    }
    [safe,side,certified,x] safe[0] = side*certified == (x >= 0 ? 1 : -1) ? safe[0] : 0;
    [x] return x >= 0 ? 9223372036854775807 : -9223372036854775808;
}

// A string length (3) uses its own inverse. Mode 4 has no rule.
intent InverseMode(kind: string) -> 0..4 {
    uses [];
    ensures result == (kind == "+" ? 0 : kind == "-" ? 1 : kind == "*" ? 2 : kind == "#" ? 3 : 4);
}
fn inverseMode implements InverseMode {
    return [kind] = kind == "+" ? 0 : kind == "-" ? 1 : kind == "*" ? 2 : kind == "#" ? 3 : 4;
}

// Invert a completed operation over integer intervals.
// Mode 0 subtracts the peer, 1 adds it, -1 subtracts the total.
// In mode +/-2, divide only by a fixed nonzero peer. Division is
// monotone for a fixed sign and exact at every reachable product.
// Reverse the endpoints for a negative factor. Saturation at MIN/-1
// cannot exclude a representable operand.
// This inference never authorizes an unchecked arithmetic operation.
intent InverseEnd<i64>(totalLo: -9223372036854775808..9223372036854775807,
    totalHi: -9223372036854775808..9223372036854775807,
    peerLo: -9223372036854775808..9223372036854775807,
    peerHi: -9223372036854775808..9223372036854775807,
    mode: -2..2, highEnd: 0..1) -> -9223372036854775808..9223372036854775807 {
    uses [SumEnd,TrialPart];
    ensures result == (mode == 2 || mode == -2 ?
        (peerLo != peerHi || peerLo == 0 ? (highEnd == 0 ? -9223372036854775808 : 9223372036854775807) :
         peerLo == -1 && (highEnd == 0 ? totalHi : totalLo) == -9223372036854775808 ? 9223372036854775807 :
         (peerLo > 0 ? (highEnd == 0 ? totalLo : totalHi) : (highEnd == 0 ? totalHi : totalLo)) / peerLo) :
        mode == 1 ?
        (highEnd == 0 ?
            (peerLo > 0 && totalLo > 9223372036854775807-peerLo ? 9223372036854775807 :
             peerLo < 0 && totalLo < -9223372036854775808-peerLo ? -9223372036854775808 : totalLo+peerLo) :
            (peerHi > 0 && totalHi > 9223372036854775807-peerHi ? 9223372036854775807 :
             peerHi < 0 && totalHi < -9223372036854775808-peerHi ? -9223372036854775808 : totalHi+peerHi)) :
        mode == -1 ? (highEnd == 0 ?
            (totalHi > 0 && peerLo < -9223372036854775808+totalHi ? -9223372036854775808 :
             totalHi < 0 && peerLo > 9223372036854775807+totalHi ? 9223372036854775807 : peerLo-totalHi) :
            (totalLo > 0 && peerHi < -9223372036854775808+totalLo ? -9223372036854775808 :
             totalLo < 0 && peerHi > 9223372036854775807+totalLo ? 9223372036854775807 : peerHi-totalLo)) :
        (highEnd == 0 ?
            (peerHi > 0 && totalLo < -9223372036854775808+peerHi ? -9223372036854775808 :
             peerHi < 0 && totalLo > 9223372036854775807+peerHi ? 9223372036854775807 : totalLo-peerHi) :
            (peerLo > 0 && totalHi < -9223372036854775808+peerLo ? -9223372036854775808 :
             peerLo < 0 && totalHi > 9223372036854775807+peerLo ? 9223372036854775807 : totalHi-peerLo)));
}
proc inverseEnd implements InverseEnd {
    [mode] if (mode == 2 || mode == -2) {
        [peerLo,peerHi] if (peerLo != peerHi || peerLo == 0) {
            [highEnd] return highEnd == 0 ? -9223372036854775808 : 9223372036854775807;
        }
        [peerLo,highEnd,totalLo,totalHi] var endpoint =
            peerLo > 0 ? (highEnd == 0 ? totalLo : totalHi) : (highEnd == 0 ? totalHi : totalLo);
        [trialPart,endpoint,peerLo] return trialPart(endpoint,peerLo,0);
    }
    [] var unused[1]: 0..1 = 0;
    [mode] if (mode == 1) {
        [totalLo,totalHi,peerLo,peerHi,highEnd,sumEnd,unused] return
            sumEnd(unused,highEnd == 1 ? totalHi : totalLo,highEnd == 1 ? peerHi : peerLo,1,1,0);
    }
    [mode] if (mode == -1) {
        [totalLo,totalHi,peerLo,peerHi,highEnd,sumEnd,unused] return
            sumEnd(unused,highEnd == 1 ? peerHi : peerLo,highEnd == 1 ? totalLo : totalHi,-1,1,0);
    }
    [totalLo,totalHi,peerLo,peerHi,highEnd,sumEnd,unused] return
        sumEnd(unused,highEnd == 1 ? totalHi : totalLo,highEnd == 1 ? peerLo : peerHi,-1,1,0);
}

// Visit only completed rows. In addition to the arithmetic table,
// include the two ends of each recorded order: small affine operands
// need not have an arithmetic table entry. A retired edge has row zero.
// Only selected rows need to be in range. The inactive tail is never
// read. A retired pair must not inspect the second row.
intent BoundRow<i64>(values[96]: -9223372036854775808..9223372036854775807,
    firstRows[97]: -9223372036854775808..9223372036854775807,
    secondRows[97]: -9223372036854775808..9223372036854775807,
    terms: 0..96, orders: 0..96, pos: 0..287) -> 0..32767 {
    uses [];
    requires pos < terms + 2*orders &&
        (pos < terms ? values[pos] >= 0 && values[pos] <= 32767 :
         firstRows[1+(pos-terms)/2] >= 0 && firstRows[1+(pos-terms)/2] <= 32767 &&
         (firstRows[1+(pos-terms)/2] == 0 || (pos-terms)%2 == 0 ||
          secondRows[1+(pos-terms)/2] >= 0 && secondRows[1+(pos-terms)/2] <= 32767));
    ensures result == (pos < terms ? values[pos] :
        firstRows[1+(pos-terms)/2] == 0 || (pos-terms)%2 == 0 ?
        firstRows[1+(pos-terms)/2] : secondRows[1+(pos-terms)/2]);
}
proc boundRow implements BoundRow {
    [pos,terms] if (pos < terms) { [values,pos] return values[pos]; }
    [pos,terms] var index = pos-terms;
    [index,firstRows] var first = firstRows[1+index/2];
    [index,first] if (index%2 == 0 || first == 0) { [first] return first; }
    [secondRows,index] return secondRows[1+index/2];
}

// Target a+k*b. Each match transports a comparison against a completed
// + (43) or - (45) term. No case negates an operand, including MIN.
//  2: a cmp n-b or a cmp n+b.   3: b cmp n-a.
//  1: a cmp b+n.               -1: b cmp a-n (reverse the comparison).
intent HasBound(k: -1..1, head: 0..255, rightB: 0..1, rightA: 0..1,
                leftB: 0..1, leftA: 0..1) -> -1..3 {
    uses [];
    requires k != 0;
    ensures result == (k == 1 ?
        (head != 45 ? 0 : rightB == 1 ? 2 : rightA == 1 ? 3 : 0) :
        head == 43 ? (rightB == 1 ? 2 : leftB == 1 ? 1 : 0) :
        head == 45 && leftA == 1 ? -1 : 0);
}
proc hasBound implements HasBound {
    [head] if (head == 45) {
        [k] if (k < 0) { [leftA] return leftA == 1 ? -1 : 0; }
        [rightB] if (rightB == 1) { [] return 2; }
        [rightA] return rightA == 1 ? 3 : 0;
    }
    [head,k] if (head != 43 || k > 0) { [] return 0; }
    [rightB,leftB] return rightB == 1 ? 2 : leftB;
}

// Rule -1 uses b compared with a-v and reverses the conclusion.
// Rules 1 and 2 compare a, rule 3 compares b. Pick the untouched
// endpoint of u+v or u-v as the bound. Never construct a new term.
intent OffsetRow(rule: -1..3, selectBound: 0..1, a: 33..32767, b: 33..32767,
                 u: 33..32767, v: 33..32767) -> 33..32767 {
    uses [];
    requires rule != 0;
    ensures result == (rule == -1 ? (selectBound == 1 ? v : b) :
        rule == 1 ? (selectBound == 1 ? v : a) :
        rule == 2 ? (selectBound == 1 ? u : a) : (selectBound == 1 ? u : b));
}
proc offsetRow implements OffsetRow {
    [selectBound] if (selectBound == 1) { [rule,u,v] return rule >= 2 ? u : v; }
    [rule,a,b] return rule < 0 || rule == 3 ? b : a;
}

// A direct comparison constrains a-b against zero. For addition or
// unknown order use 3, which supplies no certificate on either side.
intent BeginSum<i64>(limits[5]: -9223372036854775808..9223372036854775807,
    cmp: -2..3) -> 0..0 {
    uses [];
    updates limits[0] = cmp == 1 ? 1 : cmp == 2 || cmp == 0 ? 0 : -9223372036854775808;
    updates limits[1] = cmp == -1 ? -1 : cmp == -2 || cmp == 0 ? 0 : 9223372036854775807;
    updates limits[2] = 1;
    updates limits[3] = cmp == 0 || cmp == 1 || cmp == 2 ? 1 : 0;
    updates limits[4] = cmp <= 0 ? 1 : 0;
    ensures result == 0;
}
proc beginSum implements BeginSum {
    [cmp] var hasLow = cmp >= 0 && cmp < 3 ? 1 : 0;
    [cmp] var hasHigh = cmp <= 0 ? 1 : 0;
    [limits,hasLow,cmp] limits[0] = hasLow == 0 ? -9223372036854775808 : cmp == 1 ? 1 : 0;
    [limits,hasHigh,cmp] limits[1] = hasHigh == 0 ? 9223372036854775807 : cmp == -1 ? -1 : 0;
    [limits] limits[2] = 1;
    [limits,hasLow] limits[3] = hasLow;
    [limits,hasHigh] limits[4] = hasHigh;
    [] return 0;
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

// Pass radius zero for an exact additive bound. In a non-strict
// quotient comparison q*d differs from n by at most radius.
// In a strict one the gap from q is at least one, hence the gap from
// q*d is at least |d|, strictly larger than the entire remainder.
// At MIN/MAX a strict comparison may be infeasible. Weaken to equality
// instead of forming a non-representable bound.
intent MergeLower<i64>(limits[5]: -9223372036854775808..9223372036854775807,
    n: -9223372036854775808..9223372036854775807, radius: 0..9223372036854775807, way: -2..3) -> 0..0 {
    uses [WholeEdge,Maximum];
    updates limits[0] = way < 0 || way == 3 ? limits[0] :
        (way == 1 ? (n == 9223372036854775807 ? n : n+1) : (n <= 0 ? n : n <= radius ? 0 : n-radius)) > limits[0] ?
        (way == 1 ? (n == 9223372036854775807 ? n : n+1) : (n <= 0 ? n : n <= radius ? 0 : n-radius)) : limits[0];
    updates limits[3] = way >= 0 && way <= 2 ? 1 : limits[3];
    ensures result == 0;
}
proc mergeLower implements MergeLower {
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

intent MergeUpper<i64>(limits[5]: -9223372036854775808..9223372036854775807,
    n: -9223372036854775808..9223372036854775807, radius: 0..9223372036854775807, way: -2..3) -> 0..0 {
    uses [WholeEdge,Minimum];
    updates limits[1] = way > 0 ? limits[1] :
        (way == -1 ? (n == -9223372036854775808 ? n : n-1) : (n >= 0 ? n : n >= -radius ? 0 : n+radius)) < limits[1] ?
        (way == -1 ? (n == -9223372036854775808 ? n : n-1) : (n >= 0 ? n : n >= -radius ? 0 : n+radius)) : limits[1];
    updates limits[4] = way <= 0 ? 1 : limits[4];
    ensures result == 0;
}
proc mergeUpper implements MergeUpper {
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
