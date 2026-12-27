// A fixed or opaque coordinate can use either endpoint but has no
// affine displacement. Its unit divisor is paired with distance zero.
// On linear axes keep both endpoints relative to the original base.
intent TrialAxis<i64>(baseCell[1]: -9223372036854775808..9223372036854775807,
    ceilCell[1]: -9223372036854775808..9223372036854775807,
    minCell[1]: -9223372036854775808..9223372036854775807, maxCell[1]: -9223372036854775808..9223372036854775807,
    start: -9223372036854775808..9223372036854775807, width: 0..18014398509481984,
    left: -9223372036854775808..9223372036854775807, right: -9223372036854775808..9223372036854775807)
    -> 1..18014398509481984 {
    uses [];
    requires left <= right && (width == 0 ||
        start >= -9007199254740992 && start <= 9007199254740992 &&
        left >= start && right <= start + width);
    updates baseCell[0] = width == 0 ? left : start;
    updates ceilCell[0] = width == 0 ? right : start;
    updates minCell[0] = width == 0 ? 0 : left - start;
    updates maxCell[0] = width == 0 ? 0 : right - start;
    ensures result == (width == 0 ? 1 : width);
}
proc trialAxis implements TrialAxis {
    [baseCell,width,left,start] baseCell[0] = width == 0 ? left : start;
    [ceilCell,width,right,start] ceilCell[0] = width == 0 ? right : start;
    [minCell,width,left,start] minCell[0] = width == 0 ? 0 : left - start;
    [maxCell,width,right,start] maxCell[0] = width == 0 ? 0 : right - start;
    [width] return width == 0 ? 1 : width;
}

// Empty intersections prove that this particular order path cannot
// occur. Missing or unchanged evidence must never discard a path.
intent ProjectionState<i64>(totalLo: -9223372036854775808..9223372036854775807,
    totalHi: -9223372036854775808..9223372036854775807,
    leftLo: -9223372036854775808..9223372036854775807,
    leftHi: -9223372036854775808..9223372036854775807,
    rightLo: -9223372036854775808..9223372036854775807,
    rightHi: -9223372036854775808..9223372036854775807,
    firstMove: 0..1, secondMove: 0..1) -> -1..1 {
    uses [];
    ensures result == (totalLo > totalHi || leftLo > leftHi || rightLo > rightHi ?
        -1 : firstMove == 1 || secondMove == 1 ? 1 : 0);
}
proc projectionState implements ProjectionState {
    [totalLo,totalHi] if (totalHi < totalLo) { [] return -1; }
    [leftLo,leftHi,rightLo,rightHi] if (leftHi < leftLo || rightHi < rightLo) { [] return -1; }
    [firstMove,secondMove] return firstMove == 1 ? 1 : secondMove;
}

// Return each fixed divisor in this group, with its original sign.
// Opposite divisors share the same remainder but reverse the quotient.
intent TrialLink<i64>(first: -9223372036854775808..9223372036854775807, lowEnd: -9223372036854775808..9223372036854775807, highEnd: -9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == (lowEnd == highEnd && lowEnd != 0 &&
        (first == 0 || lowEnd == first || first != -9223372036854775808 && lowEnd == -first) ? lowEnd : 0);
}
proc trialLink implements TrialLink {
    [lowEnd,highEnd] if (lowEnd == 0 || lowEnd != highEnd) { [] return 0; }
    [first,lowEnd] if (first == 0 || first == lowEnd) { [lowEnd] return lowEnd; }
    [first] if (first == -9223372036854775808) { [] return 0; }
    [first,lowEnd] return -first == lowEnd ? lowEnd : 0;
}

// Each live child borrows one signed link. Its sign gives traversal
// direction. Magnitude one ends the chain, larger values store the
// previous position plus two. Only the forward pass seeds a bound.
intent BeginDigit<i64>(orderCell[1]: -96..96, pointCell[1]: -9223372036854775808..9223372036854775807,
    lowEnd: -9223372036854775808..9223372036854775807, highEnd: -9223372036854775808..9223372036854775807,
    descending: 0..1, negativeScale: 0..1, prior: -1..94, carry: 0..1) -> 0..0 {
    uses [];
    updates orderCell[0] = descending == negativeScale ? prior+2 : -(prior+2);
    updates pointCell[0] = carry == 0 ? pointCell[0] : descending == negativeScale ? lowEnd : highEnd;
    ensures result == 0;
}
proc beginDigit implements BeginDigit {
    [descending,negativeScale] var backwards: 0..1 = descending != negativeScale ? 1 : 0;
    [orderCell,backwards,prior] orderCell[0] = backwards == 0 ? 2+prior : -2-prior;
    [pointCell,backwards,highEnd,lowEnd,carry] pointCell[0] =
        carry == 1 ? (backwards == 1 ? highEnd : lowEnd) : pointCell[0];
    [] return 0;
}

// Work on a reflected interval when a quotient is decreasing. A
// reflected MIN cannot be represented. Clip the proposal, never the
// symbolic interval or an expression evaluated by the program.
intent OrientTrial<i64>(v: -9223372036854775808..9223372036854775807, descending: 0..1) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == (descending == 0 ? v : v == -9223372036854775808 ? 9223372036854775807 : -v);
}
proc orientTrial implements OrientTrial {
    [descending] if (descending == 0) { [v] return v; }
    [v] return v > -9223372036854775808 ? -v : 9223372036854775807;
}

// Overflow cannot raise the proposed starting point. MIN also works
// for the exact product MIN since its lower endpoint is already MIN.
intent TrialProduct<i64>(q: -9223372036854775808..9223372036854775807, d: -9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [ProductFits];
    ensures result == (q == 0 ? 0 : q > 0 ?
        (d > 0 ? (q <= 9223372036854775807/d ? q*d : -9223372036854775808) :
                 (d >= -9223372036854775808/q ? q*d : -9223372036854775808)) :
        (d > 0 ? (q >= -9223372036854775808/d ? q*d : -9223372036854775808) :
                 (d >= 9223372036854775807/q ? q*d : -9223372036854775808)));
}
proc trialProduct implements TrialProduct {
    [productFits,q,d] if (productFits(q,d) == 0) { [] return -9223372036854775808; }
    [q,d] return q*d;
}

// The split also accepts unit divisors. The minimum divided by -1
// cannot be an actual program value and is never evaluated.
intent TrialPart<i64>(v: -9223372036854775808..9223372036854775807, d: -9223372036854775808..9223372036854775807, modulo: 0..1) -> -9223372036854775808..9223372036854775807 {
    uses [];
    requires d != 0;
    ensures result == (d == -1 && v == -9223372036854775808 ? (modulo == 1 ? 0 : 9223372036854775807) :
        modulo == 1 ? v%d : v/d);
}
proc trialPart implements TrialPart {
    [v,d] if (v == -9223372036854775808 && d == -1) { [modulo] return modulo == 1 ? 0 : 9223372036854775807; }
    [modulo,v,d] return modulo == 1 ? v%d : v/d;
}

// Every writeback follows a strictly decreasing position. Forward
// remainders keep their own bounds until reconstruction. Quotients
// always receive the carry with the sign of their actual divisor.
// Once consumed in reverse, a link records the one-based parent
// term for a final forward evaluation. Zero denotes a root.
// With position in 0..95 the exclusive bounds stay within -97..97.
intent CarryDigit<i64>(pointCell[1]: -9223372036854775808..9223372036854775807, v: -9223372036854775808..9223372036854775807, d: -9223372036854775808..9223372036854775807,
    modulo: 0..1, carry: 0..1, position: 0..95, chainCode[1]: -96..96, parent: 0..95) -> -1..94 {
    uses [TrialPart];
    requires d != 0 && chainCode[0] != 0 && chainCode[0] > -2-position && chainCode[0] < position+2 && parent < position+1;
    updates chainCode[0] = carry == 0 ? parent : chainCode[0];
    updates pointCell[0] = modulo == 1 && carry == 1 ? pointCell[0] :
        d == -1 && v == -9223372036854775808 ? (modulo == 1 ? 0 : 9223372036854775807) :
        modulo == 1 ? v%d : v/d;
    ensures result == (chainCode[0] < 0 ? -chainCode[0]-2 : chainCode[0]-2) && result < position;
}
proc carryDigit implements CarryDigit {
    [pointCell,modulo,carry,trialPart,v,d] pointCell[0] =
        modulo == 1 && carry == 1 ? pointCell[0] : trialPart(v,d,modulo);
    [chainCode] var code = chainCode[0];
    [chainCode,carry,parent,code] chainCode[0] = carry == 1 ? code : parent;
    [code] return (code > 0 ? code : -code) - 2;
    proof { split d at 0; }
}

// Keep the observed digit when permitted, otherwise choose the first
// available one on this side of zero.
intent TrialDigit<i64>(base: -9223372036854775808..9223372036854775807, current: -9223372036854775808..9223372036854775807, first: -9223372036854775808..9223372036854775807, last: -9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == (current >= first && current <= last ? current :
        base >= 0 && first < 0 ? 0 : first);
}
proc trialDigit implements TrialDigit {
    [current,first,last] if (current >= first && current <= last) { [current] return current; }
    [base,first] return base < 0 || first >= 0 ? first : 0;
}

// A strictly positive target on a negative half-line starts at the
// target itself. Ignore any proposed step that cannot advance in i64.
intent AdvanceDigit<i64>(base: -9223372036854775808..9223372036854775807,
    targetDigit: -9223372036854775808..9223372036854775807,
    distance: -9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [AdditionFits];
    ensures result == (base < 0 && targetDigit > 0 ? targetDigit :
        distance <= 0 ? base : base > 9223372036854775807-distance ? base : base+distance);
}
proc advanceDigit implements AdvanceDigit {
    [base,targetDigit] if (base < 0 && targetDigit > 0) { [targetDigit] return targetDigit; }
    [distance,additionFits,base] if (distance > 0 && additionFits(base,distance) == 1) { [base,distance] return base+distance; }
    [base] return base;
}

// A positive multiple is the first dividend with its quotient.
// A nonpositive one can also have a negative residual. Clip that
// lower endpoint without forming |MIN| or overflowing subtraction.
intent QuotientStart<i64>(whole: -9223372036854775808..9223372036854775807,
    limit: 0..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == (whole > 0 ? whole :
        whole < -9223372036854775808 + limit ? -9223372036854775808 : whole - limit);
}
proc quotientStart implements QuotientStart {
    [whole] if (whole > 0) { [whole] return whole; }
    [whole,limit] if (whole < -9223372036854775808 + limit) { [] return -9223372036854775808; }
    [whole,limit] return whole - limit;
}

// gap is the requested remainder minus the current one on the same
// side of zero. A negative gap wraps once. Add it before the final
// unit so even a divisor of MIN needs no positive magnitude in i64.
intent ResidueDistance<i64>(gap: -9223372036854775808..9223372036854775807,
    limit: 0..9223372036854775807) -> -9223372036854775807..9223372036854775807 {
    uses [];
    ensures result == (gap >= 0 ? gap : limit + gap + 1);
}
proc residueDistance implements ResidueDistance {
    [gap] if (gap >= 0) { [gap] return gap; }
    [gap,limit] return gap + limit + 1;
}

// A lower bound on a single free coordinate survives later trials.
// Keep the offset inside the interval when replacing its minimum.
intent RaiseTrial<i64>(minimum[1]: 0..18014398509481984, point[1]: 0..18014398509481984,
    maximum: 0..18014398509481984, bound: -54043195528445952..54043195528445953,
    slope: -18014398509481984..18014398509481984, side: -1..1) -> 0..0 {
    uses [];
    requires minimum[0] <= point[0] && point[0] <= maximum;
    updates minimum[0] = slope*side >= 0 && bound > minimum[0] && bound <= maximum ? bound : minimum[0];
    updates point[0] = slope*side >= 0 && bound > point[0] && bound <= maximum ? bound : point[0];
    ensures result == 0;
}
proc raiseTrial implements RaiseTrial {
    [slope,side,bound,maximum] if (slope*side < 0 || bound > maximum) {
        [minimum] minimum[0] = minimum[0];
        [point] point[0] = point[0];
        [] return 0;
    }
    [minimum,bound] minimum[0] = bound > minimum[0] ? bound : minimum[0];
    [point,bound] point[0] = bound > point[0] ? bound : point[0];
    [] return 0;
}

// Use absolute trial values only in the last replay. Reset the old
// displacement at the same time, leaving the proof interval untouched.
intent SetTrial<i64>(baseCell[1]: -9223372036854775808..9223372036854775807,
    shiftCell[1]: 0..18014398509481984, lowerEnd: -9223372036854775808..9223372036854775807,
    upperEnd: -9223372036854775808..9223372036854775807, point: -9223372036854775808..9223372036854775807,
    prior: 0..1) -> 0..1 {
    uses [];
    updates baseCell[0] = point < lowerEnd || point > upperEnd ? baseCell[0] : point;
    updates shiftCell[0] = point < lowerEnd || point > upperEnd ? shiftCell[0] : 0;
    ensures result == (point >= lowerEnd && point <= upperEnd ? 1 : prior);
}
proc setTrial implements SetTrial {
    [point,lowerEnd,upperEnd] if (point < lowerEnd || point > upperEnd) {
        [baseCell] baseCell[0] = baseCell[0];
        [shiftCell] shiftCell[0] = shiftCell[0];
        [prior] return prior;
    }
    [baseCell,point] baseCell[0] = point;
    [shiftCell] shiftCell[0] = 0;
    [] return 1;
}

// Only the lower trial may change. The solved affine coordinates
// have identical bases, so they are never eligible for adjustment.
intent AlignTrial<i64>(baseCell[1]: -9223372036854775808..9223372036854775807,
    ceiling: -9223372036854775808..9223372036854775807,
    candidate: -9223372036854775808..9223372036854775807, prior: 0..1) -> 0..1 {
    uses [];
    requires baseCell[0] < ceiling;
    updates baseCell[0] = candidate < baseCell[0] ? baseCell[0] :
        candidate > ceiling ? ceiling : candidate;
    ensures result == (candidate > baseCell[0] ? 1 : prior);
}
proc alignTrial implements AlignTrial {
    [candidate,baseCell] if (candidate <= baseCell[0]) {
        [baseCell] baseCell[0] = baseCell[0];
        [prior] return prior;
    }
    [baseCell,candidate,ceiling] baseCell[0] = candidate < ceiling ? candidate : ceiling;
    [] return 1;
}

// Two candidate indices with nonzero relative slope can coincide
// at only one integer offset. Up to 16 coordinates have 120 pairs.
// -1 means there is no forbidden position in the 121-slot window.
intent ExcludeOffset<i64>(span: -36028797018963968..36028797018963968,
    width: 1..18014398509481984, gap: -612489549322387456..612489549322387456,
    distance: 0..18014398509481984, minimum: 0..18014398509481984) -> -1..120 {
    uses [];
    ensures result == (span / width == 0 || span % width != 0 || gap % (span / width) != 0 ? -1 :
        distance - gap / (span / width) - minimum < 0 || distance - gap / (span / width) - minimum > 120 ?
            -1 : distance - gap / (span / width) - minimum);
}
proc excludeOffset implements ExcludeOffset {
    [span,width] if (span / width == 0 || span % width != 0) { [] return -1; }
    [span,width] var slope = span/width;
    [gap,slope] if (gap % slope != 0) { [] return -1; }
    [distance,gap,slope,minimum] var point = distance - gap/slope - minimum;
    [point] return point >= 0 && point <= 120 ? point : -1;
}

// A candidate evaluates a normalized affine expression at one concrete
// point. Each distance is in [0,width], so truncation makes every term
// at most 2^54 in magnitude. The complete sum is bounded by 17 * 2^54.
// Unused axes and fixed coordinates use a unit width with zero distance.
intent EntryValue<i64>(base: -18014398509481984..18014398509481984,
    span[16]: -18014398509481984..18014398509481984,
    width[16]: 1..18014398509481984, distance[16]: 0..18014398509481984)
    -> -306244774661193728..306244774661193728 {
    uses [];
    requires distance[0] <= width[0] &&
        distance[1] <= width[1] &&
        distance[2] <= width[2] &&
        distance[3] <= width[3] &&
        distance[4] <= width[4] &&
        distance[5] <= width[5] &&
        distance[6] <= width[6] &&
        distance[7] <= width[7] &&
        distance[8] <= width[8] &&
        distance[9] <= width[9] &&
        distance[10] <= width[10] &&
        distance[11] <= width[11] &&
        distance[12] <= width[12] &&
        distance[13] <= width[13] &&
        distance[14] <= width[14] &&
        distance[15] <= width[15];
    ensures result == base +
        span[0] / width[0] * distance[0] +
        span[1] / width[1] * distance[1] +
        span[2] / width[2] * distance[2] +
        span[3] / width[3] * distance[3] +
        span[4] / width[4] * distance[4] +
        span[5] / width[5] * distance[5] +
        span[6] / width[6] * distance[6] +
        span[7] / width[7] * distance[7] +
        span[8] / width[8] * distance[8] +
        span[9] / width[9] * distance[9] +
        span[10] / width[10] * distance[10] +
        span[11] / width[11] * distance[11] +
        span[12] / width[12] * distance[12] +
        span[13] / width[13] * distance[13] +
        span[14] / width[14] * distance[14] +
        span[15] / width[15] * distance[15];
}
fn entryValue implements EntryValue {
    return [base,span,width,distance] = base +
        span[0] / width[0] * distance[0] +
        span[1] / width[1] * distance[1] +
        span[2] / width[2] * distance[2] +
        span[3] / width[3] * distance[3] +
        span[4] / width[4] * distance[4] +
        span[5] / width[5] * distance[5] +
        span[6] / width[6] * distance[6] +
        span[7] / width[7] * distance[7] +
        span[8] / width[8] * distance[8] +
        span[9] / width[9] * distance[9] +
        span[10] / width[10] * distance[10] +
        span[11] / width[11] * distance[11] +
        span[12] / width[12] * distance[12] +
        span[13] / width[13] * distance[13] +
        span[14] / width[14] * distance[14] +
        span[15] / width[15] * distance[15];
}

// Only exact equality facts carry affine coefficients. Discrete choices
// also use direction zero and must never be treated as equations.
intent EquationFact(factType: 0..3, side: -1..7) -> 0..1 {
    uses [AffineFact];
    ensures result == ((factType == 0 || factType == 2) && side == 0 ? 1 : 0);
}
fn equationFact implements EquationFact {
    return [side,affineFact,factType] = side == 0 ? affineFact(factType) : 0;
}

// The caller takes pivot from this row. With M = 2^54 every entry is
// in [-M,M]. Reducing c[i]+2M modulo 2M gives a nonnegative number
// that vanishes only for zero and leaves a positive pivot unchanged.
// The sum fits below 2^59. Equality with pivot excludes all other axes.
intent BasisWidth<i64>(rowId: 0..32767, last: 0..32767, ambiguous: 0..1, owner: 0..32767,
        base: -9223372036854775808..9223372036854775807,
        c[16]: -18014398509481984..18014398509481984, pivot: -18014398509481984..18014398509481984) -> 0..18014398509481984 {
    uses [];
    ensures result == (owner != rowId || ambiguous != 0 || rowId < 33 || rowId > last ||
        base / 18014398509481985 != 0 || pivot <= 0 ? 0 :
        (c[0] + 36028797018963968) % 36028797018963968 + (c[1] + 36028797018963968) % 36028797018963968 +
        (c[2] + 36028797018963968) % 36028797018963968 + (c[3] + 36028797018963968) % 36028797018963968 +
        (c[4] + 36028797018963968) % 36028797018963968 + (c[5] + 36028797018963968) % 36028797018963968 +
        (c[6] + 36028797018963968) % 36028797018963968 + (c[7] + 36028797018963968) % 36028797018963968 +
        (c[8] + 36028797018963968) % 36028797018963968 + (c[9] + 36028797018963968) % 36028797018963968 +
        (c[10] + 36028797018963968) % 36028797018963968 + (c[11] + 36028797018963968) % 36028797018963968 +
        (c[12] + 36028797018963968) % 36028797018963968 + (c[13] + 36028797018963968) % 36028797018963968 +
        (c[14] + 36028797018963968) % 36028797018963968 + (c[15] + 36028797018963968) % 36028797018963968 == pivot ? pivot : 0);
}
proc basisWidth implements BasisWidth {
    [rowId,last,ambiguous,owner,base,c,pivot] return owner != rowId || ambiguous != 0 || rowId < 33 || rowId > last ||
        base / 18014398509481985 != 0 || pivot <= 0 ? 0 :
        (c[0] + 36028797018963968) % 36028797018963968 + (c[1] + 36028797018963968) % 36028797018963968 +
        (c[2] + 36028797018963968) % 36028797018963968 + (c[3] + 36028797018963968) % 36028797018963968 +
        (c[4] + 36028797018963968) % 36028797018963968 + (c[5] + 36028797018963968) % 36028797018963968 +
        (c[6] + 36028797018963968) % 36028797018963968 + (c[7] + 36028797018963968) % 36028797018963968 +
        (c[8] + 36028797018963968) % 36028797018963968 + (c[9] + 36028797018963968) % 36028797018963968 +
        (c[10] + 36028797018963968) % 36028797018963968 + (c[11] + 36028797018963968) % 36028797018963968 +
        (c[12] + 36028797018963968) % 36028797018963968 + (c[13] + 36028797018963968) % 36028797018963968 +
        (c[14] + 36028797018963968) % 36028797018963968 + (c[15] + 36028797018963968) % 36028797018963968 == pivot ? pivot : 0;
    proof { split rowId at 33; }
}

// Save the axis and both exact integer slopes in a scratch record.
// A third column or an inactive axis rejects the entire result.
intent EquationColumn<i64>(cells[3]: -9223372036854775808..9223372036854775807,
        prior: 0..2, axis: 0..15, active: 0..16,
        left: -36028797018963968..36028797018963968,
        right: -18014398509481984..18014398509481984) -> 0..3 {
    uses [];
    updates cells[0] = axis;
    updates cells[1] = left;
    updates cells[2] = right;
    ensures result == (left == 0 && right == 0 ? prior :
        axis >= active || prior == 2 ? 3 : prior+1);
}
proc equationColumn implements EquationColumn {
    [cells,axis] cells[0] = axis;
    [cells,left] cells[1] = left;
    [cells,right] cells[2] = right;
    [left,right] if (left == 0 && right == 0) { [prior] return prior; }
    [axis,active] if (axis >= active) { [] return 3; }
    [prior] return prior+1;
}

// Exact slopes convert normalized input axes to integer offsets.
// M+1 cannot be a slope for a span of magnitude at most M.
intent ExactSlope<i64>(span: -18014398509481984..18014398509481984,
                       width: 0..18014398509481984) -> -18014398509481984..18014398509481985 {
    uses [];
    ensures result == (width == 0 || span % width != 0 ? 18014398509481985 : span / width);
}
proc exactSlope implements ExactSlope {
    [width] if (width == 0) { [] return 18014398509481985; }
    [span,width] if (span % width != 0) { [] return 18014398509481985; }
    [span,width] return span / width;
}

// Division truncates towards zero. A strict inequality needs one
// more whole step in its direction, even on an exact multiple.
intent TrialMove<i64>(value: -306244774661193728..306244774661193728,
        side: -1..1, span: -18014398509481984..18014398509481984,
        width: 1..18014398509481984)
        -> -306244774661193729..306244774661193729 {
    uses [];
    requires span % width == 0 && span / width != 0 && (side == 0 || (side > 0 ? value <= 0 : value >= 0));
    ensures result == (span / width < 0 ? -side : side) - value / (span / width) &&
        (side == 0 || (span / width > 0 ? side * result > 0 : side * result < 0));
}
proc trialMove implements TrialMove {
    [span,width] var slope = span / width;
    [slope] if (slope < 0) { [side,value,slope] return -side - value / slope; }
    [side,value,slope] return side - value / slope;
}

// Subtracting the old contribution leaves the origin and fifteen other
// terms, each bounded by 2^54. Add the clamped contribution back once.
intent TrialResidual<i64>(value: -306244774661193728..306244774661193728,
        prior: 0..18014398509481984, moved: 0..18014398509481984,
        span: -18014398509481984..18014398509481984,
        width: 1..18014398509481984) -> -306244774661193728..306244774661193728 {
    uses [];
    requires prior <= width && moved <= width &&
        value - span / width * prior >= -288230376151711744 &&
        value - span / width * prior <= 288230376151711744;
    ensures result == value - span / width * prior + span / width * moved;
}
fn trialResidual implements TrialResidual {
    let slope [span,width] = span / width;
    let rest [value,slope,prior] = value - slope * prior;
    return [rest,slope,moved] = rest + slope * moved;
}

// The offset is relative to the unmodified origin. Never replace the
// prior interval with a value outside it. MIN cannot be a valid answer.
intent ForcedInput<i64>(base: -18014398509481984..18014398509481984,
                        width: 1..18014398509481984, offset: -1..18014398509481984,
                        lowerBound: -9223372036854775808..9223372036854775807,
                        upperBound: -9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == (offset < 0 || offset > width || base+offset < lowerBound ||
        base+offset > upperBound ? -9223372036854775808 : base+offset);
}
proc forcedInput implements ForcedInput {
    [offset,width] if (offset < 0 || offset > width) { [] return -9223372036854775808; }
    [base,offset] var value = base+offset;
    [value,lowerBound,upperBound] if (value < lowerBound || value > upperBound) { [] return -9223372036854775808; }
    [value] return value;
}

// A saved index may predate a later range proof for its original row.
// Disjoint ranges take precedence. Overlap alone cannot prove equality.
intent RootMatch<i64>(idA: 1..32767, idB: 1..32767,
                      loA: -9223372036854775808..9223372036854775807,
                      hiA: -9223372036854775808..9223372036854775807,
                      loB: -9223372036854775808..9223372036854775807,
                      hiB: -9223372036854775808..9223372036854775807) -> -1..1 {
    uses [SameValue];
    ensures result == (hiA < loB || hiB < loA ? 0 :
        idA == idB || loA == hiA && loB == hiB && loA == loB ? 1 : -1);
}
proc rootMatch implements RootMatch {
    [hiA,loB,hiB,loA] if (hiA < loB || hiB < loA) { [] return 0; }
    [equalValue,idA,idB,loA,hiA,loB,hiB] return equalValue(idA,idB,loA,hiA,loB,hiB) == 1 ? 1 : -1;
}
