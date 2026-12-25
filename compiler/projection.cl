// Write the integer value as V = R + A + B. A and B are premises
// multiplied by their chosen signs (+1 or -1). For a single premise,
// take B = 0. signA and signB are the signs of these signed terms.
//
// Each affine row has a constant and at most 16 coefficients, each
// bounded in magnitude by 2^54. In R = V - A - B each coefficient
// and the constant therefore have magnitude at most 3 * 2^54.
// Each normalized coordinate is in [0, 1]. Summing the constant
// and the endpoint contributions gives |R| <= 17 * 3 * 2^54
// = 918734323983581184. A strict integer premise contributes one
// extra unit, so the corrected endpoint has magnitude at most
// 918734323983581186, even before intersecting with the prior bound.
// ProjectFact also proves safety with independent interval estimates.
// In units of 3 * 2^54, the doubled base plus all terms is in [-18,18]
// and the lower envelope is in [-17,1]. Accept their full difference
// [-19,35] here, with room for both signs in the local candidate.
//
// For an upper endpoint, a negative integer is at most -1 and zero
// contributes 0. A positive term supplies no upper bound. For a lower
// endpoint the inequalities reverse. Opposite signs leave both bounds
// unchanged. Two zero signs allow both ends to tighten.
intent ProjectBound<i64>(
    prior: -9223372036854775808..9223372036854775807,
    residual: -1026820715040473088..1891511843495608320,
    signA: -1..1, signB: -1..1, upperEnd: 0..1
) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == (upperEnd == 1
        ? (signA <= 0 && signB <= 0 && residual + signA + signB < prior ? residual + signA + signB : prior)
        : (signA >= 0 && signB >= 0 && residual + signA + signB > prior ? residual + signA + signB : prior));
}
proc projectBound implements ProjectBound {
    [signA,signB,upperEnd] if (upperEnd == 1 ? signA > 0 || signB > 0 : signA < 0 || signB < 0) {
        [prior] return prior;
    }
    [residual,signA,signB] var candidate: -1026820715040473090..1891511843495608322 = residual + signA + signB;
    [upperEnd,prior,candidate] if (upperEnd == 1 ? prior > candidate : prior < candidate) {
        [candidate] return candidate;
    }
    [prior] return prior;
}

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
    uses [];
    ensures result == ((factType == 0 || factType == 2) && side == 0 ? 1 : 0);
}
fn equationFact implements EquationFact {
    return [factType,side] = side != 0 || factType == 1 || factType == 3 ? 0 : 1;
}

// Count the union of the two rows' nonzero columns. A third column or
// any nonzero column outside the active axes invalidates this projection.
intent EquationColumn<i64>(prior: 0..2, axis: 0..15, active: 0..16,
        left: -18014398509481984..18014398509481984,
        right: -18014398509481984..18014398509481984) -> 0..3 {
    uses [];
    ensures result == (left == 0 && right == 0 ? prior :
        axis >= active || prior == 2 ? 3 : prior+1);
}
proc equationColumn implements EquationColumn {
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
// Only disjoint bounds or two equal singletons answer the alias query.
intent RootMatch<i64>(leftLo: -9223372036854775808..9223372036854775807,
                      leftHi: -9223372036854775808..9223372036854775807,
                      rightLo: -9223372036854775808..9223372036854775807,
                      rightHi: -9223372036854775808..9223372036854775807) -> -1..1 {
    uses [];
    ensures result == (leftHi < rightLo || rightHi < leftLo ? 0 :
        leftLo == leftHi && rightLo == rightHi && leftLo == rightLo ? 1 : -1);
}
proc rootMatch implements RootMatch {
    [leftHi,rightLo,leftLo,rightHi] if (leftHi < rightLo || leftLo > rightHi) { [] return 0; }
    [leftLo,leftHi,rightLo,rightHi] return leftLo == leftHi && rightLo == rightHi && leftLo == rightLo ? 1 : -1;
}
