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
//
// For an upper endpoint, a negative integer is at most -1 and zero
// contributes 0. A positive term supplies no upper bound. For a lower
// endpoint the inequalities reverse. Opposite signs leave both bounds
// unchanged. Two zero signs allow both ends to tighten.
intent ProjectBound<i64>(
    prior: -9223372036854775808..9223372036854775807,
    residual: -918734323983581184..918734323983581184,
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
    [residual,signA,signB] var candidate: -918734323983581186..918734323983581186 = residual + signA + signB;
    [upperEnd,prior,candidate] if (upperEnd == 1 ? prior > candidate : prior < candidate) {
        [candidate] return candidate;
    }
    [prior] return prior;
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
