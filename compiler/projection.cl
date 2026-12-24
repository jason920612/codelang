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
