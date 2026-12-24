// Each input coordinate is bounded by M = 2^54. In a residual
// V - ka*A - kb*B, the absolute value of each entry is at most R = 3M.
// A multiplier of zero removes a premise. The same subtraction applies
// to the origin and to each of the sixteen independent coordinates.
intent FitsCoefficient<i64>(x: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (x >= -18014398509481984 && x <= 18014398509481984 ? 1 : 0);
}
fn fitsCoefficient implements FitsCoefficient {
    return [x] = x < -18014398509481984 || x > 18014398509481984 ? 0 : 1;
}

// Reversing a premise reverses the sign of its contribution. Omitting
// the premise contributes zero regardless of its original direction.
intent PremiseSign(coefficient: -1..1, originalSign: -1..1) -> -1..1 {
    uses [];
    ensures result == coefficient * originalSign;
}
fn premiseSign implements PremiseSign {
    return [coefficient,originalSign] = coefficient == 0 ? 0 : coefficient < 0 ? -originalSign : originalSign;
}

intent ResidualTerm<i64>(value: -18014398509481984..18014398509481984, a: -18014398509481984..18014398509481984,
                         b: -18014398509481984..18014398509481984, ka: -1..1, kb: -1..1) -> -54043195528445952..54043195528445952 {
    uses [];
    ensures result == value - ka*a - kb*b;
}
fn residualTerm implements ResidualTerm {
    return [value,ka,a,kb,b] = value - ka*a - kb*b;
}

intent ResidualTerms<i64>(dst[16]: -54043195528445952..54043195528445952, v[16]: -18014398509481984..18014398509481984,
                          a[16]: -18014398509481984..18014398509481984, b[16]: -18014398509481984..18014398509481984,
                          ka: -1..1, kb: -1..1) -> 0..0 {
    uses [ResidualTerm];
    updates dst[0] = v[0] - ka*a[0] - kb*b[0];
    updates dst[1] = v[1] - ka*a[1] - kb*b[1];
    updates dst[2] = v[2] - ka*a[2] - kb*b[2];
    updates dst[3] = v[3] - ka*a[3] - kb*b[3];
    updates dst[4] = v[4] - ka*a[4] - kb*b[4];
    updates dst[5] = v[5] - ka*a[5] - kb*b[5];
    updates dst[6] = v[6] - ka*a[6] - kb*b[6];
    updates dst[7] = v[7] - ka*a[7] - kb*b[7];
    updates dst[8] = v[8] - ka*a[8] - kb*b[8];
    updates dst[9] = v[9] - ka*a[9] - kb*b[9];
    updates dst[10] = v[10] - ka*a[10] - kb*b[10];
    updates dst[11] = v[11] - ka*a[11] - kb*b[11];
    updates dst[12] = v[12] - ka*a[12] - kb*b[12];
    updates dst[13] = v[13] - ka*a[13] - kb*b[13];
    updates dst[14] = v[14] - ka*a[14] - kb*b[14];
    updates dst[15] = v[15] - ka*a[15] - kb*b[15];
    ensures result == 0;
}
proc residualTerms implements ResidualTerms {
    [dst,residualTerm,v,a,b,ka,kb] dst[0] = residualTerm(v[0],a[0],b[0],ka,kb);
    [dst,residualTerm,v,a,b,ka,kb] dst[1] = residualTerm(v[1],a[1],b[1],ka,kb);
    [dst,residualTerm,v,a,b,ka,kb] dst[2] = residualTerm(v[2],a[2],b[2],ka,kb);
    [dst,residualTerm,v,a,b,ka,kb] dst[3] = residualTerm(v[3],a[3],b[3],ka,kb);
    [dst,residualTerm,v,a,b,ka,kb] dst[4] = residualTerm(v[4],a[4],b[4],ka,kb);
    [dst,residualTerm,v,a,b,ka,kb] dst[5] = residualTerm(v[5],a[5],b[5],ka,kb);
    [dst,residualTerm,v,a,b,ka,kb] dst[6] = residualTerm(v[6],a[6],b[6],ka,kb);
    [dst,residualTerm,v,a,b,ka,kb] dst[7] = residualTerm(v[7],a[7],b[7],ka,kb);
    [dst,residualTerm,v,a,b,ka,kb] dst[8] = residualTerm(v[8],a[8],b[8],ka,kb);
    [dst,residualTerm,v,a,b,ka,kb] dst[9] = residualTerm(v[9],a[9],b[9],ka,kb);
    [dst,residualTerm,v,a,b,ka,kb] dst[10] = residualTerm(v[10],a[10],b[10],ka,kb);
    [dst,residualTerm,v,a,b,ka,kb] dst[11] = residualTerm(v[11],a[11],b[11],ka,kb);
    [dst,residualTerm,v,a,b,ka,kb] dst[12] = residualTerm(v[12],a[12],b[12],ka,kb);
    [dst,residualTerm,v,a,b,ka,kb] dst[13] = residualTerm(v[13],a[13],b[13],ka,kb);
    [dst,residualTerm,v,a,b,ka,kb] dst[14] = residualTerm(v[14],a[14],b[14],ka,kb);
    [dst,residualTerm,v,a,b,ka,kb] dst[15] = residualTerm(v[15],a[15],b[15],ka,kb);
    [] return 0;
}

// For -R <= x <= R, both numerators lie in [0, 2R]. Their integer
// quotients by R+1 are exactly the indicators x<0 and x>0 respectively.
// This identity lets a caller sum all contributions without expanding
// their independent signs into paths. Only comparisons run in native code.
intent NegativePart<i64>(x: -54043195528445952..54043195528445952) -> -54043195528445952..0 {
    uses [];
    ensures result == x * ((54043195528445952 - x) / 54043195528445953);
}
fn negativePart implements NegativePart {
    return [x] = x < 0 ? x : 0;
}

intent LowerEnvelope<i64>(terms[16]: -54043195528445952..54043195528445952, base: -54043195528445952..54043195528445952)
    -> -918734323983581184..54043195528445952 {
    uses [NegativePart];
    ensures result == base
        + terms[0] * ((54043195528445952 - terms[0]) / 54043195528445953)
        + terms[1] * ((54043195528445952 - terms[1]) / 54043195528445953)
        + terms[2] * ((54043195528445952 - terms[2]) / 54043195528445953)
        + terms[3] * ((54043195528445952 - terms[3]) / 54043195528445953)
        + terms[4] * ((54043195528445952 - terms[4]) / 54043195528445953)
        + terms[5] * ((54043195528445952 - terms[5]) / 54043195528445953)
        + terms[6] * ((54043195528445952 - terms[6]) / 54043195528445953)
        + terms[7] * ((54043195528445952 - terms[7]) / 54043195528445953)
        + terms[8] * ((54043195528445952 - terms[8]) / 54043195528445953)
        + terms[9] * ((54043195528445952 - terms[9]) / 54043195528445953)
        + terms[10] * ((54043195528445952 - terms[10]) / 54043195528445953)
        + terms[11] * ((54043195528445952 - terms[11]) / 54043195528445953)
        + terms[12] * ((54043195528445952 - terms[12]) / 54043195528445953)
        + terms[13] * ((54043195528445952 - terms[13]) / 54043195528445953)
        + terms[14] * ((54043195528445952 - terms[14]) / 54043195528445953)
        + terms[15] * ((54043195528445952 - terms[15]) / 54043195528445953);
}
fn lowerEnvelope implements LowerEnvelope {
    return [base,negativePart,terms] = base
        + negativePart(terms[0])
        + negativePart(terms[1])
        + negativePart(terms[2])
        + negativePart(terms[3])
        + negativePart(terms[4])
        + negativePart(terms[5])
        + negativePart(terms[6])
        + negativePart(terms[7])
        + negativePart(terms[8])
        + negativePart(terms[9])
        + negativePart(terms[10])
        + negativePart(terms[11])
        + negativePart(terms[12])
        + negativePart(terms[13])
        + negativePart(terms[14])
        + negativePart(terms[15]);
}

intent PositivePart<i64>(x: -54043195528445952..54043195528445952) -> 0..54043195528445952 {
    uses [];
    ensures result == x * ((54043195528445952 + x) / 54043195528445953);
}
fn positivePart implements PositivePart {
    return [x] = x > 0 ? x : 0;
}

intent UpperEnvelope<i64>(terms[16]: -54043195528445952..54043195528445952, base: -54043195528445952..54043195528445952)
    -> -54043195528445952..918734323983581184 {
    uses [PositivePart];
    ensures result == base
        + terms[0] * ((54043195528445952 + terms[0]) / 54043195528445953)
        + terms[1] * ((54043195528445952 + terms[1]) / 54043195528445953)
        + terms[2] * ((54043195528445952 + terms[2]) / 54043195528445953)
        + terms[3] * ((54043195528445952 + terms[3]) / 54043195528445953)
        + terms[4] * ((54043195528445952 + terms[4]) / 54043195528445953)
        + terms[5] * ((54043195528445952 + terms[5]) / 54043195528445953)
        + terms[6] * ((54043195528445952 + terms[6]) / 54043195528445953)
        + terms[7] * ((54043195528445952 + terms[7]) / 54043195528445953)
        + terms[8] * ((54043195528445952 + terms[8]) / 54043195528445953)
        + terms[9] * ((54043195528445952 + terms[9]) / 54043195528445953)
        + terms[10] * ((54043195528445952 + terms[10]) / 54043195528445953)
        + terms[11] * ((54043195528445952 + terms[11]) / 54043195528445953)
        + terms[12] * ((54043195528445952 + terms[12]) / 54043195528445953)
        + terms[13] * ((54043195528445952 + terms[13]) / 54043195528445953)
        + terms[14] * ((54043195528445952 + terms[14]) / 54043195528445953)
        + terms[15] * ((54043195528445952 + terms[15]) / 54043195528445953);
}
fn upperEnvelope implements UpperEnvelope {
    return [base,positivePart,terms] = base
        + positivePart(terms[0])
        + positivePart(terms[1])
        + positivePart(terms[2])
        + positivePart(terms[3])
        + positivePart(terms[4])
        + positivePart(terms[5])
        + positivePart(terms[6])
        + positivePart(terms[7])
        + positivePart(terms[8])
        + positivePart(terms[9])
        + positivePart(terms[10])
        + positivePart(terms[11])
        + positivePart(terms[12])
        + positivePart(terms[13])
        + positivePart(terms[14])
        + positivePart(terms[15]);
}

