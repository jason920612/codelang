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
    return [coefficient,originalSign] = coefficient * originalSign;
}

intent ResidualTerm<i64>(value: -18014398509481984..18014398509481984, a: -18014398509481984..18014398509481984,
                         b: -18014398509481984..18014398509481984, ka: -1..1, kb: -1..1) -> -54043195528445952..54043195528445952 {
    uses [];
    ensures result == value - ka*a - kb*b;
}
fn residualTerm implements ResidualTerm {
    return [value,ka,a,kb,b] = value - ka*a - kb*b;
}

intent ResidualTerms<i64>(dst[16]: -9223372036854775808..9223372036854775807, v[16]: -18014398509481984..18014398509481984,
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
    [] var axis: 0..16 = 0;
    [axis] while (axis < 16)
        invariant [axis] axis <= 16;
        decreases [axis] 16-axis;
    {
        [dst,residualTerm,v,axis,a,b,ka,kb] dst[axis] = residualTerm(v[axis],a[axis],b[axis],ka,kb);
        [axis] axis = axis+1;
    }
    [] return 0;
}

// For -R <= x <= R, (R-x)/(R+1) is the indicator x<0.
// The upper envelope follows from x - min(0,x) in ProjectFact.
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

// With M = 2^54, truncating x/(M+1) gives zero exactly on [-M,M].
// Even at INT64_MIN its magnitude is at most 511. Squaring prevents
// cancellation. The sum fits in 17 * 511^2 and valid rows skip division.
intent CoefficientExcess<i64>(x: -9223372036854775808..9223372036854775807) -> 0..261121 {
    uses [FitsCoefficient];
    ensures result == (x / 18014398509481985) * (x / 18014398509481985) &&
        (result == 0 ? 1 : 0) == (x >= -18014398509481984 && x <= 18014398509481984 ? 1 : 0);
}
proc coefficientExcess implements CoefficientExcess {
    [fitsCoefficient,x] if (fitsCoefficient(x) == 1) { [] return 0; }
    [x] var q = x / 18014398509481985;
    [q] return q*q;
}

intent RowExcess<i64>(base: -9223372036854775808..9223372036854775807,
        terms[16]: -9223372036854775808..9223372036854775807) -> 0..4439057 {
    uses [CoefficientExcess];
    ensures result == (base / 18014398509481985) * (base / 18014398509481985) +
        (terms[0] / 18014398509481985) * (terms[0] / 18014398509481985) +
        (terms[1] / 18014398509481985) * (terms[1] / 18014398509481985) +
        (terms[2] / 18014398509481985) * (terms[2] / 18014398509481985) +
        (terms[3] / 18014398509481985) * (terms[3] / 18014398509481985) +
        (terms[4] / 18014398509481985) * (terms[4] / 18014398509481985) +
        (terms[5] / 18014398509481985) * (terms[5] / 18014398509481985) +
        (terms[6] / 18014398509481985) * (terms[6] / 18014398509481985) +
        (terms[7] / 18014398509481985) * (terms[7] / 18014398509481985) +
        (terms[8] / 18014398509481985) * (terms[8] / 18014398509481985) +
        (terms[9] / 18014398509481985) * (terms[9] / 18014398509481985) +
        (terms[10] / 18014398509481985) * (terms[10] / 18014398509481985) +
        (terms[11] / 18014398509481985) * (terms[11] / 18014398509481985) +
        (terms[12] / 18014398509481985) * (terms[12] / 18014398509481985) +
        (terms[13] / 18014398509481985) * (terms[13] / 18014398509481985) +
        (terms[14] / 18014398509481985) * (terms[14] / 18014398509481985) +
        (terms[15] / 18014398509481985) * (terms[15] / 18014398509481985);
}
fn rowExcess implements RowExcess {
    return [coefficientExcess,base,terms] = coefficientExcess(base) +
        coefficientExcess(terms[0]) +
        coefficientExcess(terms[1]) +
        coefficientExcess(terms[2]) +
        coefficientExcess(terms[3]) +
        coefficientExcess(terms[4]) +
        coefficientExcess(terms[5]) +
        coefficientExcess(terms[6]) +
        coefficientExcess(terms[7]) +
        coefficientExcess(terms[8]) +
        coefficientExcess(terms[9]) +
        coefficientExcess(terms[10]) +
        coefficientExcess(terms[11]) +
        coefficientExcess(terms[12]) +
        coefficientExcess(terms[13]) +
        coefficientExcess(terms[14]) +
        coefficientExcess(terms[15]);
}

// A contradictory interval is not a successful range proof.
// Return zero only when more evidence may help.
intent RangeState<i64>(minimum: -9223372036854775808..9223372036854775807,
                       maximum: -9223372036854775808..9223372036854775807,
                       floor: -9223372036854775808..9223372036854775807,
                       ceiling: -9223372036854775808..9223372036854775807) -> -1..1 {
    uses [];
    ensures result == (minimum > maximum ? -1 :
        minimum >= floor && maximum <= ceiling ? 1 : 0);
}
proc rangeState implements RangeState {
    [minimum,maximum] if (minimum > maximum) { [] return -1; }
    [minimum,maximum,floor,ceiling] return minimum < floor || maximum > ceiling ? 0 : 1;
}

// A zero row has no pivot. A nonzero coefficient only suggests a
// ratio. ZeroMultiple must still certify every coordinate.
intent FirstAxis<i64>(terms[16]: -18014398509481984..18014398509481984) -> 0..16 {
    uses [];
    ensures result == (
        terms[0] != 0 ? 0 : terms[1] != 0 ? 1 : terms[2] != 0 ? 2 :
        terms[3] != 0 ? 3 : terms[4] != 0 ? 4 : terms[5] != 0 ? 5 :
        terms[6] != 0 ? 6 : terms[7] != 0 ? 7 : terms[8] != 0 ? 8 :
        terms[9] != 0 ? 9 : terms[10] != 0 ? 10 : terms[11] != 0 ? 11 :
        terms[12] != 0 ? 12 : terms[13] != 0 ? 13 : terms[14] != 0 ? 14 :
        terms[15] != 0 ? 15 : 16);
}
proc firstAxis implements FirstAxis {
    [terms] if (terms[0] != 0) { [] return 0; }
    [terms] if (terms[1] != 0) { [] return 1; }
    [terms] if (terms[2] != 0) { [] return 2; }
    [terms] if (terms[3] != 0) { [] return 3; }
    [terms] if (terms[4] != 0) { [] return 4; }
    [terms] if (terms[5] != 0) { [] return 5; }
    [terms] if (terms[6] != 0) { [] return 6; }
    [terms] if (terms[7] != 0) { [] return 7; }
    [terms] if (terms[8] != 0) { [] return 8; }
    [terms] if (terms[9] != 0) { [] return 9; }
    [terms] if (terms[10] != 0) { [] return 10; }
    [terms] if (terms[11] != 0) { [] return 11; }
    [terms] if (terms[12] != 0) { [] return 12; }
    [terms] if (terms[13] != 0) { [] return 13; }
    [terms] if (terms[14] != 0) { [] return 14; }
    [terms] if (terms[15] != 0) { [] return 15; }
    [] return 16;
}

// In V = v + k*(A-a), the boundary for an integer fact A is
// v + k*direction - k*a. Reserve 3M+1 for a rejected product.
intent ScaledBound<i64>(v: -18014398509481984..18014398509481984,
                        base: -18014398509481984..18014398509481984,
                        multiplier: -18014398509481984..18014398509481984,
                        side: -1..1) -> -54043195528445952..54043195528445953 {
    uses [];
    ensures result == (multiplier == 0 ? 54043195528445953 :
        multiplier > 0 ? (base < -18014398509481984 / multiplier || base > 18014398509481984 / multiplier ?
            54043195528445953 : v - multiplier*base + multiplier*side) :
        (base < 18014398509481984 / multiplier || base > -18014398509481984 / multiplier ?
            54043195528445953 : v - multiplier*base + multiplier*side));
}
proc scaledBound implements ScaledBound {
    [multiplier] if (multiplier == 0) { [] return 54043195528445953; }
    [multiplier] if (multiplier > 0) {
        [base,multiplier] if (base < -18014398509481984 / multiplier || base > 18014398509481984 / multiplier) {
            [] return 54043195528445953;
        }
    } else {
        [base,multiplier] if (base < 18014398509481984 / multiplier || base > -18014398509481984 / multiplier) {
            [] return 54043195528445953;
        }
    }
    [v,multiplier,base,side] return v - multiplier*base + multiplier*side;
}

// If A = base + k*(V-v), solve the integer boundary in the
// direction of k*side. An inexact equality supplies no bound.
intent DividedBound<i64>(v: -18014398509481984..18014398509481984,
                         base: -18014398509481984..18014398509481984,
                         multiplier: -18014398509481984..18014398509481984,
                         side: -1..1) -> -36028797018963970..54043195528445953 {
    uses [];
    requires multiplier != 0;
    ensures result == ((side-base) % multiplier == 0 ? v + (side-base)/multiplier :
        side == 0 ? 54043195528445953 :
        v + (side-base)/multiplier + (side*(side-base) > 0 ? (multiplier > 0 ? side : -side) : 0));
}
fn dividedBound implements DividedBound {
    return [side,base,multiplier,v] = ((side-base) % multiplier == 0 ? v + (side-base)/multiplier :
        side == 0 ? 54043195528445953 :
        v + (side-base)/multiplier + (side*(side-base) > 0 ? (multiplier > 0 ? side : -side) : 0));
}

// An equality can constrain both endpoints. The out-of-range marker
// must not change either endpoint, even for a nonempty interval.
intent ApplyBound<i64>(left[1]: -9223372036854775808..9223372036854775807,
                       right[1]: -9223372036854775808..9223372036854775807,
                       limit: -54043195528445952..54043195528445953,
                       multiplier: -18014398509481984..18014398509481984,
                       side: -1..1) -> 0..0 {
    uses [];
    requires multiplier != 0;
    updates left[0] = limit != 54043195528445953 && multiplier*side >= 0 && limit > left[0] ? limit : left[0];
    updates right[0] = limit != 54043195528445953 && multiplier*side <= 0 && limit < right[0] ? limit : right[0];
    ensures result == 0;
}
proc applyBound implements ApplyBound {
    [multiplier,side] var sense = multiplier*side;
    [left,limit,sense] left[0] = limit != 54043195528445953 && sense >= 0 && limit > left[0] ? limit : left[0];
    [right,limit,sense] right[0] = limit != 54043195528445953 && sense <= 0 && limit < right[0] ? limit : right[0];
    [] return 0;
}

// FirstAxis selects a nonzero fact. Truncation toward zero gives
// wanted / fact != 0 exactly when |wanted| >= |fact|, including ties.
// Zero rejects a zero target or a pair with no integral ratio. Only a
// nonzero result may select rows for the full sixteen-coordinate check.
intent PivotScale<i64>(plan[16]: -9223372036854775808..9223372036854775807,
                       premise: 1..32, value: 1..32767,
                       fact: -18014398509481984..18014398509481984,
                       wanted: -18014398509481984..18014398509481984)
    -> -18014398509481984..18014398509481984 {
    uses [];
    requires fact != 0;
    updates plan[0] = wanted / fact != 0 ? 0 : 1;
    updates plan[1] = wanted / fact != 0 ? value : premise;
    updates plan[2] = wanted / fact != 0 ? premise : value;
    ensures result == (wanted / fact != 0 ? (wanted % fact == 0 ? wanted / fact : 0) :
        wanted != 0 && fact % wanted == 0 ? fact / wanted : 0);
}
proc pivotScale implements PivotScale {
    [wanted,fact] if (wanted / fact != 0) {
        [plan] plan[0] = 0;
        [plan,value] plan[1] = value;
        [plan,premise] plan[2] = premise;
        [wanted,fact] return wanted % fact == 0 ? wanted / fact : 0;
    }
    [plan] plan[0] = 1;
    [plan,premise] plan[1] = premise;
    [plan,value] plan[2] = value;
    [wanted] if (wanted == 0) { [] return 0; }
    [fact,wanted] return fact % wanted == 0 ? fact / wanted : 0;
}

// Position zero starts a pair. Each later call consumes the last
// emitted pair and prepares its successor. Zero ends the sequence.
// Opposite strict signs require opposite weights. An equality permits
// every orientation, with equal weights visited first.
intent ProjectionPair<i64>(weights[16]: -9223372036854775808..9223372036854775807,
                           prior: 0..4, sideA: -1..1, sideB: -1..1) -> 0..4 {
    uses [PremiseSign];
    requires sideA*sideB == 0 || prior <= 2;
    updates weights[1] = prior == 1 ? 0 : prior == 2 || prior == 4 ? -1 : 1;
    updates weights[2] = prior == 1 ? 0 : prior == 0 ? (sideA*sideB < 0 ? -1 : 1) :
        prior == 2 && sideA*sideB <= 0 ? 1 : -1;
    ensures result == (prior == 0 ? (sideA*sideB == 0 ? 4 : 2) : prior - 1);
}
proc projectionPair implements ProjectionPair {
    [premiseSign,sideA,sideB] var signs: -1..1 = premiseSign(sideA,sideB);
    [prior,signs] var remaining: 0..4 = prior == 0 ? (signs == 0 ? 4 : 2) : prior - 1;
    [remaining] var first: -1..1 = remaining == 0 ? 0 : remaining == 2 || remaining == 4 ? 1 : -1;
    [weights,first] weights[1] = first;
    [weights,first,remaining,signs] weights[2] = signs != 1 && remaining <= 2 ? -first : first;
    [remaining] return remaining;
}

// Every term equals its negative part plus its positive part. Thus
// lower + upper = 2*base + sum(terms). Compute only the lower envelope.
// The contract uses the integer indicator for x < 0 from NegativePart.
// da = ka * sideA and db = kb * sideB belong to {-1,0,1}.
// Each positive premise adds at least one to a lower endpoint. Each
// negative premise subtracts at least one from an upper endpoint.
// (1+da)*(1+db) is positive exactly when neither premise is negative.
// (1-da)*(1-db) tests the opposite direction. Both products fit 0..4.
// In units of 3 * 2^54 the sum is in [-18,18] and the lower envelope
// in [-17,1]. Their difference fits [-19,35], with room for both signs.
intent ProjectFact<i64>(left[1]: -9223372036854775808..9223372036854775807,
    right[1]: -9223372036854775808..9223372036854775807,
    terms[16]: -54043195528445952..54043195528445952,
    base: -54043195528445952..54043195528445952, ka: -1..1, kb: -1..1, sideA: -1..1, sideB: -1..1) -> 0..0 {
    uses [LowerEnvelope,PremiseSign];
    updates left[0] = (1 + ka*sideA) * (1 + kb*sideB) > 0 && (base
        + terms[0]*((54043195528445952 - terms[0])/54043195528445953)
        + terms[1]*((54043195528445952 - terms[1])/54043195528445953)
        + terms[2]*((54043195528445952 - terms[2])/54043195528445953)
        + terms[3]*((54043195528445952 - terms[3])/54043195528445953)
        + terms[4]*((54043195528445952 - terms[4])/54043195528445953)
        + terms[5]*((54043195528445952 - terms[5])/54043195528445953)
        + terms[6]*((54043195528445952 - terms[6])/54043195528445953)
        + terms[7]*((54043195528445952 - terms[7])/54043195528445953)
        + terms[8]*((54043195528445952 - terms[8])/54043195528445953)
        + terms[9]*((54043195528445952 - terms[9])/54043195528445953)
        + terms[10]*((54043195528445952 - terms[10])/54043195528445953)
        + terms[11]*((54043195528445952 - terms[11])/54043195528445953)
        + terms[12]*((54043195528445952 - terms[12])/54043195528445953)
        + terms[13]*((54043195528445952 - terms[13])/54043195528445953)
        + terms[14]*((54043195528445952 - terms[14])/54043195528445953)
        + terms[15]*((54043195528445952 - terms[15])/54043195528445953) + ka*sideA + kb*sideB) > left[0] ?
        (base
        + terms[0]*((54043195528445952 - terms[0])/54043195528445953)
        + terms[1]*((54043195528445952 - terms[1])/54043195528445953)
        + terms[2]*((54043195528445952 - terms[2])/54043195528445953)
        + terms[3]*((54043195528445952 - terms[3])/54043195528445953)
        + terms[4]*((54043195528445952 - terms[4])/54043195528445953)
        + terms[5]*((54043195528445952 - terms[5])/54043195528445953)
        + terms[6]*((54043195528445952 - terms[6])/54043195528445953)
        + terms[7]*((54043195528445952 - terms[7])/54043195528445953)
        + terms[8]*((54043195528445952 - terms[8])/54043195528445953)
        + terms[9]*((54043195528445952 - terms[9])/54043195528445953)
        + terms[10]*((54043195528445952 - terms[10])/54043195528445953)
        + terms[11]*((54043195528445952 - terms[11])/54043195528445953)
        + terms[12]*((54043195528445952 - terms[12])/54043195528445953)
        + terms[13]*((54043195528445952 - terms[13])/54043195528445953)
        + terms[14]*((54043195528445952 - terms[14])/54043195528445953)
        + terms[15]*((54043195528445952 - terms[15])/54043195528445953) + ka*sideA + kb*sideB) : left[0];
    updates right[0] = (1 - ka*sideA) * (1 - kb*sideB) > 0 && ((base + base
        + terms[0] + terms[1] + terms[2] + terms[3]
        + terms[4] + terms[5] + terms[6] + terms[7]
        + terms[8] + terms[9] + terms[10] + terms[11]
        + terms[12] + terms[13] + terms[14] + terms[15]) - (base
        + terms[0]*((54043195528445952 - terms[0])/54043195528445953)
        + terms[1]*((54043195528445952 - terms[1])/54043195528445953)
        + terms[2]*((54043195528445952 - terms[2])/54043195528445953)
        + terms[3]*((54043195528445952 - terms[3])/54043195528445953)
        + terms[4]*((54043195528445952 - terms[4])/54043195528445953)
        + terms[5]*((54043195528445952 - terms[5])/54043195528445953)
        + terms[6]*((54043195528445952 - terms[6])/54043195528445953)
        + terms[7]*((54043195528445952 - terms[7])/54043195528445953)
        + terms[8]*((54043195528445952 - terms[8])/54043195528445953)
        + terms[9]*((54043195528445952 - terms[9])/54043195528445953)
        + terms[10]*((54043195528445952 - terms[10])/54043195528445953)
        + terms[11]*((54043195528445952 - terms[11])/54043195528445953)
        + terms[12]*((54043195528445952 - terms[12])/54043195528445953)
        + terms[13]*((54043195528445952 - terms[13])/54043195528445953)
        + terms[14]*((54043195528445952 - terms[14])/54043195528445953)
        + terms[15]*((54043195528445952 - terms[15])/54043195528445953)) + ka*sideA + kb*sideB) < right[0] ?
        ((base + base
        + terms[0] + terms[1] + terms[2] + terms[3]
        + terms[4] + terms[5] + terms[6] + terms[7]
        + terms[8] + terms[9] + terms[10] + terms[11]
        + terms[12] + terms[13] + terms[14] + terms[15]) - (base
        + terms[0]*((54043195528445952 - terms[0])/54043195528445953)
        + terms[1]*((54043195528445952 - terms[1])/54043195528445953)
        + terms[2]*((54043195528445952 - terms[2])/54043195528445953)
        + terms[3]*((54043195528445952 - terms[3])/54043195528445953)
        + terms[4]*((54043195528445952 - terms[4])/54043195528445953)
        + terms[5]*((54043195528445952 - terms[5])/54043195528445953)
        + terms[6]*((54043195528445952 - terms[6])/54043195528445953)
        + terms[7]*((54043195528445952 - terms[7])/54043195528445953)
        + terms[8]*((54043195528445952 - terms[8])/54043195528445953)
        + terms[9]*((54043195528445952 - terms[9])/54043195528445953)
        + terms[10]*((54043195528445952 - terms[10])/54043195528445953)
        + terms[11]*((54043195528445952 - terms[11])/54043195528445953)
        + terms[12]*((54043195528445952 - terms[12])/54043195528445953)
        + terms[13]*((54043195528445952 - terms[13])/54043195528445953)
        + terms[14]*((54043195528445952 - terms[14])/54043195528445953)
        + terms[15]*((54043195528445952 - terms[15])/54043195528445953)) + ka*sideA + kb*sideB) : right[0];
    ensures result == 0;
}
proc projectFact implements ProjectFact {
    [lowerEnvelope,terms,base] var lowerBound = lowerEnvelope(terms,base);
    [base,terms,lowerBound] var upperBound = (base + base
        + terms[0] + terms[1] + terms[2] + terms[3]
        + terms[4] + terms[5] + terms[6] + terms[7]
        + terms[8] + terms[9] + terms[10] + terms[11]
        + terms[12] + terms[13] + terms[14] + terms[15]) - lowerBound;
    [premiseSign,ka,sideA] var da = premiseSign(ka,sideA);
    [premiseSign,kb,sideB] var db = premiseSign(kb,sideB);
    [lowerBound,da,db] var lowCandidate = lowerBound + da + db;
    [upperBound,da,db] var highCandidate = upperBound + da + db;
    [left,da,db,lowCandidate] left[0] = (1 + da) * (1 + db) > 0 && lowCandidate > left[0] ? lowCandidate : left[0];
    [right,da,db,highCandidate] right[0] = (1 - da) * (1 - db) > 0 && highCandidate < right[0] ? highCandidate : right[0];
    [] return 0;
}
