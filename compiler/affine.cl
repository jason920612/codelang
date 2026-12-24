// Only the row being initialized is borrowed from each proof table.
// A fresh symbolic row cannot inherit a stale axis, even after a rewind.
intent ClearTerms<i64>(terms[16]: -9223372036854775808..9223372036854775807) -> 0..0 {
    uses [];
    updates terms[0] = 0;
    updates terms[1] = 0;
    updates terms[2] = 0;
    updates terms[3] = 0;
    updates terms[4] = 0;
    updates terms[5] = 0;
    updates terms[6] = 0;
    updates terms[7] = 0;
    updates terms[8] = 0;
    updates terms[9] = 0;
    updates terms[10] = 0;
    updates terms[11] = 0;
    updates terms[12] = 0;
    updates terms[13] = 0;
    updates terms[14] = 0;
    updates terms[15] = 0;
    ensures result == 0;
}
proc clearTerms implements ClearTerms {
    [] var axis: 0..16 = 0;
    [axis] while (axis < 16)
        invariant [axis] axis <= 16;
        decreases [axis] 16-axis;
    {
        [terms,axis] terms[axis] = 0;
        [axis] axis = axis+1;
    }
    [] return 0;
}

// Mode 0 carries computed bounds, 1 introduces an independent input,
// and 2 constructs a constant from a single expression. Only a
// non-singleton input needs the separate coordinate allocation step.
intent InitInterval<i64>(lowerCell[1]: -9223372036854775808..9223372036854775807,
    upperCell[1]: -9223372036854775808..9223372036854775807,
    originCell[1]: -9223372036854775808..9223372036854775807,
    flags[1]: 0..1, a: -9223372036854775808..9223372036854775807,
    b: -9223372036854775808..9223372036854775807, mode: 0..2) -> 0..1 {
    uses [AffineBox];
    requires (mode != 2 || b == 0) && (mode != 1 || a <= b);
    updates lowerCell[0] = a;
    updates upperCell[0] = mode == 2 ? a : b;
    updates originCell[0] = a;
    updates flags[0] = ((mode == 2 || a == b) && a >= -9007199254740992 && a <= 9007199254740992 ? 0 : 1);
    ensures result == (mode == 1 && a < b ? 1 : 0);
}
proc initInterval implements InitInterval {
    [mode,a,b] var endValue = mode == 2 ? a : b;
    [lowerCell,a] lowerCell[0] = a;
    [upperCell,endValue] upperCell[0] = endValue;
    [originCell,a] originCell[0] = a;
    [flags,a,endValue,smallBox] flags[0] = a != endValue || smallBox(a,endValue) == 0 ? 1 : 0;
    [mode,a,endValue] return mode == 1 && a != endValue ? 1 : 0;
}

// A fresh independent interval can use one of the sixteen affine
// coordinates. A singleton needs no axis. If none remains or the
// endpoints exceed the exact box, keep the opaque representation.
// Only the selected coefficient in the freshly zeroed row is borrowed.
intent Arbitrary<i64>(countCell[1]: 0..16, flags[1]: 0..1,
    coefficient[1]: -9223372036854775808..9223372036854775807,
    left: -9223372036854775808..9223372036854775807,
    right: -9223372036854775808..9223372036854775807) -> 0..0 {
    uses [AffineBox];
    requires left <= right;
    updates countCell[0] = countCell[0] < 16 && left != right &&
        left >= -9007199254740992 && right <= 9007199254740992 ? countCell[0]+1 : countCell[0];
    updates coefficient[0] = countCell[0] < 16 && left != right &&
        left >= -9007199254740992 && right <= 9007199254740992 ? right-left : 0;
    updates flags[0] = (countCell[0] < 16 || left == right) &&
        left >= -9007199254740992 && right <= 9007199254740992 ? 0 : 1;
    ensures result == 0;
}
proc arbitrary implements Arbitrary {
    [smallBox,left,right] var small = smallBox(left,right);
    [small,countCell,left,right] var fresh = small == 1 && countCell[0] < 16 && left != right ? 1 : 0;
    [flags,fresh,small,left,right] flags[0] = fresh == 1 || small == 1 && left == right ? 0 : 1;
    [coefficient,fresh,right,left] coefficient[0] = fresh == 1 ? right-left : 0;
    [countCell,fresh] countCell[0] = countCell[0] + fresh;
    [] return 0;
}

// A negative source encodes a scalar argument and a positive source denotes
// an expression reading a cell. In the latter case the key is a value row.
intent EntryAxis(rows[16]: 0..32767, sources[16]: -8..65535, keys[16]: 0..32767,
    position: 0..15, rowId: 33..32767, sourceId: -8..65535, keyId: 0..32767) -> 1..16 {
    uses [];
    requires sourceId < 0 && keyId == 0 || sourceId > 0 && keyId > 0;
    updates rows[position] = rowId;
    updates sources[position] = sourceId;
    updates keys[position] = keyId;
    ensures result == position + 1;
}
proc entryAxis implements EntryAxis {
    [rows,position,rowId] rows[position] = rowId;
    [sources,position,sourceId] sources[position] = sourceId;
    [keys,position,keyId] keys[position] = keyId;
    [position] return position + 1;
}

// Filter by both exactness flags and the constants before borrowing
// any coefficient rows. Use zero for both constants to compare slopes.
intent MatchBases<i64>(unknownA: 0..1, unknownB: 0..1,
    baseA: -9223372036854775808..9223372036854775807, baseB: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (unknownA == 0 && unknownB == 0 && baseA == baseB ? 1 : 0);
}
fn matchBases implements MatchBases {
    return [unknownA,unknownB,baseA,baseB] = unknownA != 0 || unknownB != 0 || baseA != baseB ? 0 : 1;
}

// Every axis matters, including the final one. Compare the complete
// vectors only once the caller has established exact representations.
intent SameTerms<i64>(a[16]: -9223372036854775808..9223372036854775807,
                      b[16]: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (a[0] == b[0] &&
        a[1] == b[1] &&
        a[2] == b[2] &&
        a[3] == b[3] &&
        a[4] == b[4] &&
        a[5] == b[5] &&
        a[6] == b[6] &&
        a[7] == b[7] &&
        a[8] == b[8] &&
        a[9] == b[9] &&
        a[10] == b[10] &&
        a[11] == b[11] &&
        a[12] == b[12] &&
        a[13] == b[13] &&
        a[14] == b[14] &&
        a[15] == b[15] ? 1 : 0);
}
proc sameTerms implements SameTerms {
    [a,b] if (a[0] != b[0]) { [] return 0; }
    [a,b] if (a[1] != b[1]) { [] return 0; }
    [a,b] if (a[2] != b[2]) { [] return 0; }
    [a,b] if (a[3] != b[3]) { [] return 0; }
    [a,b] if (a[4] != b[4]) { [] return 0; }
    [a,b] if (a[5] != b[5]) { [] return 0; }
    [a,b] if (a[6] != b[6]) { [] return 0; }
    [a,b] if (a[7] != b[7]) { [] return 0; }
    [a,b] if (a[8] != b[8]) { [] return 0; }
    [a,b] if (a[9] != b[9]) { [] return 0; }
    [a,b] if (a[10] != b[10]) { [] return 0; }
    [a,b] if (a[11] != b[11]) { [] return 0; }
    [a,b] if (a[12] != b[12]) { [] return 0; }
    [a,b] if (a[13] != b[13]) { [] return 0; }
    [a,b] if (a[14] != b[14]) { [] return 0; }
    [a,b] if (a[15] != b[15]) { [] return 0; }
    [] return 1;
}

// For a difference in [-2M,2M], M = 2^54, truncation by M+1
// gives -1, 0 or 1. Its square is exactly the out-of-range bit.
// Sum those bits so that opposite signs cannot cancel. The executable
// checks the bound directly, without dividing any coefficients.
intent ExcessBit<i64>(x: -36028797018963968..36028797018963968) -> 0..1 {
    uses [FitsCoefficient];
    ensures result == (x / 18014398509481985) * (x / 18014398509481985);
}
fn excessBit implements ExcessBit {
    return [fitsCoefficient,x] = 1 - fitsCoefficient(x);
}

// A - k*B is a residual with a zero second weight. Every coordinate
// fits in [-2M,2M]. Overwrite the destination regardless of its prior
// contents. An out-of-budget row returns the opaque flag before projection.
// Constant zero operands let the C compiler omit the unused product.
intent DifferenceTerms<i64>(dst[16]: -9223372036854775808..9223372036854775807,
                            a[16]: -18014398509481984..18014398509481984,
                            b[16]: -18014398509481984..18014398509481984, k: -1..1) -> 0..1 {
    uses [ResidualTerm,ExcessBit];
    updates dst[0] = a[0] - k*b[0];
    updates dst[1] = a[1] - k*b[1];
    updates dst[2] = a[2] - k*b[2];
    updates dst[3] = a[3] - k*b[3];
    updates dst[4] = a[4] - k*b[4];
    updates dst[5] = a[5] - k*b[5];
    updates dst[6] = a[6] - k*b[6];
    updates dst[7] = a[7] - k*b[7];
    updates dst[8] = a[8] - k*b[8];
    updates dst[9] = a[9] - k*b[9];
    updates dst[10] = a[10] - k*b[10];
    updates dst[11] = a[11] - k*b[11];
    updates dst[12] = a[12] - k*b[12];
    updates dst[13] = a[13] - k*b[13];
    updates dst[14] = a[14] - k*b[14];
    updates dst[15] = a[15] - k*b[15];
    ensures result == (
        ((a[0] - k*b[0]) / 18014398509481985) * ((a[0] - k*b[0]) / 18014398509481985) +
        ((a[1] - k*b[1]) / 18014398509481985) * ((a[1] - k*b[1]) / 18014398509481985) +
        ((a[2] - k*b[2]) / 18014398509481985) * ((a[2] - k*b[2]) / 18014398509481985) +
        ((a[3] - k*b[3]) / 18014398509481985) * ((a[3] - k*b[3]) / 18014398509481985) +
        ((a[4] - k*b[4]) / 18014398509481985) * ((a[4] - k*b[4]) / 18014398509481985) +
        ((a[5] - k*b[5]) / 18014398509481985) * ((a[5] - k*b[5]) / 18014398509481985) +
        ((a[6] - k*b[6]) / 18014398509481985) * ((a[6] - k*b[6]) / 18014398509481985) +
        ((a[7] - k*b[7]) / 18014398509481985) * ((a[7] - k*b[7]) / 18014398509481985) +
        ((a[8] - k*b[8]) / 18014398509481985) * ((a[8] - k*b[8]) / 18014398509481985) +
        ((a[9] - k*b[9]) / 18014398509481985) * ((a[9] - k*b[9]) / 18014398509481985) +
        ((a[10] - k*b[10]) / 18014398509481985) * ((a[10] - k*b[10]) / 18014398509481985) +
        ((a[11] - k*b[11]) / 18014398509481985) * ((a[11] - k*b[11]) / 18014398509481985) +
        ((a[12] - k*b[12]) / 18014398509481985) * ((a[12] - k*b[12]) / 18014398509481985) +
        ((a[13] - k*b[13]) / 18014398509481985) * ((a[13] - k*b[13]) / 18014398509481985) +
        ((a[14] - k*b[14]) / 18014398509481985) * ((a[14] - k*b[14]) / 18014398509481985) +
        ((a[15] - k*b[15]) / 18014398509481985) * ((a[15] - k*b[15]) / 18014398509481985) == 0 ? 0 : 1);
}
proc differenceTerms implements DifferenceTerms {
    [] var axis: 0..16 = 0;
    [axis] while (axis < 16)
        invariant [axis] axis <= 16;
        decreases [axis] 16-axis;
    {
        [dst,residualTerm,a,axis,b,k] dst[axis] = residualTerm(a[axis],b[axis],0,k,0);
        [axis] axis = axis+1;
    }
    [excessBit,dst] return excessBit(dst[0]) +
        excessBit(dst[1]) +
        excessBit(dst[2]) +
        excessBit(dst[3]) +
        excessBit(dst[4]) +
        excessBit(dst[5]) +
        excessBit(dst[6]) +
        excessBit(dst[7]) +
        excessBit(dst[8]) +
        excessBit(dst[9]) +
        excessBit(dst[10]) +
        excessBit(dst[11]) +
        excessBit(dst[12]) +
        excessBit(dst[13]) +
        excessBit(dst[14]) +
        excessBit(dst[15]) == 0 ? 0 : 1;
}

// Both endpoints of the accepted interval must already be safe for
// this multiplier. The caller can reuse one pair for a complete row.
// A rejected coordinate leaves its destination unchanged.
intent ScaleCoordinate<i64>(dest[1]: -9223372036854775808..9223372036854775807,
    value: -9223372036854775808..9223372036854775807, scale: -9223372036854775808..9223372036854775807,
    lowLimit: -18014398509481984..0, highLimit: 0..18014398509481984) -> 0..1 {
    uses [];
    requires scale == 0 || scale > 0 && lowLimit >= -18014398509481984/scale && highLimit <= 18014398509481984/scale ||
        scale < 0 && lowLimit >= 18014398509481984/scale && highLimit <= -18014398509481984/scale;
    updates dest[0] = value < lowLimit || value > highLimit ? dest[0] : value*scale;
    ensures result == (value >= lowLimit && value <= highLimit ? 1 : 0) &&
        (result == 0 || value*scale >= -18014398509481984 && value*scale <= 18014398509481984);
}
proc scaleCoordinate implements ScaleCoordinate {
    [value,lowLimit,highLimit] if (value < lowLimit || value > highLimit) {
        [dest] dest[0] = dest[0];
        [] return 0;
    }
    [dest,value,scale] dest[0] = value*scale;
    [] return 1;
}

// For a nonzero scale, |x| <= floor(M/|scale|) implies |x*scale| <= M.
// Reject the minimum integer before taking its magnitude. A negative
// limit also rejects a zero scale or an origin already outside the cap.
intent ScaleLimit<i64>(scale: -9223372036854775808..9223372036854775807, base: -18014398509481984..18014398509481984) -> -1..18014398509481984 {
    uses [Absolute];
    ensures result == (scale == 0 || scale == -9223372036854775808 ? -1 :
        (base < 0 ? -base : base) > 18014398509481984 / (scale < 0 ? -scale : scale) ? -1 :
        18014398509481984 / (scale < 0 ? -scale : scale));
}
proc scaleLimit implements ScaleLimit {
    [scale] if (scale == 0 || scale == -9223372036854775808) { [] return -1; }
    [abs,scale] var cap: 0..18014398509481984 = 18014398509481984 / abs(scale);
    [abs,base,cap] return abs(base) > cap ? -1 : cap;
}

