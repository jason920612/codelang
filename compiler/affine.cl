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
// non-singleton inside the exact box can request a coordinate. Return
// its width, or zero if this row should keep its initial opacity.
intent InitInterval<i64>(lowerCell[1]: -9223372036854775808..9223372036854775807,
    upperCell[1]: -9223372036854775808..9223372036854775807,
    originCell[1]: -9223372036854775808..9223372036854775807,
    flags[1]: 0..1, a: -9223372036854775808..9223372036854775807,
    b: -9223372036854775808..9223372036854775807, mode: 0..2) -> 0..18014398509481984 {
    uses [AffineBox];
    requires (mode != 2 || b == 0) && (mode != 1 || a <= b);
    updates lowerCell[0] = a;
    updates upperCell[0] = mode == 2 ? a : b;
    updates originCell[0] = a;
    updates flags[0] = ((mode == 2 || a == b) && a >= -9007199254740992 && a <= 9007199254740992 ? 0 : 1);
    ensures result == (mode == 1 && a >= -9007199254740992 && b <= 9007199254740992 ? b-a : 0);
}
proc initInterval implements InitInterval {
    [mode,a,b] var endValue = mode == 2 ? a : b;
    [lowerCell,a] lowerCell[0] = a;
    [upperCell,endValue] upperCell[0] = endValue;
    [originCell,a] originCell[0] = a;
    [smallBox,a,endValue] var small = smallBox(a,endValue);
    [flags,a,endValue,small] flags[0] = a != endValue || small == 0 ? 1 : 0;
    [mode,small,b,a] return mode == 1 && small == 1 ? b-a : 0;
    proof { split a at -9007199254740992; }
}

// Intervals start with all coefficients cleared. Only a positive
// request and a free axis may replace the current flag by exactness.
// A positive request at capacity leaves cell zero clear and the row opaque.
intent Arbitrary<i64>(countCell[1]: 0..16, flags[1]: 0..1,
    coefficient[1]: -9223372036854775808..9223372036854775807,
    width: 0..18014398509481984) -> 0..0 {
    uses [];
    updates countCell[0] = width > 0 && countCell[0] < 16 ? countCell[0]+1 : countCell[0];
    updates coefficient[0] = width > 0 && countCell[0] < 16 ? width : 0;
    updates flags[0] = width == 0 ? flags[0] : countCell[0] < 16 ? 0 : 1;
    ensures result == 0;
}
proc arbitrary implements Arbitrary {
    [width,countCell] var fresh = width != 0 && countCell[0] < 16 ? 1 : 0;
    [flags,fresh,width] flags[0] = width == 0 ? flags[0] : 1 - fresh;
    [coefficient,fresh,width] coefficient[0] = fresh == 1 ? width : 0;
    [countCell,fresh] countCell[0] = countCell[0] + fresh;
    [] return 0;
}

// The first scalar input is row 33. Each scalar, even a singleton or
// one outside the affine box, reserves one column. Views reserve neither.
// Consult only the original frame after its entry witness has been tried.
intent ScalarAxis(rowId: 33..32767, position: 0..63, parameters: 0..8,
                  frameId: -32767..65535, entry: 0..1) -> -1..7 {
    uses [];
    ensures result == (frameId == 0 && entry == 0 && position < parameters &&
                       rowId <= 33+position ? rowId-33 : -1);
}
proc scalarAxis implements ScalarAxis {
    [frameId,entry] if (frameId != 0 || entry != 0) { [] return -1; }
    [position,parameters] if (position >= parameters) { [] return -1; }
    [rowId,position] return rowId > 33+position ? -1 : rowId-33;
}

// A previously opaque scalar has no nonzero coefficient. Reuse its
// reserved column once, with the bounds proved on this path. Subsequent
// narrower reads must keep this same basis. Use the i32 box so a full
// span leaves at least 22 bits for scaling the recovered coordinate.
intent GuardBasis<i64>(base[1]: -9223372036854775808..9223372036854775807,
        spanCell[1]: 0..18014398509481984, flags[1]: 0..1, recovered[1]: 0..1,
        left: -9223372036854775808..9223372036854775807,
        right: -9223372036854775808..9223372036854775807) -> 0..0 {
    uses [];
    requires flags[0] == 1 && spanCell[0] == 0;
    updates base[0] = left <= right && left >= -2147483648 && right <= 2147483647 ? left : base[0];
    updates spanCell[0] = left <= right && left >= -2147483648 && right <= 2147483647 ? right-left : 0;
    updates flags[0] = left <= right && left >= -2147483648 && right <= 2147483647 ? 0 : 1;
    updates recovered[0] = left <= right && left >= -2147483648 && right <= 2147483647 ? 1 : recovered[0];
    ensures result == 0;
}
proc guardBasis implements GuardBasis {
    [left,right] if (left > right || left < -2147483648 || right > 2147483647) {
        [base] base[0] = base[0];
        [spanCell] spanCell[0] = 0;
        [flags] flags[0] = 1;
        [recovered] recovered[0] = recovered[0];
        [] return 0;
    }
    [base,left] base[0] = left;
    [spanCell,right,left] spanCell[0] = right-left;
    [flags] flags[0] = 0;
    [recovered] recovered[0] = 1;
    [] return 0;
}

// A negative source encodes a scalar argument and a positive source denotes
// an expression reading a cell. In the latter case the key is a value row.
intent EntryAxis(rows[16]: 0..32767, sources[16]: -8..262143, keys[16]: 0..32767,
    position: 0..15, rowId: 33..32767, sourceId: -8..262143, keyId: 0..32767) -> 1..16 {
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
    [a,b] return
        a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3] &&
        a[4] == b[4] && a[5] == b[5] && a[6] == b[6] && a[7] == b[7] &&
        a[8] == b[8] && a[9] == b[9] && a[10] == b[10] && a[11] == b[11] &&
        a[12] == b[12] && a[13] == b[13] && a[14] == b[14] && a[15] == b[15] ? 1 : 0;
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

// M=2^54. For -2M <= x <= M, (2M+x)/(2M+1) is one exactly when
// x>0. Only the proof needs division. The machine code compares to zero.
intent PositiveExcess<i64>(x: -36028797018963968..18014398509481984) -> 0..1 {
    uses [];
    ensures result == (36028797018963968+x)/36028797018963969;
}
fn positiveExcess implements PositiveExcess {
    return [x] = x>0 ? 1 : 0;
}

// Each axis contributes one exactly when it falls outside [-cap,cap].
// No terms can cancel. Both halves must pass before scaling the row.
intent ScaleExcess<i64>(terms[8]: -18014398509481984..18014398509481984, cap: 0..18014398509481984) -> 0..16 {
    uses [PositiveExcess];
    ensures result ==
        ((36028797018963968+(terms[0]-cap))/36028797018963969 + (36028797018963968+(-terms[0]-cap))/36028797018963969) +
        ((36028797018963968+(terms[1]-cap))/36028797018963969 + (36028797018963968+(-terms[1]-cap))/36028797018963969) +
        ((36028797018963968+(terms[2]-cap))/36028797018963969 + (36028797018963968+(-terms[2]-cap))/36028797018963969) +
        ((36028797018963968+(terms[3]-cap))/36028797018963969 + (36028797018963968+(-terms[3]-cap))/36028797018963969) +
        ((36028797018963968+(terms[4]-cap))/36028797018963969 + (36028797018963968+(-terms[4]-cap))/36028797018963969) +
        ((36028797018963968+(terms[5]-cap))/36028797018963969 + (36028797018963968+(-terms[5]-cap))/36028797018963969) +
        ((36028797018963968+(terms[6]-cap))/36028797018963969 + (36028797018963968+(-terms[6]-cap))/36028797018963969) +
        ((36028797018963968+(terms[7]-cap))/36028797018963969 + (36028797018963968+(-terms[7]-cap))/36028797018963969);
}
fn scaleExcess implements ScaleExcess {
    return [positiveExcess,terms,cap] =
        (positiveExcess(terms[0]-cap) + positiveExcess(-terms[0]-cap)) +
        (positiveExcess(terms[1]-cap) + positiveExcess(-terms[1]-cap)) +
        (positiveExcess(terms[2]-cap) + positiveExcess(-terms[2]-cap)) +
        (positiveExcess(terms[3]-cap) + positiveExcess(-terms[3]-cap)) +
        (positiveExcess(terms[4]-cap) + positiveExcess(-terms[4]-cap)) +
        (positiveExcess(terms[5]-cap) + positiveExcess(-terms[5]-cap)) +
        (positiveExcess(terms[6]-cap) + positiveExcess(-terms[6]-cap)) +
        (positiveExcess(terms[7]-cap) + positiveExcess(-terms[7]-cap));
}

// Check the common limits for the entire group before writing any cell.
intent ScaleTerms<i64>(dest[4]: -9223372036854775808..9223372036854775807,
    src[4]: -18014398509481984..18014398509481984, scale: -9223372036854775808..9223372036854775807,
    lowLimit: -18014398509481984..0, highLimit: 0..18014398509481984) -> 0..0 {
    uses [];
    requires (scale > 0 && lowLimit >= -18014398509481984/scale && highLimit <= 18014398509481984/scale ||
        scale < 0 && lowLimit >= 18014398509481984/scale && highLimit <= -18014398509481984/scale) &&
        src[0] >= lowLimit && src[0] <= highLimit &&
        src[1] >= lowLimit && src[1] <= highLimit &&
        src[2] >= lowLimit && src[2] <= highLimit &&
        src[3] >= lowLimit && src[3] <= highLimit;
    updates dest[0] = src[0]*scale;
    updates dest[1] = src[1]*scale;
    updates dest[2] = src[2]*scale;
    updates dest[3] = src[3]*scale;
    ensures result == 0;
}
proc scaleTerms implements ScaleTerms {
    [dest,src,scale] dest[0] = src[0]*scale;
    [dest,src,scale] dest[1] = src[1]*scale;
    [dest,src,scale] dest[2] = src[2]*scale;
    [dest,src,scale] dest[3] = src[3]*scale;
    [] return 0;
    proof { split scale at 0; }
}
