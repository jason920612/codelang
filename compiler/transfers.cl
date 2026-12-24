// Copies use the input snapshot. A vector must preserve the value of
// every axis, including trailing zeroes, across path replay and cloning.
intent CopyTerms<i64>(dst[16]: -9223372036854775808..9223372036854775807,
                      src[16]: -9223372036854775808..9223372036854775807) -> 0..0 {
    uses [];
    updates dst[0] = src[0];
    updates dst[1] = src[1];
    updates dst[2] = src[2];
    updates dst[3] = src[3];
    updates dst[4] = src[4];
    updates dst[5] = src[5];
    updates dst[6] = src[6];
    updates dst[7] = src[7];
    updates dst[8] = src[8];
    updates dst[9] = src[9];
    updates dst[10] = src[10];
    updates dst[11] = src[11];
    updates dst[12] = src[12];
    updates dst[13] = src[13];
    updates dst[14] = src[14];
    updates dst[15] = src[15];
    ensures result == 0;
}
proc copyTerms implements CopyTerms {
    [dst,src] dst[0] = src[0];
    [dst,src] dst[1] = src[1];
    [dst,src] dst[2] = src[2];
    [dst,src] dst[3] = src[3];
    [dst,src] dst[4] = src[4];
    [dst,src] dst[5] = src[5];
    [dst,src] dst[6] = src[6];
    [dst,src] dst[7] = src[7];
    [dst,src] dst[8] = src[8];
    [dst,src] dst[9] = src[9];
    [dst,src] dst[10] = src[10];
    [dst,src] dst[11] = src[11];
    [dst,src] dst[12] = src[12];
    [dst,src] dst[13] = src[13];
    [dst,src] dst[14] = src[14];
    [dst,src] dst[15] = src[15];
    [] return 0;
}

intent CopyRange<i64>(
    left[1]: -9223372036854775808..9223372036854775807, oldLeft[1]: -9223372036854775808..9223372036854775807,
    right[1]: -9223372036854775808..9223372036854775807, oldRight[1]: -9223372036854775808..9223372036854775807,
    base[1]: -9223372036854775808..9223372036854775807, oldBase[1]: -9223372036854775808..9223372036854775807
) -> 0..0 {
    uses [];
    updates left[0] = oldLeft[0];
    updates right[0] = oldRight[0];
    updates base[0] = oldBase[0];
    ensures result == 0;
}
proc copyRange implements CopyRange {
    [left,oldLeft] left[0] = oldLeft[0];
    [right,oldRight] right[0] = oldRight[0];
    [base,oldBase] base[0] = oldBase[0];
    [] return 0;
}

// A clone denotes the same symbolic value, even for an opaque expression.
intent CopyTag(ids[1]: 0..32767, oldIds[1]: 0..32767, flags[1]: 0..1, oldFlags[1]: 0..1) -> 0..0 {
    uses [];
    requires oldIds[0] > 0;
    updates ids[0] = oldIds[0];
    updates flags[0] = oldFlags[0];
    ensures result == 0;
}
proc copyTag implements CopyTag {
    [ids,oldIds] ids[0] = oldIds[0];
    [flags,oldFlags] flags[0] = oldFlags[0];
    [] return 0;
}

// An empty intersection is represented by left > right. Do not clamp
// either endpoint to the other one and accidentally admit a value.
intent Narrow<i64>(left[1]: -9223372036854775808..9223372036854775807,
                   right[1]: -9223372036854775808..9223372036854775807,
                   minimum: -9223372036854775808..9223372036854775807,
                   maximum: -9223372036854775808..9223372036854775807) -> 0..0 {
    uses [Minimum,Maximum];
    updates left[0] = (left[0] < minimum ? minimum : left[0]);
    updates right[0] = (right[0] > maximum ? maximum : right[0]);
    ensures result == 0;
}
proc narrow implements Narrow {
    [left,max,minimum] left[0] = max(left[0],minimum);
    [right,min,maximum] right[0] = min(right[0],maximum);
    [] return 0;
}

// Lower and upper residuals must be applied to their respective ends.
// A positive and a negative premise together supply neither bound.
intent ProjectRange<i64>(left[1]: -9223372036854775808..9223372036854775807,
    right[1]: -9223372036854775808..9223372036854775807,
    lowR: -918734323983581184..918734323983581184, highR: -918734323983581184..918734323983581184,
    signA: -1..1, signB: -1..1) -> 0..0 {
    uses [ProjectBound];
    updates left[0] = (signA >= 0 && signB >= 0 && lowR + signA + signB > left[0] ?
        lowR + signA + signB : left[0]);
    updates right[0] = (signA <= 0 && signB <= 0 && highR + signA + signB < right[0] ?
        highR + signA + signB : right[0]);
    ensures result == 0;
}
proc projectRange implements ProjectRange {
    [left,projectBound,lowR,signA,signB] left[0] = projectBound(left[0],lowR,signA,signB,0);
    [right,projectBound,highR,signA,signB] right[0] = projectBound(right[0],highR,signA,signB,1);
    [] return 0;
}

