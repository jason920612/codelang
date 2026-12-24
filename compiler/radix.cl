// With truncation toward zero, a residual r belongs to p + r only
// when |r| < |d| and the nonzero product p and residual do not have
// opposite signs. A zero product permits either sign. The limit is the
// smallest possible |d|-1, including INT64_MIN as a divisor.
intent ResidualFits<i64>(lowPart: -9223372036854775808..9223372036854775807,
    highPart: -9223372036854775808..9223372036854775807,
    lowDigit: -9223372036854775808..9223372036854775807,
    highDigit: -9223372036854775808..9223372036854775807,
    limit: 0..9223372036854775807, subtracting: 0..1) -> 0..1 {
    uses [];
    ensures result == (lowDigit < -limit || highDigit > limit ? 0 :
        subtracting == 0 ?
            (lowPart < 0 && highDigit > 0 || highPart > 0 && lowDigit < 0 ? 0 : 1) :
            (lowPart < 0 && lowDigit < 0 || highPart > 0 && highDigit > 0 ? 0 : 1));
}
proc residualFits implements ResidualFits {
    [lowDigit,highDigit,limit] if (highDigit > limit || lowDigit < -limit) { [] return 0; }
    [subtracting] if (subtracting == 1) {
        [lowPart,lowDigit,highPart,highDigit] return (lowPart >= 0 || lowDigit >= 0) &&
            (highPart <= 0 || highDigit <= 0) ? 1 : 0;
    }
    [lowPart,highDigit,highPart,lowDigit] return (lowPart >= 0 || highDigit <= 0) &&
        (highPart <= 0 || lowDigit >= 0) ? 1 : 0;
}

// For p = (x/d)*d, truncation moves x toward zero by at most |d|-1.
// This uses neither abs(INT64_MIN) nor any out-of-range endpoint.
intent WholeEdge<i64>(endpoint: -9223372036854775808..9223372036854775807,
        limit: 0..9223372036854775807, upperEdge: 0..1) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == (upperEdge == 1 ?
        (endpoint >= 0 ? endpoint : endpoint >= -limit ? 0 : endpoint + limit) :
        (endpoint <= 0 ? endpoint : endpoint <= limit ? 0 : endpoint - limit));
}
proc wholeEdge implements WholeEdge {
    [upperEdge] if (upperEdge == 0) {
        [endpoint,limit] if (endpoint > limit) { [endpoint,limit] return endpoint - limit; }
        [endpoint] return endpoint < 0 ? endpoint : 0;
    }
    [endpoint,limit] if (endpoint < -limit) { [endpoint,limit] return endpoint + limit; }
    [endpoint] return endpoint > 0 ? endpoint : 0;
}

// Every arithmetic row points strictly backward to two complete operands.
// An identity denotes the same integer for the lifetime of a proof path.
intent RecordOperands(leftCell[1]: -1024..32767, rightCell[1]: 0..32767,
                      rowId: 33..32767, leftId: 33..32767, rightId: 33..32767) -> 33..32767 {
    uses [];
    requires leftCell[0] == 0 && leftId < rowId && rightId < rowId;
    updates leftCell[0] = leftId;
    updates rightCell[0] = rightId;
    ensures result == rowId;
}
proc recordOperands implements RecordOperands {
    [leftCell,leftId] leftCell[0] = leftId;
    [rightCell,rightId] rightCell[0] = rightId;
    [rowId] return rowId;
}

// A negative backlink denotes a saved read. Zero is a freshly allocated
// row. Positive values belong to arithmetic operands. The forward and
// reverse links are installed together before publishing the new count.
intent ReadSlot(backlink: -1024..32767, active: 0..1024) -> -1..1023 {
    uses [];
    ensures result == (backlink >= -active && backlink < 0 ? -1 - backlink : -1);
}
proc readSlot implements ReadSlot {
    [backlink,active] if (backlink >= 0 || -backlink > active) { [] return -1; }
    [backlink] return -backlink - 1;
}

intent RecordRead(forward[1]: 0..32767, backlink[1]: -1024..32767,
                  position: 0..1023, rowId: 33..32767) -> 1..1024 {
    uses [ReadSlot];
    requires backlink[0] == 0;
    updates forward[0] = rowId;
    updates backlink[0] = -1 - position;
    ensures result == position + 1;
}
proc recordRead implements RecordRead {
    [forward,rowId] forward[0] = rowId;
    [backlink,position] backlink[0] = -position - 1;
    [readSlot,backlink,position] assert readSlot(backlink[0],position+1) == position;
    [position] return position + 1;
}

