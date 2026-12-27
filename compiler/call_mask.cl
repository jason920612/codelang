// Each of the five binary digits of bit contributes a factor of
// 1 or 2^(2^i). Their product is 2^bit, with no path per mask.
intent CallMask<i64>(bit: 0..31) -> 1..2147483648 {
    uses [];
    ensures result == (1 + bit % 2) * (1 + 3 * (bit / 2 % 2)) *
        (1 + 15 * (bit / 4 % 2)) * (1 + 255 * (bit / 8 % 2)) *
        (1 + 65535 * (bit / 16 % 2));
}
fn callMask implements CallMask {
    return [bit] = (1 + bit % 2) * (1 + 3 * (bit / 2 % 2)) *
        (1 + 15 * (bit / 4 % 2)) * (1 + 255 * (bit / 8 % 2)) *
        (1 + 65535 * (bit / 16 % 2));
}

// Names start at 1. The low five bits of key - 1 select the bit
// in its row. A duplicate preserves both the next slot and the count.
intent TraceCall<i64>(flags[1]: 0..4294967295, mask: 1..2147483648, total[1]: 0..1056,
                      entry[1]: 0..65535, key: 1..65535, rowId: 1..1056) -> 0..1 {
    uses [];
    requires rowId == total[0] + 1 &&
        mask == (1 + (key - 1) % 2) * (1 + 3 * ((key - 1) / 2 % 2)) *
            (1 + 15 * ((key - 1) / 4 % 2)) * (1 + 255 * ((key - 1) / 8 % 2)) *
            (1 + 65535 * ((key - 1) / 16 % 2)) &&
        (flags[0] / mask % 2 == 1 || flags[0] <= 4294967295 - mask);
    updates flags[0] = flags[0] / mask % 2 == 0 ? flags[0] + mask : flags[0];
    updates entry[0] = flags[0] / mask % 2 == 0 ? key : entry[0];
    updates total[0] = flags[0] / mask % 2 == 0 ? rowId : total[0];
    ensures result == flags[0] / mask % 2;
}
proc traceCall implements TraceCall {
    [flags,mask] var seenBefore: 0..1 = flags[0] / mask % 2;
    [flags,mask,seenBefore] flags[0] = seenBefore == 0 ? flags[0] + mask : flags[0];
    [entry,key,seenBefore] entry[0] = seenBefore == 0 ? key : entry[0];
    [total,rowId,seenBefore] total[0] = seenBefore == 0 ? rowId : total[0];
    [seenBefore] return seenBefore;
}
