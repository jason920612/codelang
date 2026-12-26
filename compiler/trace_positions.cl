intent TraceSiteId(siteCount[1]: 0..49167, parent: 0..49167) -> 1..49167 {
    uses [];
    requires parent <= siteCount[0] && siteCount[0] < 49167;
    updates siteCount[0] = siteCount[0] + 1;
    ensures result == siteCount[0] + 1 && result > parent;
}
proc traceSiteId implements TraceSiteId {
    [siteCount] siteCount[0] = siteCount[0] + 1;
    [siteCount] return siteCount[0];
}

intent TraceMatch<i64>(selector: 0..65535, wildcard: 1..65535, record: 524288..67658620665855) -> 0..1 {
    uses [TokenText];
    ensures result == (selector == wildcard || selector == record % 65536 ? 1 : 0);
}
fn traceMatch implements TraceMatch {
    return [selector,wildcard,tokenText,record] = selector == wildcard || selector == tokenText(record) ? 1 : 0;
}

// The first bindings are the declared parameters in source order.
// Slot numbers may be reused in a different block. Binding IDs may not.
intent TraceParameter(position: 0..7, total: 1..8) -> 1..8 {
    uses [];
    requires position < total;
    ensures result == position + 1 && result <= total;
}
fn traceParameter implements TraceParameter {
    return [position] = position + 1;
}

intent TraceParameterCell(callee: 1..1024, position: 0..7, total: 1..8) -> 64..65543 {
    uses [TraceParameter];
    requires position < total;
    ensures result == callee * 64 + position && result / 64 == callee &&
        result % 64 == position;
}
proc traceParameterCell implements TraceParameterCell {
    [traceParameter,position,total] var binding = traceParameter(position,total);
    [callee,binding] return callee * 64 + (binding - 1);
}

// The initializer sees the old scope. Only then may this statement
// install its own local binding over a reusable slot.
intent TraceSlot<i64>(slots[64]: 0..16904, position: 0..63, binding: 1..16904,
                      registered: 1..16904, record: 524288..67658620665855,
                      key: 1..65535, source: 1..129048577) -> 1..16904 {
    uses [];
    requires binding <= registered && record == (source * 8 + 4) * 65536 + key;
    updates slots[position] = binding;
    ensures result == binding;
}
proc traceSlot implements TraceSlot {
    [slots,position,binding] slots[position] = binding;
    [binding] return binding;
}

// A destination or contract index precedes the value on both passes.
// All other statement kinds start with the value, if any.
// Negative roles define a local by statement (-1) or a binding by ID (-2).
intent TraceRoot(kind: string, operand: 0..131071) -> -2..2 {
    uses [];
    requires kind == "set" || kind == "updates" ? operand > 0 :
        kind == "var" ? operand > 0 && operand <= 16383 :
        kind == "let" ? operand > 0 && operand <= 40 :
        kind == "return" ? operand <= 40 : operand == 0;
    ensures result == (kind == "set" ? 2 : kind == "updates" ? 1 :
        kind == "var" ? -1 : kind == "return" || kind == "let" ? -2 : 0);
}
proc traceRoot implements TraceRoot {
    [kind] if (kind == "let" || kind == "return") { [] return -2; }
    [kind] if (kind == "var") { [] return -1; }
    [kind] if (kind == "updates") { [] return 1; }
    [kind] return kind == "set" ? 2 : 0;
}

// A write through an array argument is also a read of that argument.
// Index expressions, literal widths and other operands are read only.
intent TraceInputMode(contractId: 0..1024, writes[8]: 0..16, position: 0..7, total: 1..8) -> 1..3 {
    uses [];
    requires position < total;
    ensures result == (contractId != 0 && writes[position] != 0 ? 3 : 1);
}
fn traceInputMode implements TraceInputMode {
    return [contractId,writes,position] = contractId == 0 || writes[position] == 0 ? 1 : 3;
}
