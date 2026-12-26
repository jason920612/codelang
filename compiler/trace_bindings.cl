// Local graphs reuse scratch storage. Only a completed site may hand off
// to the next definition. At most 16383 statements with two proof clauses
// each and 18 contract sites fit in one procedure.
intent StartTrace(bindingCount[1]: 0..16904, siteCount[1]: 0..49167,
                  printed[1]: 0..1, references: 0..576, callees: 0..1056) -> 0..0 {
    uses [];
    requires references == 0 && callees == 0;
    updates bindingCount[0] = 0;
    updates siteCount[0] = 0;
    updates printed[0] = 0;
    ensures result == 0;
}
proc startTrace implements StartTrace {
    [bindingCount] bindingCount[0] = 0;
    [siteCount] siteCount[0] = 0;
    [printed] printed[0] = 0;
    [] return 0;
}

// One packed record per binding. The three fields use the same proved
// encoding as tokens: source position, a three-bit category and a key.
// The caller borrows the next record and the destination selected by
// this declaration (slot, statement or global buffer).
intent TraceDeclare<i64>(total[1]: 0..16904, record[1]: 0..67658620665855,
                         linkCell[1]: 0..16904, key: 1..65535, category: 0..4,
                         position: 1..129048577, expected: 0..16904) -> 1..16904 {
    uses [EncodeToken];
    requires total[0] < 16904 && (expected == 0 || expected == total[0] + 1);
    updates record[0] = (position * 8 + category) * 65536 + key;
    updates linkCell[0] = total[0] + 1;
    updates total[0] = total[0] + 1;
    ensures result == total[0] + 1 && (expected == 0 || result == expected);
}
proc traceDeclare implements TraceDeclare {
    [total] var id: 1..16904 = total[0] + 1;
    [record,encodeToken,position,category,key] record[0] = encodeToken(position,category,key);
    [linkCell,id] linkCell[0] = id;
    [total,id] total[0] = id;
    [id] return id;
}

intent TraceKind(category: 0..4) -> string {
    uses [];
    ensures result == (category == 0 ? "parameter" : category == 1 ? "result" :
        category == 2 ? "let" : category == 3 ? "buffer" : "local");
}
proc traceKind implements TraceKind {
    [category] if (category < 2) { [category] return category == 0 ? "parameter" : "result"; }
    [category] return category == 4 ? "local" : category == 3 ? "buffer" : "let";
}

// A site has at most 64 live slots and 512 global buffers. Contracted
// bodies have a separate result but cannot access global buffers.
// Only the first access appends the binding. On later visits the next
// candidate cell may still contain an ID from another definition.
intent TraceRef(total[1]: 0..576, entry[1]: 0..16904, access[1]: 0..3,
                id: 1..16904, mode: 1..3, registered: 1..16904) -> 1..3 {
    uses [MergeUse];
    requires id <= registered && (access[0] != 0 || total[0] < 576);
    updates entry[0] = access[0] == 0 ? id : entry[0];
    updates total[0] = access[0] == 0 ? total[0] + 1 : total[0];
    updates access[0] = access[0] == 0 || access[0] == mode ? mode : 3;
    ensures result == (access[0] == 0 || access[0] == mode ? mode : 3);
}
proc traceRef implements TraceRef {
    [entry,access,id] entry[0] = access[0] == 0 ? id : entry[0];
    [total,access] total[0] = access[0] == 0 ? total[0] + 1 : total[0];
    [mergeUse,access,mode] return mergeUse(access,mode);
}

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
