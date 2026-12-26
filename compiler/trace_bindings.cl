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
