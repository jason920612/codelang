// Interned names are nonzero, stable handles for one compilation.
// Borrow just the forward cell selected by the name and the next row
// of the reverse table. A duplicate leaves both maps and the size intact.
intent RegisterSymbol(forward[1]: 0..512, reverse[1]: 0..65535, total[1]: 0..512,
                      key: 1..65535, id: 1..512) -> 0..512 {
    uses [];
    requires id == total[0] + 1 && forward[0] <= total[0] && reverse[0] == 0;
    updates forward[0] = forward[0] == 0 ? id : forward[0];
    updates reverse[0] = forward[0] == 0 ? key : reverse[0];
    updates total[0] = forward[0] == 0 ? id : total[0];
    ensures result == (forward[0] == 0 ? id : 0);
}
proc registerSymbol implements RegisterSymbol {
    [forward] var prior: 0..512 = forward[0];
    [forward,prior,id] forward[0] = prior == 0 ? id : prior;
    [reverse,prior,key] reverse[0] = prior == 0 ? key : 0;
    [total,prior,id] total[0] = prior == 0 ? id : total[0];
    [prior,forward,total,reverse,key] assert prior != 0 || (forward[0] == total[0] && reverse[0] == key);
    [prior,id] return prior == 0 ? id : 0;
}

// The selected contract must have the requested name. No implementation
// may replace a previously linked one, even if both use the same intent.
intent LinkDefinition(implementation[1]: 0..512, declaration[1]: 0..512,
                      fnId: 1..512, specId: 1..512,
                      requested: 1..65535, registered: 1..65535) -> 0..1 {
    uses [];
    requires declaration[0] == 0 && requested == registered;
    updates implementation[0] = implementation[0] == 0 ? fnId : implementation[0];
    updates declaration[0] = implementation[0] == 0 ? specId : 0;
    ensures result == (implementation[0] == 0 ? 1 : 0);
}
proc linkDefinition implements LinkDefinition {
    [implementation] var prior: 0..512 = implementation[0];
    [implementation,prior,fnId] implementation[0] = prior == 0 ? fnId : prior;
    [declaration,prior,specId] declaration[0] = prior == 0 ? specId : 0;
    [prior] return prior == 0 ? 1 : 0;
}

// Each edge stores its resolved intent, or a nonzero mark on an ordinary
// dependency list. A second occurrence must resolve to the same target.
intent RecordDependency(binding[1]: 0..512, declared: 0..65535,
                        requested: 1..65535, reference: 1..512) -> 0..1 {
    uses [];
    updates binding[0] = declared == requested && binding[0] == 0 ? reference : binding[0];
    ensures result == (declared == requested && (binding[0] == 0 || binding[0] == reference) ? 1 : 0);
}
proc recordDependency implements RecordDependency {
    [binding] var prior: 0..512 = binding[0];
    [binding,declared,requested,prior,reference] binding[0] = declared == requested && prior == 0 ? reference : prior;
    [declared,requested] if (declared != requested) { [] return 0; }
    [binding,reference] return binding[0] == reference ? 1 : 0;
}

// One word per interned name. The low half tracks the current statement
// or list being parsed. The high half tracks the current function's uses.
// Both positions are absolute. Zero denotes an empty index.
intent IndexEdge<i64>(positions[1]: 0..4294967295, owner: 0..1,
                      position: 1..65535) -> 0..65535 {
    uses [];
    updates positions[0] = owner == 1 ? position * 65536 + positions[0] % 65536 :
        (positions[0] / 65536) * 65536 + position;
    ensures result == (owner == 1 ? positions[0] / 65536 : positions[0] % 65536);
}
proc indexEdge implements IndexEdge {
    [positions] var localPos: 0..65535 = positions[0] % 65536;
    [positions] var ownerPos: 0..65535 = positions[0] / 65536;
    [positions,owner,position,localPos,ownerPos] positions[0] =
        owner == 0 ? ownerPos * 65536 + position : position * 65536 + localPos;
    [owner,ownerPos,localPos] return owner == 0 ? localPos : ownerPos;
}

// Parsing advances monotonically. Any earlier position for this name
// in the same list is a duplicate. Leave the terminator free on error.
intent DeclareEdge<i64>(positions[1]: 0..4294967295, entry[1]: 0..65535,
                        first: 1..65535, position: 1..65535, key: 1..65535) -> -1..65535 {
    uses [];
    requires entry[0] == 0 && first <= position && positions[0] % 65536 < position;
    updates entry[0] = positions[0] % 65536 >= first || position == 65535 ? 0 : key;
    updates positions[0] = positions[0] % 65536 >= first || position == 65535 ?
        positions[0] : (positions[0] / 65536) * 65536 + position;
    ensures result == (positions[0] % 65536 >= first ? -1 : position == 65535 ? 0 : position + 1);
}
proc declareEdge implements DeclareEdge {
    [positions] var previous: 0..65535 = positions[0] % 65536;
    [previous,first] var duplicate = previous >= first ? 1 : 0;
    [duplicate,position] var accepted = duplicate == 0 && position < 65535 ? 1 : 0;
    [entry,accepted,key] entry[0] = accepted == 1 ? key : 0;
    [positions,accepted,position] positions[0] = accepted == 1 ?
        (positions[0] / 65536) * 65536 + position : positions[0];
    [duplicate] if (duplicate == 1) { [] return -1; }
    [accepted,position] return accepted == 0 ? 0 : position + 1;
}

// List positions are disjoint half-open intervals. Binding can visit
// lists in either direction, so both endpoints must be checked.
intent IndexedEdge<i64>(packed: 0..4294967295, owner: 0..1,
                        first: 1..65535, stop: 1..65535) -> 0..65534 {
    uses [];
    requires first <= stop;
    ensures result == (owner == 0 ?
        (first <= packed % 65536 && packed % 65536 < stop ? packed % 65536 : 0) :
        (first <= packed / 65536 && packed / 65536 < stop ? packed / 65536 : 0));
}
proc indexedEdge implements IndexedEdge {
    [owner,packed] var position: 0..65535 = owner == 1 ? packed / 65536 : packed % 65536;
    [position,first,stop] if (position < first || position >= stop) { [] return 0; }
    [position] return position;
}

// Both positions of the new interval are published to the same owner.
intent OpenEdgeList(active[4]: 0..65535, owner: 0..1, first: 1..65535,
                    stop: 1..65535) -> 0..0 {
    uses [];
    requires first < stop;
    updates active[owner] = first;
    updates active[owner+2] = stop;
    ensures result == 0;
}
proc openEdgeList implements OpenEdgeList {
    [active,owner,first] active[owner] = first;
    [active,owner,stop] active[owner+2] = stop;
    [] return 0;
}

// Local graphs reuse scratch storage. Only a completed site may hand off
// to the next definition. At most 8191 statements with two proof clauses
// each and 18 contract sites fit in one procedure.
intent StartTrace(bindingCount[1]: 0..8712, siteCount[1]: 0..24591,
                  printed[1]: 0..1, references: 0..577, callees: 0..544) -> 0..0 {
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

// Each declaration gets a fresh local ID, even if the physical slot was
// reused. All three cells must be replaced before the ID is published.
intent PublishBinding(total[1]: 0..8712, nameCell[1]: 0..65535, kindCell[1]: 0..65535,
                      lineCell[1]: 0..129048577, id: 1..8712, key: 1..65535,
                      category: 1..65535, position: 1..129048577) -> 1..8712 {
    uses [];
    requires id == total[0] + 1;
    updates nameCell[0] = key;
    updates kindCell[0] = category;
    updates lineCell[0] = position;
    updates total[0] = id;
    ensures result == total[0] + 1;
}
proc publishBinding implements PublishBinding {
    [nameCell,key] nameCell[0] = key;
    [kindCell,category] kindCell[0] = category;
    [lineCell,position] lineCell[0] = position;
    [total,id] total[0] = id;
    [id] return id;
}

// Both distinct lists reserve cell zero for the count. The upper bound
// applies to both the new row and the published count.
intent AppendTrace(total[1]: 0..577, entry[1]: 0..65535, value: 1..65535,
                   rowId: 1..577, capacityLimit: 1..577) -> 1..577 {
    uses [];
    requires rowId == total[0] + 1 && rowId <= capacityLimit;
    updates entry[0] = value;
    updates total[0] = rowId;
    ensures result == total[0] + 1 && result <= capacityLimit;
}
proc appendTrace implements AppendTrace {
    [entry,value] entry[0] = value;
    [total,rowId] total[0] = rowId;
    [rowId] return rowId;
}

intent TraceSiteId(siteCount[1]: 0..24591, parent: 0..24591) -> 1..24591 {
    uses [];
    requires parent <= siteCount[0] && siteCount[0] < 24591;
    updates siteCount[0] = siteCount[0] + 1;
    ensures result == siteCount[0] + 1 && result > parent;
}
proc traceSiteId implements TraceSiteId {
    [siteCount] siteCount[0] = siteCount[0] + 1;
    [siteCount] return siteCount[0];
}

intent TraceMatch(selector: 0..65535, wildcard: 1..65535, key: 1..65535) -> 0..1 {
    uses [];
    ensures result == (selector == wildcard || selector == key ? 1 : 0);
}
fn traceMatch implements TraceMatch {
    return [selector,wildcard,key] = selector == wildcard || selector == key ? 1 : 0;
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

intent TraceParameterCell(callee: 1..512, position: 0..7, total: 1..8) -> 64..32775 {
    uses [TraceParameter];
    requires position < total;
    ensures result == callee * 64 + position && result / 64 == callee &&
        result % 64 == position;
}
proc traceParameterCell implements TraceParameterCell {
    [traceParameter,position,total] var binding = traceParameter(position,total);
    [callee,binding] return callee * 64 + (binding - 1);
}

intent TraceSlot(slots[64]: 0..8712, position: 0..63, binding: 1..8712,
                 expected: 0..8) -> 1..8712 {
    uses [];
    requires expected == 0 || expected == binding;
    updates slots[position] = binding;
    ensures result == binding;
}
proc traceSlot implements TraceSlot {
    [slots,position,binding] slots[position] = binding;
    [binding] return binding;
}

// A write through an array argument is also a read of that argument.
// Index expressions, literal widths and other operands are read only.
intent TraceInputMode(contractId: 0..512, writes: 0..16) -> 1..3 {
    uses [];
    ensures result == (contractId != 0 && writes != 0 ? 3 : 1);
}
fn traceInputMode implements TraceInputMode {
    return [contractId,writes] = contractId == 0 || writes == 0 ? 1 : 3;
}

// Every edge has an ordered position and a strictly earlier child.
// The caller borrows just the eight cells belonging to the parent.
intent TraceOperand(operands[8]: 0..65535, parentId: 1..65535,
                    position: 0..7, total: 1..8) -> 1..65534 {
    uses [];
    requires position < total && operands[position] > 0 && operands[position] < parentId;
    ensures result == operands[position] && result < parentId;
}
proc traceOperand implements TraceOperand {
    [operands,position] return operands[position];
}
