// Infix operators share the precedence table used by the source parser.
// 0 is invalid, 1 conditional, 2 binary logic, 3 comparison, 4 arithmetic,
// 5 logical negation, 6 minus (width distinguishes its two meanings),
// 7 byte length. The last three can appear in prefix position.
intent OperatorClass(a: 0..255, b: 0..255) -> 0..7 {
    uses [Precedence];
    ensures result == (a == 63 && b == 58 ? 1 :
        a == 38 && b == 38 || a == 124 && b == 124 ? 2 :
        (a == 60 || a == 62) && (b == 0 || b == 61) || (a == 33 || a == 61) && b == 61 ? 3 :
        (a == 43 || a == 42 || a == 47 || a == 37) && b == 0 ? 4 :
        a == 33 && b == 0 ? 5 : a == 45 && b == 0 ? 6 : a == 35 && b == 0 ? 7 : 0);
}
fn operatorClass implements OperatorClass {
    let priority [prec,a,b] = prec(a,b);
    return [priority,a,b] = priority == 0 ? (a == 33 && b == 0 ? 5 : a == 35 && b == 0 ? 7 : a == 63 && b == 58 ? 1 : 0) :
        priority <= 3 ? 2 : priority <= 5 ? 3 : a == 45 ? 6 : 4;
}

// Graph names and operators must match the entire spelling.
intent GraphTag(k: string) -> 0..11 {
    uses [];
    ensures result == (k == "text" ? 11 : k == "call" ? 8 : k == "at" ? 9 :
        k == "slice" || k == "span" ? 10 : k == "?:" ? 1 : k == "&&" || k == "||" ? 2 :
        k == "<" || k == ">" || k == "<=" || k == ">=" || k == "!=" || k == "==" ? 3 :
        k == "+" || k == "*" || k == "/" || k == "%" ? 4 :
        k == "!" ? 5 : k == "-" ? 6 : k == "#" ? 7 : 0);
}
fn graphTag implements GraphTag {
    return [k] = k == "text" ? 11 : k == "call" ? 8 : k == "at" ? 9 :
        k == "slice" || k == "span" ? 10 : k == "?:" ? 1 : k == "&&" || k == "||" ? 2 :
        k == "<" || k == ">" || k == "<=" || k == ">=" || k == "!=" || k == "==" ? 3 :
        k == "+" || k == "*" || k == "/" || k == "%" ? 4 :
        k == "!" ? 5 : k == "-" ? 6 : k == "#" ? 7 : 0;
}

// Named forms are call (8), array access (9) and slice (10).
// Only source brackets can change an access to a slice. Graph tags are exact.
// 0 rejects, 1 preserves the tag, 2 selects negation, 3 selects a slice.
intent OperandShape(family: 0..10, width: 0..8, graphInput: 0..1) -> 0..3 {
    uses [];
    ensures result == (family == 8 ? 1 : family == 6 && width == 1 ? 2 :
        family == 9 && graphInput == 0 && width == 2 ? 3 :
        family == 1 && width == 3 || (family == 5 || family == 7 || family == 9) && width == 1 ||
        (family >= 2 && family <= 4 || family == 6 || family == 10) && width == 2 ? 1 : 0);
}
proc operandShape implements OperandShape {
    [family] if (family == 8) { [] return 1; }
    [width] if (width == 1) {
        [family] return family == 6 ? 2 : family == 5 || family == 7 || family == 9 ? 1 : 0;
    }
    [width] if (width == 2) {
        [family] if (family == 9) { [graphInput] return graphInput == 0 ? 3 : 0; }
        [family] return family == 2 || family == 3 || family == 4 || family == 6 || family == 10 ? 1 : 0;
    }
    [width,family] return width == 3 && family == 1 ? 1 : 0;
}

// An equality-only expression can compare unequal values without
// distinguishing which side is greater. Once order matters, it remains
// observable for this function. bindName also handles dynamic indices.
// Return -2 for a misplaced slice, -1 for a wide literal in i32 code,
// 0 for a literal, 1 for a reference and 2 for an operator.
intent BeginExpression<i64>(k: string, payload: -9223372036854775808..9223372036854775807,
    wideMode: 0..1, ordered[1]: 0..1, enabled[1]: 0..1, known[1]: 0..65535) -> -2..2 {
    uses [];
    requires k != "text" || payload >= 0 && payload <= 65535;
    updates ordered[0] = k == "num" || k == "id" || k == "at" || k == "==" || k == "!=" ||
        k == "?:" || k == "!" || k == "&&" || k == "||" ? ordered[0] : 1;
    updates enabled[0] = k == "text" ? 1 : enabled[0];
    updates known[0] = k == "text" && payload > known[0] ? payload : known[0];
    ensures result == (k == "num" ? (wideMode == 0 && (payload < -2147483648 || payload > 2147483647) ? -1 : 0) :
        k == "text" ? 0 : k == "slice" ? -2 :
        k == "id" || k == "at" || k == "span" || k == "call" ? 1 : 2);
}
proc beginExpression implements BeginExpression {
    [k,ordered] ordered[0] = k == "num" || k == "id" || k == "at" || k == "==" || k == "!=" ||
        k == "?:" || k == "!" || k == "&&" || k == "||" ? ordered[0] : 1;
    [k,enabled] enabled[0] = k == "text" ? 1 : enabled[0];
    [k,known,payload] known[0] = k == "text" && payload > known[0] ? payload : known[0];
    [k] if (k == "num") {
        [wideMode,payload] return wideMode == 1 || payload >= -2147483648 && payload <= 2147483647 ? 0 : -1;
    }
    [k] if (k == "text") { [] return 0; }
    [k] if (k == "slice") { [] return -2; }
    [k] return k == "id" || k == "at" || k == "span" || k == "call" ? 1 : 2;
}

// Read the operand types from left to right, integer 0 and boolean 1.
// The condition is the high bit. Branches must have the same type.
// The type checker also validates width on nodes built by the source parser.
intent OperatorType(family: 0..7, width: 0..8, flags: 0..255) -> -1..1 {
    uses [OperandShape];
    ensures result == (family == 1 && width == 3 && flags == 4 ? 0 :
        family == 1 && width == 3 && flags == 7 ? 1 :
        family == 2 && width == 2 && flags == 3 ? 1 :
        family == 3 && width == 2 && flags == 0 ? 1 :
        family == 4 && width == 2 && flags == 0 ? 0 :
        family == 5 && width == 1 && flags == 1 ? 1 :
        family == 6 && (width == 1 || width == 2) && flags == 0 ? 0 :
        family == 7 && width == 1 && flags == 0 ? 0 : -1);
}
proc operatorType implements OperatorType {
    [operandShape,family,width] if (operandShape(family,width,1) == 0) { [] return -1; }
    [family] if (family == 1) { [flags] return flags == 7 ? 1 : flags == 4 ? 0 : -1; }
    [family] if (family == 2) { [flags] return flags == 3 ? 1 : -1; }
    [family] if (family == 5) { [flags] return flags == 1 ? 1 : -1; }
    [flags,family] return flags != 0 ? -1 : family == 3 ? 1 : 0;
}

// A block can see only the active scalar and array declarations. A pure
// let may name another let, including a forward reference, for scalar
// reads and byte indexing. No let can supply an array view.
intent ReferenceScope(ctx: -65536..32799, params: 0..8, nodes: 1..32,
                      active: 0..64, bare: 0..1) -> 0..64 {
    uses [];
    ensures result == (ctx < -1 ? active : ctx > 0 && bare == 1 ? params + nodes - 1 : params);
}
proc referenceScope implements ReferenceScope {
    [ctx] if (ctx < -1) { [active] return active; }
    [ctx,bare] if (ctx <= 0 || bare == 0) { [params] return params; }
    [params,nodes] return params + (nodes - 1);
}

// Zero means unused in the edge table. Calls and statement-local names
// use marker 1. Pure reads use slot + 2. A miss still checks the edge
// before the binder diagnoses the unknown name.
intent ReferenceMark(ctx: -65536..32799, invoked: 0..1, position: -1..63) -> 1..65 {
    uses [];
    ensures result == (ctx > 0 && invoked == 0 ? position + 2 : 1);
}
fn referenceMark implements ReferenceMark {
    return [ctx,invoked,position] = invoked == 1 || ctx <= 0 ? 1 : 2 + position;
}

// Only a procedure body may have local arrays. A postcondition's result
// and pure lets never inherit the descriptor of an earlier local.
intent ReferenceView(ctx: -65536..32799, params: 0..8, position: 0..63, descriptor: 0..24583) -> 0..24583 {
    uses [];
    ensures result == (ctx >= -1 && position >= params ? 0 : descriptor);
}
fn referenceView implements ReferenceView {
    return [ctx,position,params,descriptor] = position < params || ctx < -1 ? descriptor : 0;
}

// Interned names are nonzero, stable handles for one compilation.
// Borrow just the forward cell selected by the name and the next row
// of the reverse and location tables. Duplicate keys leave all four cells intact.
intent RegisterSymbol(forward[1]: 0..1024, reverse[1]: 0..65535, total[1]: 0..1024,
                      location[1]: 0..129048577, key: 1..65535, id: 1..1024, at: 1..129048577) -> 0..1024 {
    uses [];
    requires id == total[0] + 1 && forward[0] <= total[0] && reverse[0] == 0 && location[0] == 0;
    updates forward[0] = forward[0] == 0 ? id : forward[0];
    updates reverse[0] = forward[0] == 0 ? key : reverse[0];
    updates total[0] = forward[0] == 0 ? id : total[0];
    updates location[0] = forward[0] == 0 ? at : location[0];
    ensures result == (forward[0] == 0 ? id : 0);
}
proc registerSymbol implements RegisterSymbol {
    [forward] var prior: 0..1024 = forward[0];
    [forward,prior,id] forward[0] = prior == 0 ? id : prior;
    [reverse,prior,key] reverse[0] = prior == 0 ? key : 0;
    [total,prior,id] total[0] = prior == 0 ? id : total[0];
    [location,prior,at] location[0] = prior == 0 ? at : 0;
    [prior,forward,total,reverse,key,location,at] assert prior != 0 || (forward[0] == total[0] && reverse[0] == key && location[0] == at);
    [prior,id] return prior == 0 ? id : 0;
}

// The selected contract must have the requested name. No implementation
// may replace a previously linked one, even if both use the same intent.
intent LinkDefinition(implementation[1]: 0..1024, declaration[1]: 0..1024,
                      fnId: 1..1024, specId: 1..1024,
                      requested: 1..65535, registered: 1..65535) -> 0..1 {
    uses [];
    requires declaration[0] == 0 && requested == registered;
    updates implementation[0] = implementation[0] == 0 ? fnId : implementation[0];
    updates declaration[0] = implementation[0] == 0 ? specId : 0;
    ensures result == (implementation[0] == 0 ? 1 : 0);
}
proc linkDefinition implements LinkDefinition {
    [implementation] var prior: 0..1024 = implementation[0];
    [implementation,prior,fnId] implementation[0] = prior == 0 ? fnId : prior;
    [declaration,prior,specId] declaration[0] = prior == 0 ? specId : 0;
    [prior] return prior == 0 ? 1 : 0;
}

// Positive references bind a name. Zero closes a list. A query (-1)
// may inspect a name but must leave the binding untouched, even on a hit.
intent RecordDependency(binding[1]: 0..1024, declared: 0..65535,
                        requested: 0..65535, reference: -1..1024) -> 0..1 {
    uses [];
    requires requested == 0 && reference == 0 || requested > 0 && reference != 0;
    updates binding[0] = reference > 0 && declared == requested && binding[0] == 0 ? reference : binding[0];
    ensures result == (requested == 0 ? (declared == 0 && binding[0] == 0 ? 1 : 0) :
        reference == -1 ? (declared == 0 || declared == requested ? 1 : 0) :
        declared == requested && (binding[0] == 0 || binding[0] == reference) ? 1 : 0);
}
proc recordDependency implements RecordDependency {
    [binding] var prior: 0..1024 = binding[0];
    [binding,declared,requested,prior,reference] binding[0] = reference > 0 && declared == requested && prior == 0 ? reference : prior;
    [reference] if (reference == -1) { [declared,requested] return declared == 0 || declared == requested ? 1 : 0; }
    [declared,requested] if (declared != requested) { [] return 0; }
    [binding,reference] return binding[0] == reference ? 1 : 0;
}

intent WordError(code: -5..-1) -> string {
    uses [];
    ensures result == (code == -1 ? "unexpected-eof" : code == -4 ? "expected-name" :
        code == -5 ? "graph-string" : "identifier");
}
fn wordError implements WordError {
    return [code] = code == -1 ? "unexpected-eof" : code == -4 ? "expected-name" :
        code == -5 ? "graph-string" : "identifier";
}

intent EdgeFault(requested: 0..65535, declared: 0..65535) -> string {
    uses [];
    ensures result == (requested == 0 ? "unused-dependency" :
        declared == 0 || declared == requested ? "missing-dependency" : "internal-edge");
}
fn edgeFault implements EdgeFault {
    return [requested,declared] = requested == 0 ? "unused-dependency" :
        declared == 0 || declared == requested ? "missing-dependency" : "internal-edge";
}

// Publish a disjoint list only when its sentinel is still clean. The
// empty list and the last legal sentinel both use the same rule.
intent FinishEdges(cursorCell[1]: 0..65535, first: 1..65535, stop: 1..65535,
                   terminal: 0..65535, marker: 0..1024) -> 1..65535 {
    uses [];
    requires first == cursorCell[0] + 1 && first < stop + 1 && terminal == 0 && marker == 0;
    updates cursorCell[0] = stop;
    ensures result == first && result > cursorCell[0] && result <= stop;
}
proc finishEdges implements FinishEdges {
    [cursorCell,stop] cursorCell[0] = stop;
    [first] return first;
}

// A negative position is a hit. The last cell is always a terminator,
// so -65535 can only request indexing after eight misses. A zero name
// instead asks for the first unused declaration, with no scan cutoff.
// -65536 requests a lookup in the owner's already published interval.
intent ScanEdge(first: 1..65535, position: 1..65535, declared: 0..65535,
                requested: 0..65535, binding: 0..1024, cached: 0..65535) -> -65536..65535 {
    uses [];
    requires first < position + 1 && (declared == 0 ? binding == 0 : position < 65535);
    ensures result == (requested != 0 && cached == first ? -65536 : declared == 0 ? 0 : requested != 0 && position >= first + 8 ? -65535 :
        (requested == 0 && binding == 0 || requested == declared) ? -position : position + 1);
}
proc scanEdge implements ScanEdge {
    [requested,cached,first] if (requested != 0 && cached == first) { [] return -65536; }
    [declared] if (declared == 0) { [] return 0; }
    [requested] if (requested == 0) {
        [binding,position] return binding != 0 ? position + 1 : -position;
    }
    [position,first] if (position - first >= 8) { [] return -65535; }
    [declared,requested,position] return declared != requested ? position + 1 : -position;
}

// One word per interned name. The low half tracks the current statement
// or list being parsed. The high half tracks the current function's uses.
// Both positions are absolute. Zero denotes an empty index.
intent IndexEdge<i64>(positions[1]: 0..4294967295, owner: 0..1,
                      position: 1..65534) -> 2..65535 {
    uses [];
    updates positions[0] = owner == 1 ? position * 65536 + positions[0] % 65536 :
        (positions[0] / 65536) * 65536 + position;
    ensures result == position + 1;
}
proc indexEdge implements IndexEdge {
    [positions] var localPos: 0..65535 = positions[0] % 65536;
    [positions] var ownerPos: 0..65535 = positions[0] / 65536;
    [positions,owner,position,localPos,ownerPos] positions[0] =
        owner == 0 ? ownerPos * 65536 + position : position * 65536 + localPos;
    [position] return position + 1;
}

// Parsing advances monotonically. Any earlier position for this name
// in the same list is a duplicate. Leave the terminator free on error.
intent DeclareEdge<i64>(positions[1]: 0..4294967295, entry[1]: 0..65535,
                        first: 1..65535, position: 1..65535, key: 1..65535) -> -1..65535 {
    uses [];
    requires entry[0] == 0 && first < position + 1 && positions[0] % 65536 < position;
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

// A short scan returns its own answer without changing either window.
// Only a newly built index publishes both endpoints. The end is exclusive.
intent IndexedEdge<i64>(packed: 0..4294967295, owner: 0..1, first: 0..65535,
                        active[4]: 0..65535, probe: -65536..0, stop: 0..65535) -> 0..65534 {
    uses [];
    requires (probe == -65535 ? first > 0 && first < stop : stop == 0) &&
        (probe != -65536 || first > 0 && active[owner] == first && first < active[owner+2]);
    updates active[owner] = probe == -65535 ? first : active[owner];
    updates active[owner+2] = probe == -65535 ? stop : active[owner+2];
    ensures result == (probe >= -65534 ? -probe : owner == 0 ?
        (first <= packed % 65536 && packed % 65536 < (probe == -65535 ? stop : active[owner+2]) ? packed % 65536 : 0) :
        (first <= packed / 65536 && packed / 65536 < (probe == -65535 ? stop : active[owner+2]) ? packed / 65536 : 0));
}
proc indexedEdge implements IndexedEdge {
    [active,owner,probe,first] active[owner] = probe == -65535 ? first : active[owner];
    [active,owner,probe,stop] active[owner+2] = probe == -65535 ? stop : active[owner+2];
    [probe] if (probe >= -65534) { [probe] return -probe; }
    [owner,packed] var position: 0..65535 = owner == 1 ? packed / 65536 : packed % 65536;
    [position,first,active,owner] if (position < first || position >= active[owner+2]) { [] return 0; }
    [position] return position;
}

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
intent TraceRoot(kind: string, operand: 0..65535) -> -2..2 {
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
intent TraceInputMode(contractId: 0..1024, writes: 0..16) -> 1..3 {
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

// Two adjacent interned names share a word. Each of its two 6-bit
// fields is a candidate slot, never proof that the name is in scope.
intent IndexLocal(word[1]: 0..4095, key: 1..65535, position: 0..63) -> 0..63 {
    uses [];
    updates word[0] = key % 2 == 0 ? word[0] / 64 * 64 + position : position * 64 + word[0] % 64;
    ensures result == position;
}
proc indexLocal implements IndexLocal {
    [word,key,position] word[0] = key % 2 == 0 ?
        word[0] / 64 * 64 + position : position * 64 + word[0] % 64;
    [position] return position;
}

// Only the active prefix of this function's row is visible. When a
// sibling reuses a slot the previous key must no longer find that slot.
intent LocalIndex<i64>(names[64]: -9223372036854775808..9223372036854775807,
                       visible: 0..64, key: 1..65535, word: 0..4095) -> -1..63 {
    uses [];
    ensures result == (key % 2 == 0 ?
        (word % 64 < visible && names[word % 64] == key ? word % 64 : -1) :
        (word / 64 < visible && names[word / 64] == key ? word / 64 : -1));
}
proc localIndex implements LocalIndex {
    [key,word] var pos: 0..63 = key % 2 == 0 ? word % 64 : word / 64;
    [pos,visible] if (pos >= visible) { [] return -1; }
    [names,pos,key] return names[pos] == key ? pos : -1;
}

// A duplicate preserves the active row and the slot directory. A new
// declaration publishes its name and position in the same operation.
intent AddLocal<i64>(names[64]: -9223372036854775808..9223372036854775807,
                     used: 0..63, key: 1..65535, word[1]: 0..4095) -> 0..64 {
    uses [LocalIndex,IndexLocal];
    updates names[used] = (key % 2 == 0 ?
        (word[0] % 64 < used && names[word[0] % 64] == key ? names[used] : key) :
        (word[0] / 64 < used && names[word[0] / 64] == key ? names[used] : key));
    updates word[0] = (key % 2 == 0 ?
        (word[0] % 64 < used && names[word[0] % 64] == key ? word[0] : word[0] / 64 * 64 + used) :
        (word[0] / 64 < used && names[word[0] / 64] == key ? word[0] : used * 64 + word[0] % 64));
    ensures result == (key % 2 == 0 ?
        (word[0] % 64 < used && names[word[0] % 64] == key ? 0 : used + 1) :
        (word[0] / 64 < used && names[word[0] / 64] == key ? 0 : used + 1));
}
proc addLocal implements AddLocal {
    [localIndex,names,used,key,word] var existing = localIndex(names,used,key,word[0]);
    [existing] if (existing >= 0) {
        [word] word[0] = word[0];
        [names,used] names[used] = names[used];
        [] return 0;
    }
    [names,used,key] names[used] = key;
    [indexLocal,word,key,used] var pos = indexLocal(word,key,used);
    [pos] return pos + 1;
}

// Copy only the chosen parameter's declared bounds and unit. The binding
// phase decides which row to borrow, before checking forward calls.
intent LinkView<i64>(loCell[1]: -9223372036854775808..9223372036854775807,
                     hiCell[1]: -9223372036854775808..9223372036854775807,
                     unitCell[1]: 0..65535, left: -9223372036854775808..9223372036854775807,
                     right: -9223372036854775808..9223372036854775807, unitId: 0..65535) -> 0..0 {
    uses [];
    requires left <= right;
    updates loCell[0] = left;
    updates hiCell[0] = right;
    updates unitCell[0] = unitId;
    ensures result == 0;
}
proc linkView implements LinkView {
    [loCell,left] loCell[0] = left;
    [hiCell,right] hiCell[0] = right;
    [unitCell,unitId] unitCell[0] = unitId;
    [] return 0;
}

// A full set of rows has no next slot. Leave every line unchanged
// and return zero, outside every valid owner's interval.
intent Node(owner: 1..1024, used[1]: 0..32, lines[32]: 0..129048577,
            position: 1..129048577) -> 0..32799 {
    uses [];
    updates lines[used[0] == 32 ? 31 : used[0]] = used[0] == 32 ? lines[31] : position;
    updates used[0] = used[0] == 32 ? 32 : used[0] + 1;
    ensures result == (used[0] == 32 ? 0 : owner * 32 + used[0]) &&
        (result == 0 || result / 32 == owner && result % 32 == used[0]);
}
proc node implements Node {
    [used] var prior: 0..32 = used[0];
    [prior] if (prior == 32) {
        [lines] lines[31] = lines[31];
        [used] used[0] = 32;
        [] return 0;
    }
    [lines,prior,position] lines[prior] = position;
    [used,prior] used[0] = prior + 1;
    [owner,prior] return owner * 32 + prior;
}

// Reference 1 denotes a call. Local slots are recorded as slot + 2.
// A parameter has no producer node. The result may not be an input.
intent DataParent(owner: 1..1024, params: 0..8, total: 1..32, reference: 1..40) -> -1..32798 {
    uses [];
    ensures result == (reference > params + total ? -1 : reference <= params + 1 ?
        0 : owner * 32 + reference - params - 2);
}
proc dataParent implements DataParent {
    [reference,params,total] if (reference > params + total) { [] return -1; }
    [params,reference] if (reference < params + 2) { [] return 0; }
    [owner,reference,params] return owner * 32 + (reference - 2 - params);
}

// Positive waves are complete. Zero is unseen and -1 is on the DFS stack.
intent BeginNode(status[1]: -1..32) -> -1..32 {
    uses [];
    updates status[0] = status[0] == 0 ? -1 : status[0];
    ensures result == status[0];
}
proc beginNode implements BeginNode {
    [status] var old: -1..32 = status[0];
    [status,old] status[0] = old > 0 ? old : -1;
    [old] return old;
}
intent NextWave(prior: 1..32, predecessor: 1..31) -> 2..32 {
    uses [];
    ensures result == (prior > predecessor ? prior : predecessor + 1) &&
        result >= prior && result > predecessor;
}
fn nextWave implements NextWave {
    return [prior,predecessor] = prior <= predecessor ? predecessor + 1 : prior;
}
intent FinishNode(status[1]: -1..32, scheduleCell[1]: 0..32799,
                  owner: 1..1024, rowId: 32..32799, placed: 0..31, total: 1..32,
                  level: 1..32) -> 1..32 {
    uses [];
    requires status[0] == -1 && scheduleCell[0] == 0 && placed < total &&
        rowId >= owner * 32 && rowId < owner * 32 + total && level <= placed + 1;
    updates status[0] = level;
    updates scheduleCell[0] = rowId;
    ensures result == placed + 1 && level <= result && result <= total;
}
proc finishNode implements FinishNode {
    [status,level] status[0] = level;
    [scheduleCell,rowId] scheduleCell[0] = rowId;
    [placed] return placed + 1;
}

// IDs 1..16383 name local declarations. Eight unused slots for
// signature zero keep every real parameter in 16392..24583.
intent ParameterRow(position: 8..8199) -> 16392..24583 {
    uses [];
    ensures result == position + 16384 && result - 16384 == position && result > 16383;
}
fn parameterRow implements ParameterRow {
    return [position] = position + 16384;
}

intent FormalPosition(descriptor: 1..24583) -> 0..8199 {
    uses [];
    requires descriptor <= 16383 || descriptor >= 16392;
    ensures result == (descriptor <= 16383 ? 0 : descriptor - 16384);
}
fn formalPosition implements FormalPosition {
    return [descriptor] = descriptor >= 16392 ? descriptor - 16384 : 0;
}

// Zero denotes a local declaration. Each group of eight parameter rows
// belongs to one intent, starting at parameterRow(8).
intent CellOwner(descriptor: 1..24583) -> 0..1024 {
    uses [];
    ensures result == (descriptor < 16392 ? 0 : (descriptor - 16384) / 8);
}
fn cellOwner implements CellOwner {
    return [descriptor] = descriptor < 16392 ? 0 : (descriptor - 16384) / 8;
}

intent BeginParameter(specId: 1..1024, sizeCell[1]: 0..8) -> 0..8199 {
    uses [];
    updates sizeCell[0] = sizeCell[0] < 8 ? sizeCell[0]+1 : 8;
    ensures result == (sizeCell[0] == 8 ? 0 : specId * 8 + sizeCell[0]);
}
proc beginParameter implements BeginParameter {
    [sizeCell] var n: 0..8 = sizeCell[0];
    [sizeCell,n] sizeCell[0] = n == 8 ? 8 : n + 1;
    [n,specId] return n < 8 ? specId * 8 + n : 0;
}

intent ViewSlot(specId: 1..1024, position: 0..7, width: 0..1024) -> 0..24583 {
    uses [ParameterRow];
    ensures result == (width == 0 ? 0 : 16384 + specId * 8 + position);
}
fn viewSlot implements ViewSlot {
    return [specId,position,width,parameterRow] = width > 0 ? parameterRow(specId * 8 + position) : 0;
}

// Install a block once. Zero denotes an unbound slot, never a valid name.
intent InstallNames(names[7]: 0..65535,
                    a: 1..65535, b: 1..65535, c: 1..65535, d: 1..65535, e: 1..65535, f: 1..65535, g: 1..65535) -> 7..7 {
    uses [];
    requires names[0] == 0 && names[1] == 0 && names[2] == 0 && names[3] == 0 && names[4] == 0 && names[5] == 0 && names[6] == 0;
    updates names[0] = a;
    updates names[1] = b;
    updates names[2] = c;
    updates names[3] = d;
    updates names[4] = e;
    updates names[5] = f;
    updates names[6] = g;
    ensures result == 7;
}
proc installNames implements InstallNames {
    [names,a] names[0] = a;
    [names,b] names[1] = b;
    [names,c] names[2] = c;
    [names,d] names[3] = d;
    [names,e] names[4] = e;
    [names,f] names[5] = f;
    [names,g] names[6] = g;
    [] return 7;
}

// Keys are interned spellings. Group candidates by byte length so that
// the proof only compares names that can occur together on one path.
intent Builtin(key: 0..65535, width: 0..2147483647, names[21]: 1..65535) -> -1..4 {
    uses [];
    ensures result == (
        width == 3 ? (key == names[0] ? 1 : key == names[1] ? 1 :
            key == names[2] ? 1 : key == names[3] ? 1 : -1) :
        width == 4 ? (key == names[4] ? 1 : key == names[5] ? 1 :
            key == names[6] ? 2 : key == names[7] ? 3 : -1) :
        width == 5 ? (key == names[8] ? 0 : key == names[9] ? 1 : -1) :
        width == 6 ? (key == names[10] ? 0 : key == names[11] ? 1 :
            key == names[12] ? 1 : key == names[13] ? 3 : -1) :
        width == 7 ? (key == names[14] ? 0 : key == names[15] ? 1 : -1) :
        width == 8 ? (key == names[16] ? 3 : key == names[17] ? 4 : -1) :
        width == 9 ? (key == names[18] ? 1 : key == names[19] ? 1 : -1) :
        width == 11 ? (key == names[20] ? 0 : -1) :
        -1);
}
proc builtin implements Builtin {
    [width] if (width == 3) {
        [key,names] if (key == names[0]) { [] return 1; }
        [key,names] if (key == names[1]) { [] return 1; }
        [key,names] if (key == names[2]) { [] return 1; }
        [key,names] if (key == names[3]) { [] return 1; }
        [] return -1;
    }
    [width] if (width == 4) {
        [key,names] if (key == names[4]) { [] return 1; }
        [key,names] if (key == names[5]) { [] return 1; }
        [key,names] if (key == names[6]) { [] return 2; }
        [key,names] if (key == names[7]) { [] return 3; }
        [] return -1;
    }
    [width] if (width == 5) {
        [key,names] if (key == names[8]) { [] return 0; }
        [key,names] if (key == names[9]) { [] return 1; }
        [] return -1;
    }
    [width] if (width == 6) {
        [key,names] if (key == names[10]) { [] return 0; }
        [key,names] if (key == names[11]) { [] return 1; }
        [key,names] if (key == names[12]) { [] return 1; }
        [key,names] if (key == names[13]) { [] return 3; }
        [] return -1;
    }
    [width] if (width == 7) {
        [key,names] if (key == names[14]) { [] return 0; }
        [key,names] if (key == names[15]) { [] return 1; }
        [] return -1;
    }
    [width] if (width == 8) {
        [key,names] if (key == names[16]) { [] return 3; }
        [key,names] if (key == names[17]) { [] return 4; }
        [] return -1;
    }
    [width] if (width == 9) {
        [key,names] if (key == names[18]) { [] return 1; }
        [key,names] if (key == names[19]) { [] return 1; }
        [] return -1;
    }
    [width] if (width == 11) {
        [key,names] if (key == names[20]) { [] return 0; }
        [] return -1;
    }
    [] return -1;
}

// Only a single ASCII operator can select a checked native helper.
intent MathOp(width: 0..2147483647, head: 0..255,
              plus: 1..65535, minus: 1..65535, times: 1..65535, divideBy: 1..65535, remainder: 1..65535) -> 0..65535 {
    uses [];
    ensures result == (width != 1 ? 0 :
        head == 43 ? plus : head == 45 ? minus : head == 42 ? times : head == 47 ? divideBy : head == 37 ? remainder : 0);
}
proc mathOp implements MathOp {
    [width] if (width != 1) { [] return 0; }
    [head] if (head == 43) { [plus] return plus; }
    [head] if (head == 45) { [minus] return minus; }
    [head] if (head == 42) { [times] return times; }
    [head] if (head == 47) { [divideBy] return divideBy; }
    [head] if (head == 37) { [remainder] return remainder; }
    [] return 0;
}

// A local declaration may not shadow a buffer, function or built-in.
// Builtin returns -1 for a miss. Zero is a valid arity.
intent GlobalName(bufferId: 0..512, functionId: 0..1024, builtinArity: -1..4) -> 0..1 {
    uses [];
    ensures result == (bufferId != 0 || functionId != 0 || builtinArity >= 0 ? 1 : 0);
}
proc globalName implements GlobalName {
    [bufferId,functionId,builtinArity] return bufferId != 0 || functionId != 0 || builtinArity >= 0 ? 1 : 0;
}

// A prefix, infix or conditional node has already parsed one to three
// operands. Publish them at this level in source order.
intent SaveDirect(cells[3]: 0..65535, first: -65535..-1, second: 0..65535,
                  third: 0..65535, latest: 1..65535) -> 1..3 {
    uses [];
    requires cells[0] == 0 && cells[1] == 0 && cells[2] == 0 &&
        (second == 0 ? third == 0 && -first == latest :
         -first < second && (third == 0 ? second == latest : second < third && third == latest));
    updates cells[0] = -first;
    updates cells[1] = second;
    updates cells[2] = third;
    ensures result == (third == 0 ? (second == 0 ? 1 : 2) : 3);
}
proc saveDirect implements SaveDirect {
    [cells,first] cells[0] = -first;
    [cells,second] cells[1] = second;
    [cells,third] cells[2] = third;
    [second,third] return second == 0 ? 1 : third == 0 ? 2 : 3;
}

intent ReadyTag<i64>(kind: 1..65535, form: -10..10, width: 0..8, literal: 0..1,
    extentValue: -9223372036854775808..9223372036854775807, negative: 1..65535, sliceName: 1..65535) -> -1..65535 {
    uses [OperandShape];
    requires form <= -8 || form > 0;
    ensures result == (
        form == 8 || form == -8 ? kind :
        form == 6 && width == 1 ? negative :
        (form == -9 || form == 10 && kind == sliceName) && width == 2 ?
            (literal == 1 && extentValue >= 1 && extentValue <= 1024 ? sliceName : -1) :
        form == 1 && width == 3 || (form == 5 || form == 7 || form == 9 || form == -9) && width == 1 ||
        (form >= 2 && form <= 4 || form == 6 || form == 10 || form == -10) && width == 2 ? kind : 0);
}
proc readyTag implements ReadyTag {
    [operandShape,form,width] var shape = operandShape(form < 0 ? -form : form,width,form > 0 ? 1 : 0);
    [shape] if (shape == 0) { [] return 0; }
    [shape] if (shape == 2) { [negative] return negative; }
    [shape,form,kind,sliceName] if (shape == 3 || form == 10 && kind == sliceName) {
        [literal,extentValue,sliceName] return literal == 0 || extentValue < 1 || extentValue > 1024 ? -1 : sliceName;
    }
    [kind] return kind;
}

// A squared difference is zero exactly for matching names. It fits
// i64 and represents a miss without splitting the lookup by order.
intent SameName<i64>(name: 1..65535, candidate: 0..65535) -> 0..1 {
    uses [];
    ensures result == ((name-candidate)*(name-candidate) == 0 ? 1 : 0);
}
fn sameName implements SameName {
    return [name,candidate] = name == candidate ? 1 : 0;
}

// Names are nonzero and unused cells are zero. Take the first match.
intent WriteTarget<i64>(names[8]: 0..65535, owner: 1..1024, name: 1..65535) -> 0..8199 {
    uses [SameName];
    ensures result == ((name-names[0])*(name-names[0]) == 0 ? owner*8+0 :
        (name-names[1])*(name-names[1]) == 0 ? owner*8+1 :
        (name-names[2])*(name-names[2]) == 0 ? owner*8+2 :
        (name-names[3])*(name-names[3]) == 0 ? owner*8+3 :
        (name-names[4])*(name-names[4]) == 0 ? owner*8+4 :
        (name-names[5])*(name-names[5]) == 0 ? owner*8+5 :
        (name-names[6])*(name-names[6]) == 0 ? owner*8+6 :
        (name-names[7])*(name-names[7]) == 0 ? owner*8+7 : 0);
}
proc writeTarget implements WriteTarget {
    [sameName,name,names] if (sameName(name,names[0]) == 1) { [owner] return owner*8+0; }
    [sameName,name,names] if (sameName(name,names[1]) == 1) { [owner] return owner*8+1; }
    [sameName,name,names] if (sameName(name,names[2]) == 1) { [owner] return owner*8+2; }
    [sameName,name,names] if (sameName(name,names[3]) == 1) { [owner] return owner*8+3; }
    [sameName,name,names] if (sameName(name,names[4]) == 1) { [owner] return owner*8+4; }
    [sameName,name,names] if (sameName(name,names[5]) == 1) { [owner] return owner*8+5; }
    [sameName,name,names] if (sameName(name,names[6]) == 1) { [owner] return owner*8+6; }
    [sameName,name,names] if (sameName(name,names[7]) == 1) { [owner] return owner*8+7; }
    [] return 0;
}

// Reject a released local before inspecting its shape. An incoming
// window is either the full extent or the literal slice width. A zero
// required width denotes a scalar context, including text indexing.
intent ViewFault(k: string, descriptor: 0..24583, status: 0..3,
                 physical: 0..1024, required: 0..1024, window: 0..1024) -> string {
    uses [];
    ensures result == (status == 3 && descriptor > 0 && descriptor < 16384 ? "released" :
        required > 0 ? (window > physical || window != required ? "array-length" : "") :
        k != "at" && physical > 0 ? "type" : "");
}
proc viewFault implements ViewFault {
    [status,descriptor] if (status == 3 && descriptor > 0 && descriptor < 16384) { [] return "released"; }
    [required] if (required == 0) { [physical,k] return physical == 0 || k == "at" ? "" : "type"; }
    [required,window,physical] return required == window && window <= physical ? "" : "array-length";
}

// The index has already been bound. Validate the element interval
// and preserve the earlier diagnostic when both rules fail.
intent LoanFault<i64>(actualLow: -9223372036854775808..9223372036854775807,
              actualHigh: -9223372036854775808..9223372036854775807,
              minimum: -9223372036854775808..9223372036854775807,
              maximum: -9223372036854775808..9223372036854775807,
              actual: 0..65535, required: 0..65535) -> string {
    uses [];
    ensures result == (actualLow < minimum || actualHigh > maximum ? "array-range" : actual != required ? "index-unit" : "");
}
proc loanFault implements LoanFault {
    [actualLow,minimum,actualHigh,maximum] if (actualLow < minimum || maximum < actualHigh) { [] return "array-range"; }
    [actual,required] return required == actual ? "" : "index-unit";
}

// An update describes the entry state. Neither operand may read the result.
intent MentionsResult(indexHeight: -64..64, valueHeight: -64..64) -> 0..1 {
    uses [Mentions];
    requires indexHeight != 0 && valueHeight != 0;
    ensures result == (indexHeight < 0 || valueHeight < 0 ? 1 : 0);
}
fn mentionsResult implements MentionsResult {
    return [mentions,indexHeight,valueHeight] = mentions(indexHeight) == 1 ? 1 : mentions(valueHeight);
}

// Only a following identifier introduces a resource transfer or a
// streamed call. Assignment and indexing take precedence over assert.
intent SourceAction(k: string, safe: 0..1, following: 0..7, destination: 0..1) -> 0..1 {
    uses [];
    ensures result == (k == "if" || k == "while" || k == "var" || k == "return" ||
        safe == 1 && k == "assert" && destination == 0 ||
        following == 1 && (safe == 1 ? k == "seal" || k == "release" : k == "stream") ? 1 : 0);
}
proc sourceAction implements SourceAction {
    [k] if (k == "if" || k == "while" || k == "var" || k == "return") { [] return 1; }
    [safe,k] if (safe == 1 && k == "assert") { [destination] return 1-destination; }
    [following] if (following != 1) { [] return 0; }
    [safe,k] return safe == 1 ? (k == "seal" || k == "release" ? 1 : 0) : k == "stream" ? 1 : 0;
}

intent ActionError(k: string, safe: 0..1, json: 0..1, invoked: 0..1) -> string {
    uses [];
    ensures result == (k == "do" || safe == 0 && json == 1 && k == "stream" ?
        (invoked == 1 ? "" : "statement") :
        json == 0 || k == "var" || k == "set" || k == "return" ||
        safe == 1 && (k == "seal" || k == "release" || k == "assert") ? "" : "action");
}
proc actionError implements ActionError {
    [k,safe,json] if (k == "do" || safe == 0 && json == 1 && k == "stream") {
        [invoked] return invoked == 1 ? "" : "statement";
    }
    [json,k] if (json == 0 || k == "var" || k == "set" || k == "return") { [] return ""; }
    [safe,k] return safe == 1 && (k == "assert" || k == "seal" || k == "release") ? "" : "action";
}
