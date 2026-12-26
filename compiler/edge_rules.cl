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
