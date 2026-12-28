// Interned names are nonzero, stable handles for one compilation.
// Borrow just the forward cell selected by the name and the next row
// of the reverse and location tables. Duplicate keys leave all four cells intact.
intent RegisterSymbol(forward[1]: 0..1408, reverse[1]: 0..65535, total[1]: 0..1408,
                      location[1]: 0..129048577, key: 1..65535, id: 1..1408, at: 1..129048577) -> 0..1408 {
    uses [];
    requires id == total[0] + 1 && forward[0] <= total[0] && reverse[0] == 0 && location[0] == 0;
    updates forward[0] = forward[0] == 0 ? id : forward[0];
    updates reverse[0] = forward[0] == 0 ? key : reverse[0];
    updates total[0] = forward[0] == 0 ? id : total[0];
    updates location[0] = forward[0] == 0 ? at : location[0];
    ensures result == (forward[0] == 0 ? id : 0);
}
proc registerSymbol implements RegisterSymbol {
    [forward] var prior: 0..1408 = forward[0];
    [forward,prior,id] forward[0] = prior == 0 ? id : prior;
    [reverse,prior,key] reverse[0] = prior == 0 ? key : 0;
    [total,prior,id] total[0] = prior == 0 ? id : total[0];
    [location,prior,at] location[0] = prior == 0 ? at : 0;
    [prior,forward,total,reverse,key,location,at] assert prior != 0 || (forward[0] == total[0] && reverse[0] == key && location[0] == at);
    [prior,id] return prior == 0 ? id : 0;
}

// Every edge has an ordered position and a strictly earlier child.
// The caller borrows just the eight cells belonging to the parent.
intent TraceOperand(operands[8]: 0..131071, parentId: 1..131071,
                    position: 0..7, total: 1..8) -> 1..131070 {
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
intent Node(owner: 1..1408, used[1]: 0..32, lines[32]: 0..129048577,
            position: 1..129048577) -> 0..45087 {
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
intent DataParent(owner: 1..1408, params: 0..8, total: 1..32, reference: 1..40) -> -1..45086 {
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
intent FinishNode(status[1]: -1..32, scheduleCell[1]: 0..45087,
                  owner: 1..1408, rowId: 32..45087, placed: 0..31, total: 1..32,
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
intent ParameterRow(position: 8..11271) -> 16392..27655 {
    uses [];
    ensures result == position + 16384 && result - 16384 == position && result > 16383;
}
fn parameterRow implements ParameterRow {
    return [position] = position + 16384;
}

intent FormalPosition(descriptor: 1..28168) -> 0..11271 {
    uses [];
    requires descriptor <= 16383 || descriptor >= 16392;
    ensures result == (descriptor >= 16392 && descriptor < 27656 ? descriptor - 16384 : 0);
}
fn formalPosition implements FormalPosition {
    return [descriptor] = descriptor >= 16392 && descriptor < 27656 ? descriptor - 16384 : 0;
}

// Zero denotes a local declaration. Each group of eight parameter rows
// belongs to one intent, starting at parameterRow(8).
intent CellOwner(descriptor: 1..28168) -> 0..1408 {
    uses [];
    ensures result == (descriptor >= 16392 && descriptor < 27656 ? (descriptor - 16384) / 8 : 0);
}
fn cellOwner implements CellOwner {
    return [descriptor] = descriptor >= 16392 && descriptor < 27656 ? (descriptor - 16384) / 8 : 0;
}

intent BeginParameter(specId: 1..1408, sizeCell[1]: 0..8) -> 0..11271 {
    uses [];
    updates sizeCell[0] = sizeCell[0] < 8 ? sizeCell[0]+1 : 8;
    ensures result == (sizeCell[0] == 8 ? 0 : specId * 8 + sizeCell[0]);
}
proc beginParameter implements BeginParameter {
    [sizeCell] var n: 0..8 = sizeCell[0];
    [sizeCell,n] sizeCell[0] = n == 8 ? 8 : n + 1;
    [n,specId] return n < 8 ? specId * 8 + n : 0;
}

intent ViewSlot(specId: 1..1408, position: 0..7, width: 0..1024) -> 0..27655 {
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
    proof { split width at 6; }
}

// Conservative upper bound of each builtin's runtime return value in <i64>
// effect-verified procedures. 0 denotes void/zero, 1 boolean, 255 byte,
// 65535 interned handle, 2147483647 length, INT64_MAX arbitrary integer.
intent BuiltinHi<i64>(key: 0..65535, width: 0..2147483647, names[21]: 1..65535) -> 0..9223372036854775807 {
    uses [];
    ensures result == (
        width == 3 ? (key == names[0] ? 65535 : key == names[1] ? 2147483647 : 0) :
        width == 4 ? (key == names[4] || key == names[7] ? 65535 : key == names[6] ? 255 : 0) :
        width == 5 ? (key == names[8] ? 2147483647 : 0) :
        width == 6 ? (key == names[10] || key == names[12] ? 65535 : key == names[11] ? 9223372036854775807 : 0) :
        width == 8 ? (key == names[16] ? 65535 : key == names[17] ? 1 : 0) :
        width == 9 ? (key == names[18] || key == names[19] ? 1 : 0) :
        width == 11 ? (key == names[20] ? 1 : 0) :
        0);
}
fn builtinHi implements BuiltinHi {
    return [width,key,names] =
        width == 3 ? (key == names[0] ? 65535 : key == names[1] ? 2147483647 : 0) :
        width == 4 ? (key == names[4] || key == names[7] ? 65535 : key == names[6] ? 255 : 0) :
        width == 5 ? (key == names[8] ? 2147483647 : 0) :
        width == 6 ? (key == names[10] || key == names[12] ? 65535 : key == names[11] ? 9223372036854775807 : 0) :
        width == 8 ? (key == names[16] ? 65535 : key == names[17] ? 1 : 0) :
        width == 9 ? (key == names[18] || key == names[19] ? 1 : 0) :
        width == 11 ? (key == names[20] ? 1 : 0) :
        0;
    proof { split width at 6; }
}

// Unary minus uses subtraction with zero as its left operand.
// Multi-character comparison and logical operators must return zero.
intent MathOp(kind: string) -> 0..5 {
    uses [];
    ensures result == (kind == "neg" ? 2 : kind == "+" ? 1 : kind == "-" ? 2 :
        kind == "*" ? 3 : kind == "/" ? 4 : kind == "%" ? 5 : 0);
}
proc mathOp implements MathOp {
    [kind] if (kind == "neg") { [] return 2; }
    [kind] if (kind == "+") { [] return 1; }
    [kind] if (kind == "-") { [] return 2; }
    [kind] if (kind == "*") { [] return 3; }
    [kind] if (kind == "/") { [] return 4; }
    [kind] if (kind == "%") { [] return 5; }
    [] return 0;
}

// A local declaration may not shadow a buffer, function or built-in.
// Builtin returns -1 for a miss. Zero is a valid arity.
intent GlobalName(bufferId: 0..512, functionId: 0..1408, builtinArity: -1..4) -> 0..1 {
    uses [];
    ensures result == (bufferId != 0 || functionId != 0 || builtinArity >= 0 ? 1 : 0);
}
proc globalName implements GlobalName {
    [bufferId,functionId,builtinArity] return bufferId != 0 || functionId != 0 || builtinArity >= 0 ? 1 : 0;
}

// A prefix, infix or conditional node has already parsed one to three
// operands. Publish them at this level in source order.
intent SaveDirect(cells[3]: 0..131071, first: -131071..-1, second: 0..131071,
                  third: 0..131071, latest: 1..131071) -> 1..3 {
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
    proof { split form at 0; }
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
intent WriteTarget<i64>(names[8]: 0..65535, owner: 1..1408, name: 1..65535) -> 0..11271 {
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

// A negative extent reports an invalid named length. Otherwise reject
// a released local before inspecting its shape. An incoming
// window is either the full extent or the literal slice width. A zero
// required width denotes a scalar context, including text indexing.
intent ViewWindow<i64>(k: string, named: 0..1,
                  sliceVal: -9223372036854775808..9223372036854775807,
                  extD: 0..1048576) -> 0..1048577 {
    uses [];
    ensures result == (named == 1 ? 1 : k == "slice" ? (sliceVal >= 0 && sliceVal <= 1048576 ? sliceVal : 1048577) : extD);
}
fn viewWindow implements ViewWindow {
    return [named,k,sliceVal,extD] = named == 1 ? 1 : k == "slice" ? (sliceVal >= 0 && sliceVal <= 1048576 ? sliceVal : 1048577) : extD;
}

intent ViewFault(k: string, descriptor: 0..28168, status: 0..3,
                 physical: -1..1048576, required: 0..1024, window: 0..1048577) -> string {
    uses [];
    ensures result == (physical < 0 ? "slice-length" :
        status == 3 && descriptor > 0 && descriptor < 16384 ? "released" :
        required > 0 ? (window > physical || window != required ? "array-length" : "") :
        k != "at" && physical > 0 ? "type" : "");
}
proc viewFault implements ViewFault {
    [physical] if (physical < 0) { [] return "slice-length"; }
    [status,descriptor] if (status == 3 && descriptor > 0 && descriptor < 16384) { [] return "released"; }
    [required] if (required == 0) { [physical,k] return physical == 0 || k == "at" ? "" : "type"; }
    [required,window,physical] return required == window && window <= physical ? "" : "array-length";
    proof { split required at 1; }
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
    proof { split safe at 1; }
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

// Validate a global buffer capacity; returns cells if valid, else 0.
intent BufferSize<i64>(cells: -9223372036854775808..9223372036854775807) -> 0..1048576 {
    uses [];
    ensures result == (cells >= 1 && cells <= 1048576 ? cells : 0);
}
fn bufferSize implements BufferSize {
    return [cells] = cells >= 1 && cells <= 1048576 ? cells : 0;
}

// Header constraints for effectful verified procedures: body required,
// i64 arithmetic required, and string parameters/results excluded.
intent HasString4(inU[4]: 0..65535, strTag: 1..65535) -> 0..1 {
    uses [];
    ensures result == (inU[0] == strTag || inU[1] == strTag || inU[2] == strTag || inU[3] == strTag ? 1 : 0);
}
fn hasString4 implements HasString4 {
    return [inU,strTag] = inU[0] == strTag || inU[1] == strTag || inU[2] == strTag || inU[3] == strTag ? 1 : 0;
}

// Reject invalid match selectors (missing, string, array, or real).
intent MatchBadSelector(atEnd:0..1, isStr:0..1, ext:0..1048576, isReal:0..2) -> 0..1 {
    uses [];
    ensures result == (atEnd==1 || isStr==1 || ext>0 || isReal>0 ? 1 : 0);
}
fn matchBadSelector implements MatchBadSelector {
    return [atEnd,isStr,ext,isReal] = atEnd==1 || isStr==1 || ext>0 || isReal>0 ? 1 : 0;
}

// Reject invalid record index bindings.
intent RecordIndexBad(isAt:0..1, te:-65535..65535, grp:-65535..65535) -> 0..1 {
    uses [];
    ensures result == (isAt==1 && te!=0 && te!=grp && te!= -grp ? 1 : 0);
}
fn recordIndexBad implements RecordIndexBad {
    return [isAt,te,grp] = isAt==1 && te!=0 && te!=grp && te!= -grp ? 1 : 0;
}

// Check whether a candidate effect header is missing a body, narrow, or returns a string.
intent EffectHeaderCheck(bodyId:0..16383, isWide:0..1, outU:0..65535, strTag:1..65535, hasParamStr:0..1) -> string {
    uses [];
    ensures result == (bodyId==0 ? "effect-context" : isWide==0 ? "effect-width" : outU==strTag || hasParamStr==1 ? "effect-string" : "");
}
fn effectHeaderCheck implements EffectHeaderCheck {
    return [bodyId,isWide,outU,strTag,hasParamStr] = bodyId==0 ? "effect-context" : isWide==0 ? "effect-width" : outU==strTag || hasParamStr==1 ? "effect-string" : "";
}

// Check whether an effect entry is neither a known buffer nor a builtin.
intent BadEffect(hasBuf:0..512, hasBuiltins:0..65535, bi:-1..31) -> 0..1 {
    uses [];
    ensures result == (hasBuf==0 && (hasBuiltins==0 || bi<0) ? 1 : 0);
}
fn badEffect implements BadEffect {
    return [hasBuf,hasBuiltins,bi] = hasBuf==0 && (hasBuiltins==0 || bi<0) ? 1 : 0;
}

// Check whether a local name collides with result, a function, or a catalog symbol.
intent ReservedLocal(isRes:0..1, fnId:0..1408, catId:0..4096) -> 0..1 {
    uses [];
    ensures result == (isRes==1 || fnId>0 || catId>0 ? 1 : 0);
}
fn reservedLocal implements ReservedLocal {
    return [isRes,fnId,catId] = isRes==1 || fnId>0 || catId>0 ? 1 : 0;
}

// Check whether another event parameter shares the reserved length symbol.
intent SharedLenBad(a:0..11271, b:0..11271, l:0..65535, ep7:0..65535) -> 0..1 {
    uses [];
    ensures result == (a!=b && l==ep7 ? 1 : 0);
}
fn sharedLenBad implements SharedLenBad {
    return [a,b,l,ep7] = a!=b && l==ep7 ? 1 : 0;
}

// Classify an unresolved call in bindName as missing-dependency, unknown-function, or arity mismatch.
intent BuiltinCallErr(ba:-1..4, catId:0..4096, cnt:0..8, marked:0..1) -> string {
    uses [];
    ensures result == (marked < 0 ? "" : ba<0 ? (catId>0 ? "missing-dependency" : "unknown-function") : cnt!=ba ? "arity" : "");
}
fn builtinCallErr implements BuiltinCallErr {
    return [marked,ba,catId,cnt] = marked < 0 ? "" : ba<0 ? (catId>0 ? "missing-dependency" : "unknown-function") : cnt!=ba ? "arity" : "";
}

// Select a sum-of-length form for reassociation.
intent GroupForm(front:0..32767, kf:string, back:0..32767, kb:string) -> 0..32767 {
    uses [];
    ensures result == (kf=="+" && kb=="#" ? front : kb=="+" && kf=="#" ? back : 0);
}
fn groupForm implements GroupForm {
    return [front,kf,back,kb] = kf=="+" && kb=="#" ? front : kb=="+" && kf=="#" ? back : 0;
}

// Check whether an unconstrained text literal comparison may introduce a choice.
intent TextChoiceReady(ordered:0..1, prior:0..65535, frame:-32768..65535, demand:0..2, col:0..1, hasPre:0..131071, fCount:0..64) -> 0..1 {
    uses [];
    ensures result == (ordered+prior+demand+col+hasPre==0 && frame==0 && fCount<32 ? 1 : 0);
}
fn textChoiceReady implements TextChoiceReady {
    return [ordered,prior,demand,col,hasPre,frame,fCount] = ordered+prior+demand+col+hasPre==0 && frame==0 && fCount<32 ? 1 : 0;
}

// Map a symbolic bound for lexicographic ranking (mode 0) or builtin lower bound (mode 1).
intent SymBound<i64>(v:-9223372036854775808..9223372036854775807, mode:0..1) -> -9223372036854775808..2147483647 {
    uses [];
    ensures result == (mode==0 ? (v>0 ? 2147483647 : 0) : (v==9223372036854775807 ? -9223372036854775808 : 0));
}
fn symBound implements SymBound {
    return [mode,v] = mode==0 ? (v>0 ? 2147483647 : 0) : (v==9223372036854775807 ? -9223372036854775808 : 0);
}
