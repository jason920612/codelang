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
intent TraceOperand(operands[8]: 0..262143, parentId: 1..262143,
                    position: 0..7, total: 1..8) -> 1..262142 {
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
intent SaveDirect(cells[3]: 0..262143, first: -262143..-1, second: 0..262143,
                  third: 0..262143, latest: 1..262143) -> 1..3 {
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

// Reject a released local before inspecting its shape. An incoming
// window is either the full extent or the literal slice width. A zero
// required width denotes a scalar context, including text indexing.
intent ViewFault(k: string, descriptor: 0..28168, status: 0..3,
                 physical: -1048576..1024, required: -1048577..1024, window: -1048576..1024) -> string {
    uses [];
    ensures result == (status == 3 && descriptor > 0 && descriptor < 16384 ? "released" :
        required < 0 ? (k!="id" || physical>=0 || descriptor==0 || descriptor>=16384 || status==0 ? "move-source" : "") :
        required > 0 ? (window!=required && window!= -required || physical<required && physical> -required ? "array-length" : "") :
        k != "at" && physical != 0 ? "type" : "");
}
proc viewFault implements ViewFault {
    [status,descriptor] if (status == 3 && descriptor > 0 && descriptor < 16384) { [] return "released"; }
    [required] if (required < 0) {
        [k,physical,descriptor,status] return k=="id" && physical<0 && descriptor>0 && descriptor<16384 && status!=0 ? "" : "move-source";
    }
    [required] if (required == 0) { [physical,k] return physical == 0 || k == "at" ? "" : "type"; }
    [required,window,physical] return window!=required && window!= -required || physical<required && physical> -required ? "array-length" : "";
}

// The index has already been bound. Validate the element interval
// and preserve the earlier diagnostic when both rules fail.
intent LoanFault<i64>(actualLow: -9223372036854775808..9223372036854775807,
              actualHigh: -9223372036854775808..9223372036854775807,
              minimum: -9223372036854775808..9223372036854775807,
              maximum: -9223372036854775808..9223372036854775807,
              actual: 0..65535, required: 0..65535, view: 1..28168, sameLength: 0..1) -> string {
    uses [];
    ensures result == (view<16384 ? (sameLength==0 ? "move-length" : actual!=required ? "index-unit" :
        actualLow!=minimum || actualHigh!=maximum ? "array-range" : "") :
        actualLow < minimum || actualHigh > maximum ? "array-range" : actual != required ? "index-unit" : "");
}
proc loanFault implements LoanFault {
    [view] if (view<16384) {
        [sameLength] if (sameLength==0) { [] return "move-length"; }
        [actual,required] if (actual!=required) { [] return "index-unit"; }
        [actualLow,minimum,actualHigh,maximum] return actualLow==minimum && actualHigh==maximum ? "" : "array-range";
    }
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

// Local descriptors use zero for a scalar, positive widths for frame
// storage and negative bounds for heap storage. Only the latter may
// exceed 1024 cells. The live length always comes from the parameter.
intent ResolveExtent<i64>(width[1]: -1048577..1024, position[1]: -1..7, j: -1..7,
    descriptors[8]: 0..28168, minimum[8]: -9223372036854775808..9223372036854775807,
    maximum[8]: -9223372036854775808..9223372036854775807, units[8]: 0..65535, index: 0..65535) -> string {
    uses [];
    requires width[0]== -1048577 || width[0]== -1 || width[0]==0;
    updates position[0] = j;
    updates width[0] = width[0]!= -1048577 && j >= 0 && descriptors[j] == 0 && minimum[j] >= 0 && maximum[j] >= 1 && maximum[j] <= (width[0]<0 ? 1048576 : 1024) &&
        (units[j] == 0 || units[j] == index) ? (width[0]<0 ? -maximum[j] : maximum[j]) : width[0];
    ensures result == (j < 0 ? "unknown-value" : descriptors[j] != 0 ? "array-length" :
        minimum[j] < 0 || maximum[j] < 1 || maximum[j] > (width[0]<0 ? 1048576 : 1024) ? "array-size" :
        units[j] != 0 && units[j] != index ? "index-unit" : "");
}
proc resolveExtent implements ResolveExtent {
    [position,j] position[0] = j;
    [j] if (j == -1) { [width] width[0] = width[0]; [] return "unknown-value"; }
    [width,descriptors,minimum,maximum,units,j,index] var status: string =
        descriptors[j] != 0 ? "array-length" :
        minimum[j] <= -1 || maximum[j] <= 0 || maximum[j] >= (width[0]<0 ? 1048576 : 1024)+1 ? "array-size" :
        units[j] != 0 && units[j] != index ? "index-unit" : "";
    [width,maximum,status,j] width[0] = status == "" && width[0]!= -1048577 ? (width[0]<0 ? -maximum[j] : maximum[j]) : width[0];
    [status] return status;
}

// Only contracted bodies reach this gate. The raw 'do' form is
// rejected before binding. Index stores may never publish a write root.
intent LocalGate(root[1]: 0..16383, site: 1..16383, k: string,
                 width: -1048577..1024, targetKind: string) -> 0..1 {
    uses [];
    updates root[0] = k == "return" || k == "var" && width == 0 || k == "set" && targetKind == "id" ? site : 0;
    ensures result == (k == "if" || k == "while" ? 1 : 0);
}
proc localGate implements LocalGate {
    [root,site,k,width,targetKind] root[0] =
        k == "return" || k == "var" && width == 0 || k == "set" && targetKind == "id" ? site : 0;
    [k] return k == "if" || k == "while" ? 1 : 0;
}

// A move passes the old slot as site. All other declarations pass
// their statement number. The access contract always names two
// distinct cells. For a fresh declaration the second one is unchanged.
intent PlaceLocal<i64>(declared[64]: 0..28168, access[64]: 0..3 @Access,
    offsetCell[1]: 0..1024 @Cells, cellPeak[1]: 0..1024 @Cells, sizeInSlots: 1..64,
    width: -1048577..1024 @Cells, site: 0..16383, used: 0..1024 @Cells) -> -1..1024 @Cells {
    uses [ReserveCells];
    requires width== -1048577 ? site<sizeInSlots-1 && declared[site]>0 && declared[site]<16384 &&
        (access[site]==1 || access[site]==2) : site>0;
    updates declared[sizeInSlots-1] = width== -1048577 ? declared[site] : site;
    updates access[sizeInSlots-1] = width== -1048577 ? access[site] : width==0 ? 0 : 1;
    updates access[width== -1048577 ? site : sizeInSlots==1 ? 63 : 0] =
        width== -1048577 ? 3 : access[sizeInSlots==1 ? 63 : 0];
    updates offsetCell[0] = width <= 0 ? offsetCell[0] : used;
    updates cellPeak[0] = width > 0 && used + width <= 1024 && used + width > cellPeak[0] ? used + width : cellPeak[0];
    ensures result == (width<=0 ? used : used + width > 1024 ? -1 : used + width);
}
proc placeLocal implements PlaceLocal {
    [width] if (width== -1048577) {
        [declared,site,sizeInSlots] declared[sizeInSlots-1]=declared[site];
        [access,site,sizeInSlots] access[sizeInSlots-1]=access[site];
        [access,site] access[site]=3;
    } else {
        [declared,sizeInSlots,site] declared[sizeInSlots-1]=site;
        [access,sizeInSlots,width] access[sizeInSlots-1]=width==0 ? 0 : 1;
        [sizeInSlots] var keep=sizeInSlots==1 ? 63 : 0;
        [access,keep] access[keep]=access[keep];
    }
    [width] if (width <= 0) {
        [offsetCell] offsetCell[0] = offsetCell[0];
        [cellPeak] cellPeak[0] = cellPeak[0];
        [used] return used;
    }
    [offsetCell,used] offsetCell[0] = used;
    [reserveCells,used,width] var next: -1..1024 @Cells = reserveCells(used,width);
    [cellPeak,next] cellPeak[0] = next > cellPeak[0] ? next : cellPeak[0];
    [next] return next;
}

intent ExactCapacity<i64>(lowEnd: -9223372036854775808..9223372036854775807,
                       highEnd: -9223372036854775808..9223372036854775807,
                       width: -1048576..1024) -> 0..1 {
    uses [];
    ensures result == (lowEnd == (width<0 ? -width : width) && highEnd == lowEnd ? 1 : 0);
}
fn exactCapacity implements ExactCapacity {
    return [lowEnd,highEnd,width] = lowEnd != (width<0 ? -width : width) || highEnd != lowEnd ? 0 : 1;
}

intent LocalLimit(available: -1048576..1024, width: 1..1024) -> -1..1048575 {
    uses [SliceLimit];
    ensures result == (available<0 ? (-available<width ? -1 : -available-width) :
        available<width ? -1 : available-width);
}
fn localLimit implements LocalLimit {
    return [sliceLimit,available,width] = sliceLimit(available<0 ? -available : available,width);
}

// A transferred array needs an owner, not a numeric initializer.
intent LocalInitializer<i64>(countSlots:0..64, width:-1048577..1024,
        kind:string, payload:-9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result==(countSlots==0 || width!=0 && width!= -1048577 && (kind!="num" || payload!=0) ? 0 : 1);
}
fn localInitializer implements LocalInitializer {
    return [countSlots,width,kind,payload] = countSlots>0 &&
        (width==0 || width== -1048577 || kind=="num" && payload==0) ? 1 : 0;
}

// Neither a move nor an access annotation evaluates a scalar RHS.
// Only an actual declaration initializes its own cell history.
intent LocalProof(k:string,width:-1048577..1024) -> 0..5 {
    uses [];
    ensures result==(k=="while" ? 1 : k=="return" ? 2 : k=="assert" ? 3 : k=="if" ? 4 :
        k=="set" || k=="var" && width!= -1048577 ? 5 : 0);
}
fn localProof implements LocalProof {
    return [k,width] = k=="while" ? 1 : k=="return" ? 2 : k=="assert" ? 3 : k=="if" ? 4 :
        k=="set" || k=="var" && width!= -1048577 ? 5 : 0;
}
