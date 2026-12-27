// Index 0 is reserved. Reject a full table before touching any row.
intent NextIndex(used: 0..1048576 @Slot, capacityLimit: 1..1048576 @Slot) -> 0..1048575 @Slot {
    uses [];
    ensures result == (used + 1 < capacityLimit ? used + 1 : 0);
}
proc nextIndex implements NextIndex {
    [used] var candidate: 1..1048577 @Slot = used + 1;
    [candidate,capacityLimit] if (candidate >= capacityLimit) { [] return 0; }
    [candidate] return candidate;
}

// Each frame owns one 1024-cell region of the interpreter's memory.
// Check both the declaration and the final region before computing the address.
intent CellAddress(baseFrame: 0..65472, startCell: 0..1023, width: 1..1024, subscript: -2147483648..2147483647) -> -1..1048575 {
    uses [];
    requires baseFrame % 64 == 0;
    ensures result == (subscript >= 0 && subscript < width && startCell + width <= 1024 ?
        baseFrame * 16 + startCell + subscript : -1);
}
proc cellAddress implements CellAddress {
    [startCell,width] if (startCell + width > 1024) { [] return -1; }
    [subscript,width] if (subscript < 0 || subscript >= width) { [] return -1; }
    [startCell,subscript] var relative: 0..1023 = startCell + subscript;
    [relative,startCell,width] assert startCell <= relative && relative < startCell + width;
    [baseFrame,relative] return baseFrame * 16 + relative;
}

// Bound the first element of a nonempty window without computing
// start + width on a potentially untrusted caller's index.
intent SliceLimit(available: 0..1048576, width: 1..1024) -> -1..1048575 {
    uses [];
    ensures result == (available < width ? -1 : available - width);
}
proc sliceLimit implements SliceLimit {
    [width,available] if (width > available) { [] return -1; }
    [available,width] var lastStart: 0..1048575 = available - width;
    [lastStart,width,available] assert lastStart + width == available;
    [lastStart] return lastStart;
}

// Each caller records a whole view (code 0) or the row of a proven
// slice start (rows 33..32767). Rows 1..32 are comparison premises.
// Using a dense encoding prevents a decoded offset from naming a premise.
intent SymbolicView(owner: 1..24583, start: 0..32767) -> 32736..804781823 {
    uses [];
    requires start == 0 || start >= 33;
    ensures result == owner * 32736 + (start == 0 ? 0 : start - 32) &&
        result / 32736 == owner &&
        (result % 32736 == 0 ? 0 : result % 32736 + 32) == start;
}
proc symbolicView implements SymbolicView {
    [start] var startCode: 0..32735 = start > 0 ? start - 32 : 0;
    [owner,startCode] return owner * 32736 + startCode;
}

intent ViewOwner(binding: 32736..804781823) -> 1..24583 {
    uses [];
    ensures result == binding / 32736;
}
fn viewOwner implements ViewOwner {
    return [binding] = binding / 32736;
}

intent ViewOffset(binding: 32736..804781823) -> 0..32767 {
    uses [];
    ensures result == (binding % 32736 == 0 ? 0 : binding % 32736 + 32) &&
        (result == 0 || result >= 33);
}
proc viewOffset implements ViewOffset {
    [binding] var startCode: 0..32735 = binding % 32736;
    [startCode] if (startCode == 0) { [] return 0; }
    [startCode] return 32 + startCode;
}

// Passing all of a dynamic local as a fixed view needs an exact length.
intent FullWindow<i64>(lowEnd: -9223372036854775808..9223372036854775807,
                       highEnd: -9223372036854775808..9223372036854775807,
                       width: 1..1024) -> 0..1 {
    uses [];
    ensures result == (lowEnd == width && highEnd == width ? 1 : 0);
}
fn fullWindow implements FullWindow {
    return [lowEnd,highEnd,width] = lowEnd != width || highEnd != width ? 0 : 1;
}

// Before subtracting an index from a length, both must be nonnegative
// and their intervals nonempty. The length cannot exceed the allocation.
// A negative capacity encodes the heap upper bound on Mac. AMD64 uses
// the positive size. In both cases, the actual length still limits reads.
intent WindowSource<i64>(first: -9223372036854775808..9223372036854775807,
                       last: -9223372036854775808..9223372036854775807,
                       least: -9223372036854775808..9223372036854775807,
                       most: -9223372036854775808..9223372036854775807,
                       capacityLimit: -1048576..1048576, limit: -1..1048575) -> 0..1 {
    uses [];
    ensures result == (first >= 0 && first < limit+1 && first <= last &&
                       least >= 0 && most < (capacityLimit<0 ? -capacityLimit : capacityLimit)+1 && least <= most ? 1 : 0);
}
proc windowSource implements WindowSource {
    [first,last,limit,least,most,capacityLimit] return
        first > -1 && first < limit+1 && first <= last &&
        least > -1 && most < (capacityLimit<0 ? -capacityLimit : capacityLimit)+1 && least <= most ? 1 : 0;
}

// For start = base + offset use the greatest possible offset. A
// negative or unbounded offset cannot certify a shorter window.
intent WindowPrefix<i64>(lowEnd: -9223372036854775808..9223372036854775807,
                         highEnd: -9223372036854775808..9223372036854775807) -> -1..1024 {
    uses [];
    ensures result == (0 <= lowEnd && lowEnd <= highEnd && highEnd <= 1024 ? highEnd : -1);
}
proc windowPrefix implements WindowPrefix {
    [lowEnd,highEnd] if (lowEnd < 0 || highEnd < lowEnd || highEnd > 1024) { [] return -1; }
    [highEnd] return highEnd;
}

// The lower bound on length - base must cover both the offset
// and the entire window.
intent WindowNeed(width: 1..1024, prefix: 0..1024) -> 1..2048 {
    uses [];
    ensures result == width + prefix;
}
fn windowNeed implements WindowNeed {
    return [prefix,width] = prefix + width;
}

intent WindowRoom<i64>(lowEnd: -9223372036854775808..9223372036854775807,
                       highEnd: -9223372036854775808..9223372036854775807,
                       needed: 1..2048) -> 0..1 {
    uses [];
    ensures result == (lowEnd <= highEnd && lowEnd >= needed ? 1 : 0);
}
proc windowRoom implements WindowRoom {
    [lowEnd,highEnd] if (highEnd < lowEnd) { [] return 0; }
    [needed,lowEnd] return needed > lowEnd ? 0 : 1;
}

// A missing length has position -1. Never use it to index any row.
// Nonzero descriptors denote array parameters. A failed declaration
// preserves the original width. Check shape before bounds and units.
// Test the first rejected integer at each boundary. Equality can
// then share the failure path instead of branching through later checks.
intent SetExtent<i64>(width[1]: 0..1024, position[1]: -1..7, j: -1..7,
    descriptors[8]: 0..24583, minimum[8]: -9223372036854775808..9223372036854775807,
    maximum[8]: -9223372036854775808..9223372036854775807, units[8]: 0..65535, index: 0..65535) -> string {
    uses [];
    updates position[0] = j;
    updates width[0] = j >= 0 && descriptors[j] == 0 && minimum[j] >= 0 && maximum[j] >= 1 && maximum[j] <= 1024 &&
        (units[j] == 0 || units[j] == index) ? maximum[j] : width[0];
    ensures result == (j < 0 ? "unknown-value" : descriptors[j] != 0 ? "array-length" :
        minimum[j] < 0 || maximum[j] < 1 || maximum[j] > 1024 ? "array-size" :
        units[j] != 0 && units[j] != index ? "index-unit" : "");
}
proc setExtent implements SetExtent {
    [position,j] position[0] = j;
    [j] if (j == -1) { [width] width[0] = width[0]; [] return "unknown-value"; }
    [descriptors,minimum,maximum,units,j,index] var status: string =
        descriptors[j] != 0 ? "array-length" :
        minimum[j] <= -1 || maximum[j] <= 0 || maximum[j] >= 1025 ? "array-size" :
        units[j] != 0 && units[j] != index ? "index-unit" : "";
    [width,maximum,status,j] width[0] = status == "" ? maximum[j] : width[0];
    [status] return status;
}

// A local with no annotation takes the full range of its integer type.
// Check the declared width before checking the name and slot.
intent PrepareLocal<i64>(marked[1]: 0..1,
    lowCell[1]: -9223372036854775808..9223372036854775807,
    highCell[1]: -9223372036854775808..9223372036854775807,
    big: 0..1, reserved: 0..1, home[1]: 0..63, n: 0..64) -> string {
    uses [];
    updates marked[0] = 1;
    updates lowCell[0] = marked[0] == 1 ? lowCell[0] : big == 1 ? -9223372036854775808 : -2147483648;
    updates highCell[0] = marked[0] == 1 ? highCell[0] : big == 1 ? 9223372036854775807 : 2147483647;
    updates home[0] = n == 64 ? home[0] : n;
    ensures result == (marked[0] == 1 && big == 0 && (lowCell[0] < -2147483648 || highCell[0] > 2147483647) ? "range" :
        reserved == 1 ? "reserved" : n == 64 ? "limit" : "");
}
proc prepareLocal implements PrepareLocal {
    [marked] var prior = marked[0];
    [marked] marked[0] = 1;
    [lowCell,prior,big] lowCell[0] = prior == 1 ? lowCell[0] : big == 1 ? -9223372036854775808 : -2147483648;
    [highCell,prior,big] highCell[0] = prior == 1 ? highCell[0] : big == 1 ? 9223372036854775807 : 2147483647;
    [home,n] home[0] = n < 64 ? n : home[0];
    [big,lowCell,highCell] if (big == 0 && (lowCell[0] < -2147483648 || highCell[0] > 2147483647)) { [] return "range"; }
    [reserved,n] return reserved == 1 ? "reserved" : n == 64 ? "limit" : "";
}

// Each branch has a distinct row. Its child block can be at depth
// 48, so the branch statement itself can be at most 47 levels deep.
intent AccessRow(depth: 0..47, position: 0..63) -> 0..3071 {
    uses [];
    ensures result == depth * 64 + position && result / 64 == depth && result % 64 == position;
}
fn accessRow implements AccessRow {
    return [depth,position] = depth * 64 + position;
}

// Access zero denotes a scalar. Only a mutable (1) or sealed (2)
// resource can change. Released (3) remains terminal.
intent ChangeAccess(prior[1]: 0..3 @Access, sealing: 0..1) -> 0..3 @Access {
    uses [];
    updates prior[0] = prior[0] == 0 ? 0 : prior[0] == 3 || sealing == 0 ? 3 : 2;
    ensures result == (prior[0] == 0 || prior[0] == 3 ? 0 : sealing == 0 ? 3 : prior[0] == 1 ? 2 : 0);
}
proc changeAccess implements ChangeAccess {
    [prior] var old: 0..3 @Access = prior[0];
    [old] if (old == 0) { [prior] prior[0] = 0; [] return 0; }
    [prior,old,sealing] prior[0] = old == 3 || sealing == 0 ? 3 : 2;
    [old] if (old == 3) { [] return 0; }
    [sealing,old] if (sealing == 1 && old != 1) { [] return 0; }
    [prior] return prior[0];
}

// A local scalar has access zero. A parameter has descriptor zero or
// a view descriptor >= 16384, so its previous access cell is irrelevant.
// A valid local array keeps its destination even on a late access error.
// This lets the binder check its required dependency before that error.
intent Transition(position[1]: -1..63, dest[1]: 0..24583, access[64]: 0..3 @Access,
    descriptors[64]: 0..24583, j: -1..63, transfer: 0..1, sealing: 0..1) -> 0..5 {
    uses [ChangeAccess];
    updates position[0] = j;
    updates dest[0] = j < 0 || descriptors[j] == 0 || descriptors[j] >= 16384 ||
        (transfer == 1 ? access[j] == 0 : access[j] != 0) ? 0 : descriptors[j];
    updates access[j < 0 ? 0 : j] = j < 0 ? access[0] :
        descriptors[j] == 0 || descriptors[j] >= 16384 || transfer == 0 || access[j] == 0 ? access[j] :
        access[j] == 3 || sealing == 0 ? 3 : 2;
    ensures result == (j < 0 ? 1 : transfer == 0 ?
        (descriptors[j] == 0 || descriptors[j] >= 16384 || access[j] != 0 ? 2 : 0) :
        descriptors[j] == 0 || descriptors[j] >= 16384 || access[j] == 0 ? 3 :
        access[j] == 3 ? 4 : sealing == 1 && access[j] == 2 ? 5 : 0);
}
proc transition implements Transition {
    [position,j] position[0] = j;
    [j] if (j < 0) {
        [dest] dest[0] = 0;
        [access] access[0] = access[0];
        [] return 1;
    }
    [descriptors,j] var d = descriptors[j];
    [access,j] var prior: 0..3 @Access = access[j];
    [d,prior,transfer] if (d == 0 || d >= 16384 || (transfer == 1 ? prior == 0 : prior != 0)) {
        [dest] dest[0] = 0;
        [access,j,prior] access[j] = prior;
        [transfer] return transfer == 1 ? 3 : 2;
    }
    [dest,d] dest[0] = d;
    [transfer] if (transfer == 0) {
        [access,j,prior] access[j] = prior;
        [] return 0;
    }
    [changeAccess,access,j,sealing] var next: 0..3 @Access = changeAccess(access[j,1],sealing);
    [prior,next] return next != 0 ? 0 : prior == 3 ? 4 : 5;
}

// Convert only the selected error to a string after checking dependencies.
// An unused diagnostic could consume the last available string slot.
intent BindingFault(code: 1..5) -> string {
    uses [];
    ensures result == (code == 1 ? "unknown-value" : code == 2 ? "immutable" :
        code == 3 ? "resource" : code == 4 ? "released" : "read-only");
}
proc bindingFault implements BindingFault {
    [code] if (code <= 2) { [code] return code == 1 ? "unknown-value" : "immutable"; }
    [code] return code == 3 ? "resource" : code == 4 ? "released" : "read-only";
}

// Save the visible prefix at a loop header. Assignments, loops and
// any earlier ordered use all require evaluation in program order.
intent BeginBinding(ordered[1]: 0..1, scope[1]: 0..64, n: 0..64,
                    k: string, saved[1]: 0..64) -> 0..1 {
    uses [];
    updates ordered[0] = k == "set" || k == "while" ? 1 : ordered[0];
    updates scope[0] = n;
    updates saved[0] = k == "while" ? n : saved[0];
    ensures result == (k == "seal" || k == "release" ? 1 : 0);
}
proc beginBinding implements BeginBinding {
    [scope,n] scope[0] = n;
    [saved,k,n] saved[0] = k == "while" ? n : saved[0];
    [ordered,k] ordered[0] = k == "set" || k == "while" ? 1 : ordered[0];
    [k] return k == "seal" || k == "release" ? 1 : 0;
}

// Both binders permit a writable loan for a scalar assignment or return.
// Raw procedures additionally accept a standalone call.
intent WriteGate(root[1]: 0..16383, site: 1..16383, k: string,
                 width: 0..1024, direct: 0..1, raw: 0..1) -> 0..1 {
    uses [];
    updates root[0] = k == "return" || k == "var" && width == 0 || k == "set" && direct == 1 ||
        raw == 1 && k == "do" ? site : 0;
    ensures result == (k == "if" || k == "while" ? 1 : 0);
}
proc writeGate implements WriteGate {
    [root,site,k,width,direct,raw] root[0] = k == "do" ? (raw == 1 ? site : 0) :
        k == "return" || k == "var" && width == 0 || k == "set" && direct == 1 ? site : 0;
    [k] return k == "if" || k == "while" ? 1 : 0;
}

// Only the whole expression may write. Zero is the read-only case,
// a negative result rejects before any writable arguments are recorded.
intent WriteContext(writes: 0..8, site: 0..16383, rootId: 0..131071, expr: 1..131071) -> -1..16383 {
    uses [];
    ensures result == (writes == 0 ? 0 : site == 0 || rootId != expr ? -1 : site);
}
fn writeContext implements WriteContext {
    return [writes,site,rootId,expr] = writes == 0 ? 0 : site > 0 && rootId == expr ? site : -1;
}

// Visit only outer locals, never parameters or declarations from an arm.
// Save the input for the left arm. On the second pass save the left
// result and restore the original input before entering the right arm.
intent SaveAccess(saved[1]: 0..3 @Access, active[1]: 0..3 @Access, restore: 0..1,
                  j: 0..63, first: 0..8, limit: 1..64) -> 1..64 {
    uses [];
    requires first <= j && j < limit;
    updates saved[0] = active[0];
    updates active[0] = restore == 1 ? saved[0] : active[0];
    ensures result == j + 1 && result > first && result <= limit;
}
proc saveAccess implements SaveAccess {
    [saved] var entry: 0..3 @Access = saved[0];
    [saved,active] saved[0] = active[0];
    [active,entry,restore] active[0] = restore == 1 ? entry : active[0];
    [j] return j + 1;
}

// A positive result advances past this slot. A negative result stops
// at the first conflict and encodes the exact local name index. The
// function table starts at one, so no error address can be zero.
intent MergeAccess(a: 0..3 @Access, b[1]: 0..3 @Access, exitsA: 0..1, exitsB: 0..1,
                   j: 0..63, first: 0..8, limit: 1..64, owner: 1..1024) -> -65599..64 {
    uses [];
    requires first <= j && j < limit;
    updates b[0] = exitsB == 1 ? a : b[0];
    ensures result == (exitsA == 0 && exitsB == 0 && a != b[0] ? -(owner * 64 + j) : j + 1) &&
        (result < 0 ? (-result) / 64 == owner && (-result) % 64 == j : result <= limit);
}
proc mergeAccess implements MergeAccess {
    [b,exitsB,a] b[0] = exitsB == 1 ? a : b[0];
    [exitsA,a,b] if (exitsA == 0 && a != b[0]) { [owner,j] return -(owner * 64 + j); }
    [j] return j + 1;
}

// Frame-local storage is lexical. Sibling branches get the same base.
// The parser supplies an unsigned length before a view has been validated.
// Compare against free space first so even the largest i64 is safe.
intent ReserveCells<i64>(prior: 0..1024 @Cells, needCells: 0..9223372036854775807 @Cells) -> -1..1024 @Cells {
    uses [];
    ensures result == (needCells == 0 || needCells > 1024 - prior ? -1 : prior + needCells);
}
fn reserveCells implements ReserveCells {
    return [prior,needCells] = needCells > 0 && needCells <= 1024 - prior ? prior + needCells : -1;
}

// Every published local resets its access cell, including a scalar
// reusing the slot of a sealed or released array. Sibling branches
// share their incoming offset and contribute to the same peak.
intent PublishLocal<i64>(declared[64]: 0..24583, access[64]: 0..3 @Access,
    offsetCell[1]: 0..1024 @Cells, cellPeak[1]: 0..1024 @Cells, sizeInSlots: 1..64,
    width: 0..1024 @Cells, i: 1..16383, used: 0..1024 @Cells) -> -1..1024 @Cells {
    uses [ReserveCells];
    updates declared[sizeInSlots - 1] = i;
    updates access[sizeInSlots - 1] = width == 0 ? 0 : 1;
    updates offsetCell[0] = width == 0 ? offsetCell[0] : used;
    updates cellPeak[0] = width > 0 && used + width <= 1024 && used + width > cellPeak[0] ? used + width : cellPeak[0];
    ensures result == (used + width > 1024 ? -1 : used + width);
}
proc publishLocal implements PublishLocal {
    [declared,sizeInSlots,i] declared[sizeInSlots - 1] = i;
    [access,sizeInSlots,width] access[sizeInSlots - 1] = width == 0 ? 0 : 1;
    [width] if (width == 0) {
        [offsetCell] offsetCell[0] = offsetCell[0];
        [cellPeak] cellPeak[0] = cellPeak[0];
        [used] return used;
    }
    [offsetCell,used] offsetCell[0] = used;
    [reserveCells,used,width] var next: -1..1024 @Cells = reserveCells(used,width);
    [cellPeak,next] cellPeak[0] = next > cellPeak[0] ? next : cellPeak[0];
    [next] return next;
}

// Graph locals encode a scalar as width zero. Explicit array widths are
// nonzero. Only formal arrays contribute to an intent's input cell count.
intent DeclareWidth<i64>(sizeCell[1]: 0..1024 @Cells, total[1]: 0..1024 @Cells,
                         width: 0..9223372036854775807 @Cells, ownerId: 0..1024, json: 0..1) -> 0..1 {
    uses [ReserveCells];
    updates total[0] = ownerId > 0 && width > 0 && width <= 1024 - total[0] ? total[0] + width : total[0];
    updates sizeCell[0] = ownerId > 0 ?
        (width == 0 || width > 1024 - total[0] ? sizeCell[0] : width) :
        (width > 1024 || width == 0 && json == 0 ? sizeCell[0] : width);
    ensures result == (ownerId > 0 ?
        (width == 0 || width > 1024 - total[0] ? 0 : 1) :
        (width > 1024 || width == 0 && json == 0 ? 0 : 1));
}
proc declareWidth implements DeclareWidth {
    [ownerId] if (ownerId == 0) {
        [total] total[0] = total[0];
        [width,json] var valid: 0..1 = width > 1024 || width == 0 && json == 0 ? 0 : 1;
        [sizeCell,valid,width] sizeCell[0] = valid == 0 ? sizeCell[0] : width;
        [valid] return valid;
    }
    [reserveCells,total,width] var used: -1..1024 @Cells = reserveCells(total[0],width);
    [total,used] total[0] = used < 0 ? total[0] : used;
    [sizeCell,used,width] sizeCell[0] = used < 0 ? sizeCell[0] : width;
    [used] return used < 0 ? 0 : 1;
}

// Zero is reserved for the root frame. A child has 64 scalar slots.
intent PushFrame(baseFrame: 0..65472) -> 0..65472 {
    uses [];
    requires baseFrame % 64 == 0;
    ensures result == (baseFrame + 64 + 63 < 65536 ? baseFrame + 64 : 0);
}
fn pushFrame implements PushFrame {
    return [baseFrame] = baseFrame <= 65408 ? baseFrame + 64 : 0;
}

// The resume slot is one past the last visited operand. For a conditional,
// visit exactly one arm. A short-circuit operator may end after operand 0.
intent NextOperand(total: 0..8, resumeAt: 0..8, selection: 0..1, firstTrue: 0..1, andOp: 0..1, orOp: 0..1) -> -1..7 {
    uses [];
    ensures result == (resumeAt >= total ? -1 : resumeAt == 0 ? 0 :
        (andOp == 1 && firstTrue == 0 || orOp == 1 && firstTrue == 1) ? -1 :
        selection == 1 && total == 3 ? (resumeAt == 1 ? (firstTrue == 1 ? 1 : 2) : -1) : resumeAt);
}
proc nextOperand implements NextOperand {
    [total,resumeAt] if (total <= resumeAt) { [] return -1; }
    [resumeAt] if (resumeAt == 0) { [] return 0; }
    [andOp,orOp,firstTrue] if ((firstTrue == 1 ? orOp : andOp) == 1) { [] return -1; }
    [selection,total] if (selection == 0 || total != 3) { [resumeAt] return resumeAt; }
    [resumeAt] if (resumeAt != 1) { [] return -1; }
    [firstTrue] return firstTrue == 0 ? 2 : 1;
}

// A replay must identify the same expression, kind of fact, and both
// endpoints of its feasible range. Kind 0 is affine, 1 is an opaque
// comparison, 2 is a fixed contract fact, and 3 selects an input row.
// A row selection can use digits 0..7 and must never be a sign premise.
intent AffineFact(factKind: 0..3) -> 0..1 {
    uses [];
    ensures result == (factKind == 0 || factKind == 2 ? 1 : 0);
}
fn affineFact implements AffineFact {
    return [factKind] = factKind == 1 || factKind == 3 ? 0 : 1;
}

// The same imported expression can be visited at distinct call sites.
// Reserve zero for the caller's own body, and preserve both coordinates.
intent ChoiceSite<i64>(caller: 0..131071, expressionId: 1..131071) -> 1..17179869183 {
    uses [];
    ensures result == caller * 131072 + expressionId &&
        result / 131072 == caller && result % 131072 == expressionId;
}
fn choiceSite implements ChoiceSite {
    return [caller,expressionId] = caller * 131072 + expressionId;
}

// progress = [live length, replay prefix, rightmost nonterminal choice].
// A fresh slot starts at the lower endpoint. Replaying a slot requires
// the same expression, kind and bounds, and a direction still in range.
// The exclusive upper bounds below are at most 33 for progress and
// 8 for digits. They avoid a separate equality path at each endpoint.
intent RecordChoice<i64>(progress[3]: 0..32, saved[3]: -1..17179869183,
                    kinds[1]: 0..3, digits[1]: -1..7,
                    siteId: 1..17179869183, first: -1..7, last: -1..7, factKind: 0..3) -> 1..32 {
    uses [];
    requires progress[0] < 32 && progress[2] < progress[0] + 1 &&
        (factKind > 2 ? first == 0 && last > 0 :
        last < 2 && (factKind < 2 ? first < last + 1 : first == last)) &&
        (progress[0] >= progress[1] ||
            (saved[0] == siteId && saved[1] == first && saved[2] == last &&
             kinds[0] == factKind && first < digits[0] + 1 && digits[0] < last + 1));
    updates saved[0] = siteId;
    updates saved[1] = first;
    updates saved[2] = last;
    updates kinds[0] = factKind;
    updates digits[0] = progress[0] < progress[1] ? digits[0] : first;
    updates progress[2] = (progress[0] < progress[1] ? digits[0] : first) < last ?
        progress[0] + 1 : progress[2];
    updates progress[0] = progress[0] + 1;
    ensures result == progress[0] + 1;
}
proc recordChoice implements RecordChoice {
    [progress] var pos = progress[0] + 1;
    [progress,digits,first] var selected = progress[0] >= progress[1] ? first : digits[0];
    [saved,siteId] saved[0] = siteId;
    [saved,first] saved[1] = first;
    [saved,last] saved[2] = last;
    [kinds,factKind] kinds[0] = factKind;
    [digits,selected] digits[0] = selected;
    [progress,selected,last,pos] progress[2] = selected < last ? pos : progress[2];
    [progress,pos] progress[0] = pos;
    [pos] return pos;
}

// The last unfinished choice determines the next replay prefix.
// Empty prefix means every digit was at its final selection.
// An incomplete prefix returns -1 and leaves all replay state intact.
intent Advance<i64>(progress[3]: 0..32, digitCell[1]: -1..7, saved[3]: -1..17179869183, factKind: 0..3) -> -1..1 {
    uses [];
    requires progress[0] < progress[1] || (progress[2] < progress[0] + 1 &&
        (progress[2] == 0 || (factKind != 2 && saved[1] < digitCell[0] + 1 &&
         digitCell[0] < saved[2] && saved[2] < 8)));
    updates digitCell[0] = progress[0] < progress[1] || progress[2] == 0 ? digitCell[0] : digitCell[0] + 1;
    updates progress[0] = progress[0] < progress[1] ? progress[0] : 0;
    updates progress[1] = progress[0] < progress[1] ? progress[1] : progress[2];
    updates progress[2] = progress[0] < progress[1] ? progress[2] : 0;
    ensures result == (progress[0] < progress[1] ? -1 : progress[2] == 0 ? 0 : 1);
}
proc advance implements Advance {
    [progress] var pivot = progress[2];
    [progress] var incomplete = progress[0] < progress[1] ? 1 : 0;
    [digitCell,incomplete,pivot] digitCell[0] = incomplete == 1 || pivot == 0 ? digitCell[0] : digitCell[0] + 1;
    [progress,incomplete] progress[0] = incomplete == 1 ? progress[0] : 0;
    [progress,pivot,incomplete] progress[1] = incomplete == 1 ? progress[1] : pivot;
    [progress,incomplete,pivot] progress[2] = incomplete == 1 ? pivot : 0;
    [incomplete,pivot] return incomplete == 1 ? -1 : pivot > 0 ? 1 : 0;
}

// Only a declared output may be written through a borrowed view.
// Each site increments the tally once, even inside an inner branch.
// A local write needs live mutable access and never affects this tally.
// Descriptor zero marks a scalar target and always rejects a write.
intent WriteAccess(tally[1]: 0..131071, descriptor: 0..24583,
                   declared: 0..16, stateCode: 0..3) -> 0..1 {
    uses [];
    requires tally[0] < 131071;
    updates tally[0] = descriptor >= 16384 && declared != 0 ? tally[0] + 1 : tally[0];
    ensures result == (descriptor == 0 ? 0 : descriptor < 16384 ? (stateCode == 1 ? 1 : 0) :
                       declared == 0 ? 0 : 1);
}
proc requireWrite implements WriteAccess {
    [descriptor,declared] var borrowed = descriptor >= 16384 && declared > 0 ? 1 : 0;
    [tally,borrowed] tally[0] = tally[0] + borrowed;
    [descriptor,stateCode,borrowed] return descriptor == 0 ? 0 : descriptor < 16384 && stateCode == 1 ? 1 : borrowed;
}

// A difference interval proves equality only at [0,0]. A possible
// overlap must never be skipped in order to reuse an older write.
intent ClassifyOffset<i64>(leftEnd: -9223372036854775808..9223372036854775807,
                            rightEnd: -9223372036854775808..9223372036854775807) -> -1..1 {
    uses [];
    ensures result == (leftEnd == 0 && rightEnd == 0 ? 1 :
        leftEnd <= 0 && rightEnd >= 0 ? -1 : 0);
}
fn classifyOffset implements ClassifyOffset {
    return [leftEnd,rightEnd] = leftEnd > 0 || rightEnd < 0 ? 0 :
        leftEnd == 0 && rightEnd == 0 ? 1 : -1;
}

// Every path starts with empty scratch tables. Prefix replay lives
// outside those tables and is consumed only as each choice reappears.
intent ResetPath(rows[1]: 0..32767, terms[2]: 0..84192, orders[3]: 0..96,
                 groups[1]: 0..32, reads[3]: 0..131056, regions[3]: 0..32767,
                 separations[1]: 0..32, coordinates[1]: 0..16) -> 0..0 {
    uses [];
    updates rows[0] = 32;
    updates terms[0] = 0;
    updates terms[1] = 0;
    updates orders[0] = 0;
    updates orders[1] = 0;
    updates orders[2] = 0;
    updates groups[0] = 0;
    updates reads[0] = 0;
    updates reads[1] = 0;
    updates reads[2] = 0;
    updates regions[0] = 0;
    updates regions[1] = 0;
    updates regions[2] = 0;
    updates separations[0] = 0;
    updates coordinates[0] = 0;
    ensures result == 0;
}
proc resetPath implements ResetPath {
    [rows] rows[0] = 32;
    [terms] terms[0] = 0;
    [terms] terms[1] = 0;
    [orders] orders[0] = 0;
    [orders] orders[1] = 0;
    [orders] orders[2] = 0;
    [groups] groups[0] = 0;
    [reads] reads[0] = 0;
    [reads] reads[1] = 0;
    [reads] reads[2] = 0;
    [regions] regions[0] = 0;
    [regions] regions[1] = 0;
    [regions] regions[2] = 0;
    [separations] separations[0] = 0;
    [coordinates] coordinates[0] = 0;
    [] return 0;
}

// Each 1024-cell region belongs to a single call frame or to the
// external argument block. No view may straddle two such regions.
intent ViewAddress(viewBase: 0..1049599, width: 1..1024, subscript: -2147483648..2147483647) -> -1..1049599 {
    uses [];
    ensures result == (viewBase + width <= 1049600 && viewBase % 1024 + width <= 1024 &&
        subscript >= 0 && subscript < width ? viewBase + subscript : -1);
}
proc viewAddress implements ViewAddress {
    [viewBase,width] if (viewBase + width > 1049600) { [] return -1; }
    [viewBase,width] if (viewBase % 1024 + width > 1024) { [] return -1; }
    [subscript,width] if (subscript < 0 || width <= subscript) { [] return -1; }
    [viewBase,subscript] var absolute: 0..1049599 = viewBase + subscript;
    [absolute,viewBase,width] assert absolute >= viewBase && absolute < viewBase + width;
    [absolute] return absolute;
}

// The witness solver moves one coordinate by a signed amount. Its closed
// interval is fixed before this update. Other coordinates must not change.
intent MoveCoordinate<i64>(offsets[16]: 0..18014398509481984, position: 0..15,
        minimum: 0..18014398509481984, maximum: 0..18014398509481984,
        amount: -1152921504606846976..1152921504606846976) -> 0..18014398509481984 {
    uses [];
    requires minimum <= offsets[position] && offsets[position] <= maximum;
    updates offsets[position] = (offsets[position] + amount < minimum ? minimum :
        offsets[position] + amount > maximum ? maximum : offsets[position] + amount);
    ensures result == (offsets[position] + amount < minimum ? minimum :
        offsets[position] + amount > maximum ? maximum : offsets[position] + amount);
}
proc moveCoordinate implements MoveCoordinate {
    [offsets,position,amount] var changed = offsets[position] + amount;
    [changed,minimum] if (changed < minimum) {
        [offsets,position,minimum] offsets[position] = minimum;
        [minimum] return minimum;
    }
    [changed,maximum] if (changed > maximum) {
        [offsets,position,maximum] offsets[position] = maximum;
        [maximum] return maximum;
    }
    [offsets,position,changed] offsets[position] = changed;
    [changed] return changed;
}

// An entry trial has a separate 1024-cell store. A zero width denotes
// a string handle, which is read with the byte primitive instead.
intent SampleAddress<i64>(base: 0..65535, width: 0..1024, index: -9223372036854775808..9223372036854775807) -> -2..1023 {
    uses [];
    ensures result == (width == 0 ? -2 : index < 0 || index >= width ||
        base + index > 1023 || base + width > 1024 ? -1 : base + index);
}
proc sampleAddress implements SampleAddress {
    [width] if (width == 0) { [] return -2; }
    [base,width,index] if (index < 0 || index >= width || base + width > 1024 || base + index > 1023) { [] return -1; }
    [base,index] return base + index;
}

// A match in the inactive suffix can only occur after every live axis.
// The active length is checked after this first match.
intent FirstSample(sources[16]: -8..131071, e: 1..131071) -> 0..16 {
    uses [];
    ensures result == (
        sources[0] == e ? 0 :
        sources[1] == e ? 1 :
        sources[2] == e ? 2 :
        sources[3] == e ? 3 :
        sources[4] == e ? 4 :
        sources[5] == e ? 5 :
        sources[6] == e ? 6 :
        sources[7] == e ? 7 :
        sources[8] == e ? 8 :
        sources[9] == e ? 9 :
        sources[10] == e ? 10 :
        sources[11] == e ? 11 :
        sources[12] == e ? 12 :
        sources[13] == e ? 13 :
        sources[14] == e ? 14 :
        sources[15] == e ? 15 : 16);
}
proc firstSample implements FirstSample {
    [sources,e] if (sources[0] == e) { [] return 0; }
    [sources,e] if (sources[1] == e) { [] return 1; }
    [sources,e] if (sources[2] == e) { [] return 2; }
    [sources,e] if (sources[3] == e) { [] return 3; }
    [sources,e] if (sources[4] == e) { [] return 4; }
    [sources,e] if (sources[5] == e) { [] return 5; }
    [sources,e] if (sources[6] == e) { [] return 6; }
    [sources,e] if (sources[7] == e) { [] return 7; }
    [sources,e] if (sources[8] == e) { [] return 8; }
    [sources,e] if (sources[9] == e) { [] return 9; }
    [sources,e] if (sources[10] == e) { [] return 10; }
    [sources,e] if (sources[11] == e) { [] return 11; }
    [sources,e] if (sources[12] == e) { [] return 12; }
    [sources,e] if (sources[13] == e) { [] return 13; }
    [sources,e] if (sources[14] == e) { [] return 14; }
    [sources,e] if (sources[15] == e) { [] return 15; }
    [] return 16;
}

intent SampleAxis(first: 0..16, active: 0..16) -> 0..16 {
    uses [];
    ensures result == (first < active ? first : 16);
}
fn sampleAxis implements SampleAxis {
    return [active,first] = active <= first ? 16 : first;
}

// A concrete address has a single source throughout one replay.
// Preserve its value even if another symbolic index selected a
// different sample for the same address.
intent SampleCell<i64>(owner[1]: 0..131071, dest[1]: -9223372036854775808..9223372036854775807, samples[16]: -9223372036854775808..9223372036854775807,
    axis: 0..16, lowEnd: -9223372036854775808..9223372036854775807, highEnd: -9223372036854775808..9223372036854775807,
    expressionId: 1..131071, previous: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    updates owner[0] = owner[0] == 0 ? expressionId : owner[0];
    updates dest[0] = owner[0] != 0 && owner[0] != expressionId ? previous :
        axis == 16 ? (lowEnd <= highEnd ? lowEnd : dest[0]) :
        (samples[axis] < lowEnd || samples[axis] > highEnd ? dest[0] : samples[axis]);
    ensures result == (owner[0] != 0 && owner[0] != expressionId ? 1 :
        axis == 16 ? (lowEnd <= highEnd ? 1 : 0) :
        (samples[axis] < lowEnd || samples[axis] > highEnd ? 0 : 1));
}
proc sampleCell implements SampleCell {
    [owner] var selected: 0..131071 = owner[0];
    [selected] if (selected == 0) { [expressionId] selected = expressionId; }
    [owner,selected] owner[0] = selected;
    [selected,expressionId] if (selected != expressionId) {
        [dest,previous] dest[0] = previous;
        [] return 1;
    }
    [samples,axis,lowEnd] var candidate = axis == 16 ? lowEnd : samples[axis];
    [candidate,lowEnd,highEnd] if (candidate < lowEnd || candidate > highEnd) {
        [dest] dest[0] = dest[0];
        [] return 0;
    }
    [dest,candidate] dest[0] = candidate;
    [] return 1;
}

// Source and graph statements, proof rows and store versions each
// have a dedicated cursor. The caller supplies the last usable index.
// A failed reservation must leave the cursor unchanged.
intent StoreRow(cursorCell[1]: 0..32767, rowLimit: 1..32767) -> 0..32767 {
    uses [];
    updates cursorCell[0] = cursorCell[0] < rowLimit ? cursorCell[0]+1 : cursorCell[0];
    ensures result == (cursorCell[0] >= rowLimit ? 0 : cursorCell[0]+1);
}
proc storeRow implements StoreRow {
    [cursorCell,rowLimit] var next: 0..32767 = cursorCell[0] >= rowLimit ? 0 : cursorCell[0]+1;
    [cursorCell,next] cursorCell[0] = next == 0 ? cursorCell[0] : next;
    [next] return next;
}

// Positive versions are individual stores. Negative versions name loop heads.
// Owner and version must both agree before relating two reads.
intent SameSnapshot(ownerA: 1..24583, versionA: -1000000..131056, ownerB: 1..24583, versionB: -1000000..131056) -> 0..1 {
    uses [];
    ensures result == (ownerA == ownerB && versionA == versionB ? 1 : 0);
}
fn sameSnapshot implements SameSnapshot {
    return [ownerA,versionA,ownerB,versionB] = versionA != versionB || ownerA != ownerB ? 0 : 1;
}

// Access information follows the declared edge. Modes are 0 unseen,
// 1 read, 2 write, 3 both. Reads and writes must survive the union independently.
intent MergeUse(access[1]: 0..3, accessMode: 0..3) -> 0..3 {
    uses [];
    updates access[0] = accessMode == 0 ? access[0] :
        access[0] == 0 || access[0] == accessMode ? accessMode : 3;
    ensures result == (accessMode == 0 ? access[0] :
        access[0] == 0 || access[0] == accessMode ? accessMode : 3) &&
        result % 2 == (access[0] % 2 != 0 || accessMode % 2 != 0 ? 1 : 0) &&
        result / 2 == (access[0] / 2 != 0 || accessMode / 2 != 0 ? 1 : 0);
}
proc mergeUse implements MergeUse {
    [access,accessMode] var combined: 0..3 = accessMode == 0 || access[0] == 3 ? access[0] :
        access[0] == 0 || accessMode == 3 || access[0] == accessMode ? accessMode : 3;
    [access,combined] access[0] = combined;
    [combined] return combined;
}

// The gap is startB - startA for two already bounded, nonempty windows.
// All possible gaps are disjoint (1), all overlap (0), or the interval
// alone is insufficient (-1). Adjacent half-open ranges are disjoint.
intent SliceGap(lowGap: -1048575..1048575, highGap: -1048575..1048575,
                widthA: 1..1024, widthB: 1..1024) -> -1..1 {
    uses [];
    requires lowGap <= highGap;
    ensures result == (lowGap >= widthA || highGap <= -widthB ? 1 :
        lowGap > -widthB && highGap < widthA ? 0 : -1);
}
proc sliceGap implements SliceGap {
    [lowGap,widthA] if (lowGap >= widthA) { [] return 1; }
    [highGap,widthB] if (highGap <= -widthB) { [] return 1; }
    [lowGap,widthB,highGap,widthA] return lowGap <= -widthB || highGap >= widthA ? -1 : 0;
}
