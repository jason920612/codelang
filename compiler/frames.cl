// A zero width denotes a scalar. On 0..1024 the quotient is one only
// at zero. The executable body needs neither a division nor a loop.
intent InputWidth(width: 0..1024) -> 1..1024 {
    uses [];
    ensures result == width + (1024 - width) / 1024;
}
fn inputWidth implements InputWidth {
    return [width] = width == 0 ? 1 : width;
}

// A function with a body owns a contiguous interval in the statement
// table. A negative cursor skips a definition with no body, a positive
// result is the exclusive end. Read only one next start at each step.
intent BodyStop(cursorId: 1..1024, total: 1..1024, following: 0..16383, rowTotal: 0..16383) -> -1024..16384 {
    uses [];
    requires cursorId <= total && following <= rowTotal && (cursorId < total || following == 0);
    ensures result == (cursorId == total ? rowTotal + 1 : following == 0 ? -cursorId - 1 : following)
        && (result > 0 ? result <= rowTotal + 1 : -result > cursorId && -result <= total);
}
proc bodyStop implements BodyStop {
    [following] if (following > 0) { [following] return following; }
    [cursorId,total] if (cursorId < total) { [cursorId] return -(cursorId + 1); }
    [rowTotal] return rowTotal + 1;
}

// Statements are numbered in source order. A backwards pass encodes
// each proof-only run as -1-next, with -1 denoting the end of a block.
// Live statements start at zero. Binding will supply their continuation.
intent MarkStatement(flowLink[1]: -16384..16383, here: 1..16383, following: 0..16383,
                     hint: -16384..0, kind: 1..65535, assertion: 1..65535,
                     sealKind: 1..65535, releaseKind: 1..65535) -> 0..0 {
    uses [];
    requires flowLink[0] == 0 && (following == 0 ? hint == 0 : following > here) &&
        (hint >= -1 || (-1 - hint > following && -1 - hint > here));
    updates flowLink[0] = kind == assertion || kind == sealKind || kind == releaseKind ?
        (hint < 0 ? hint : -1 - following) : 0;
    ensures result == 0;
}
proc markStatement implements MarkStatement {
    [kind,assertion,sealKind,releaseKind] var ghost = kind == assertion || kind == sealKind || kind == releaseKind ? 1 : 0;
    [hint,following] var skip = hint == 0 ? -1 - following : hint;
    [skip,here] assert skip == -1 || -1 - skip > here;
    [flowLink,ghost,skip] flowLink[0] = ghost == 0 ? 0 : skip;
    [] return 0;
}

// The interpreter, C emitter and incremental key use exactly the same
// first executable statement. A nonnegative continuation never skips it.
intent Executable(here: 0..16383, flowLink: -16384..16383) -> 0..16383 {
    uses [];
    requires here != 0 || flowLink == 0;
    ensures result == (flowLink < 0 ? -1 - flowLink : here);
}
fn executable implements Executable {
    return [flowLink,here] = flowLink >= 0 ? here : -flowLink - 1;
}

// Bind the normal exit of a statement. A loop body returns to its own
// header, but the false exit follows the next statement in the block.
intent PlanFlow(flowLink[1]: -16384..16383, here: 1..16383, next: 0..16383,
                tail: 0..16383, isLoop: 0..1) -> 0..16383 {
    uses [];
    requires flowLink[0] <= 0 && (next == 0 || next > here) && (isLoop == 0 || flowLink[0] == 0);
    updates flowLink[0] = flowLink[0] < 0 ? flowLink[0] : next == 0 ? tail : next;
    ensures result == (isLoop == 1 ? here : next == 0 ? tail : next);
}
proc planFlow implements PlanFlow {
    [next,tail] var continuation = next > 0 ? next : tail;
    [flowLink,continuation] flowLink[0] = flowLink[0] < 0 ? flowLink[0] : continuation;
    [isLoop,here,continuation] return isLoop == 1 ? here : continuation;
}

// A call either starts at a real statement or at the first scheduled
// expression of a dataflow function. Index zero is the latter's cursor.
intent InitBody(cursorCell[1]: 0..16383, block: 0..16383, head: 0..16383,
                statementRoot: 0..65535, dataRoot: 0..65535) -> 1..65535 {
    uses [];
    requires block == 0 ? head == 0 && dataRoot > 0 : head >= block && statementRoot > 0;
    updates cursorCell[0] = head;
    ensures result == (block == 0 ? dataRoot : statementRoot);
}
proc initBody implements InitBody {
    [cursorCell,head] cursorCell[0] = head;
    [head,dataRoot,statementRoot] return head == 0 ? dataRoot : statementRoot;
}

// Node positions start at zero. The cursor records how many results are
// already stored, so only a non-final step can name the next position.
// Only that row needs an owner check. Unused rows are unconstrained so
// the raw call boundary does not rescan all 32 entries at every step.
intent PublishPure<i64>(cursorCell[1]: 0..32,
    resultCell[1]: -9223372036854775808..9223372036854775807,
    value: -9223372036854775808..9223372036854775807, nodes: 1..32,
    orderedRows[32]: -9223372036854775808..9223372036854775807,
    functionId: 1..1024) -> 0..32799 {
    uses [];
    requires cursorCell[0] < nodes && (cursorCell[0] + 1 == nodes ||
        orderedRows[cursorCell[0]+1] >= functionId*32 && orderedRows[cursorCell[0]+1] < functionId*32+nodes);
    updates resultCell[0] = value;
    updates cursorCell[0] = cursorCell[0] + 1;
    ensures result == (cursorCell[0] + 1 == nodes ? 0 : orderedRows[cursorCell[0]+1]) &&
        (cursorCell[0] + 1 == nodes || result >= functionId*32 && result < functionId*32+nodes);
}
proc publishPure implements PublishPure {
    [resultCell,value] resultCell[0] = value;
    [cursorCell] cursorCell[0] = cursorCell[0] + 1;
    [cursorCell,nodes,orderedRows] return cursorCell[0] < nodes ? orderedRows[cursorCell[0]] : 0;
}

// The prefix before an input gives its starting position. Taking the
// entire prefix gives argc. Native main skips argv[0], while run also
// skips the command, source and entry name.
intent EntryOffset(header: 1..4, params: 0..8, widths[8]: 0..1024) -> 1..8196 {
    uses [InputWidth];
    requires header == 1 || header == 4;
    ensures result == header +
        (params <= 0 ? 0 : widths[0] + (1024 - widths[0]) / 1024) +
        (params <= 1 ? 0 : widths[1] + (1024 - widths[1]) / 1024) +
        (params <= 2 ? 0 : widths[2] + (1024 - widths[2]) / 1024) +
        (params <= 3 ? 0 : widths[3] + (1024 - widths[3]) / 1024) +
        (params <= 4 ? 0 : widths[4] + (1024 - widths[4]) / 1024) +
        (params <= 5 ? 0 : widths[5] + (1024 - widths[5]) / 1024) +
        (params <= 6 ? 0 : widths[6] + (1024 - widths[6]) / 1024) +
        (params <= 7 ? 0 : widths[7] + (1024 - widths[7]) / 1024);
}
fn entryOffset implements EntryOffset {
    return [header,params,widths,inputWidth] = header +
        (params <= 0 ? 0 : inputWidth(widths[0])) +
        (params <= 1 ? 0 : inputWidth(widths[1])) +
        (params <= 2 ? 0 : inputWidth(widths[2])) +
        (params <= 3 ? 0 : inputWidth(widths[3])) +
        (params <= 4 ? 0 : inputWidth(widths[4])) +
        (params <= 5 ? 0 : inputWidth(widths[5])) +
        (params <= 6 ? 0 : inputWidth(widths[6])) +
        (params <= 7 ? 0 : inputWidth(widths[7]));
}

// Only aligned frames may index the scalar store. Arguments occupy a
// prefix, while dataflow nodes follow that prefix in declaration order.
intent FrameSlot(baseFrame: 0..65472, position: 0..63) -> 0..65535 {
    uses [];
    requires baseFrame % 64 == 0;
    ensures result == baseFrame + position && result >= baseFrame && result < baseFrame + 64;
}
fn frameSlot implements FrameSlot {
    return [baseFrame,position] = baseFrame + position;
}

// The entry frame already holds the decoded inputs. A nested call takes
// its value from a completed operand. Array inputs carry a checked base.
intent FrameArgument<i64>(cell[1]: -9223372036854775808..9223372036854775807, baseFrame: 0..65472,
        passed: -9223372036854775808..9223372036854775807, width: 0..1024,
        minValue: -9223372036854775808..9223372036854775807, maxValue: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    requires baseFrame % 64 == 0 && minValue <= maxValue;
    updates cell[0] = baseFrame == 0 ? cell[0] : passed;
    ensures result == (width > 0 ? 1 : baseFrame == 0 ?
        (minValue <= cell[0] && cell[0] <= maxValue ? 1 : 0) : (minValue <= passed && passed <= maxValue ? 1 : 0));
}
proc frameArgument implements FrameArgument {
    [cell,baseFrame,passed] cell[0] = baseFrame != 0 ? passed : cell[0];
    [width] if (width != 0) { [] return 1; }
    [cell,minValue,maxValue] return cell[0] < minValue || cell[0] > maxValue ? 0 : 1;
}

intent ArgumentSlot(baseFrame: 0..65472, position: 0..7) -> 0..65479 {
    uses [FrameSlot];
    requires baseFrame % 64 == 0;
    ensures result == baseFrame + position && result < baseFrame + 8;
}
fn argumentSlot implements ArgumentSlot {
    return [frameSlot,baseFrame,position] = frameSlot(baseFrame,position);
}

intent DataSlot(baseFrame: 0..65472, params: 0..8, functionId: 1..1024, rowId: 32..32799,
                nodes: 1..32) -> 0..65511 {
    uses [FrameSlot];
    requires baseFrame % 64 == 0 && rowId >= functionId * 32 && rowId < functionId * 32 + nodes;
    ensures result == baseFrame + params + rowId - functionId * 32 &&
        result >= baseFrame + params && result < baseFrame + params + nodes;
}
proc dataSlot implements DataSlot {
    [rowId,functionId] var relative: 0..31 = rowId - functionId * 32;
    [frameSlot,baseFrame,params,relative] return frameSlot(baseFrame,params + relative);
}

// Each expression owns at most eight child positions. Edge zero denotes
// a root. All other edges encode a nonzero parent and a zero-based slot.
intent ChildEdge(parentNode: 1..65535, position: 0..7) -> 8..524287 {
    uses [];
    ensures result == parentNode * 8 + position;
}
fn childEdge implements ChildEdge {
    return [parentNode,position] = parentNode * 8 + position;
}

// Mark direct, byte and span reads of result. The tag must also
// depend on the operator: a numeric or text literal can have the
// same payload without reading the postcondition's result.
intent MarkResult<i64>(kind: 1..65535, payload: -9223372036854775808..9223372036854775807,
                       identifier: 1..65535, indexTag: 1..65535, spanTag: 1..65535,
                       resultName: 1..65535) -> -65535..65535 {
    uses [];
    ensures result == ((kind == identifier || kind == indexTag || kind == spanTag) &&
                       payload == resultName ? -kind : kind) &&
            (result < 0 ? -result : result) == kind;
}
fn markResult implements MarkResult {
    let reads [kind,identifier,indexTag,spanTag] = kind == identifier || kind == indexTag || kind == spanTag ? 1 : 0;
    return [reads,payload,resultName,kind] = payload == resultName && reads == 1 ? -kind : kind;
}
intent Mentions(level: -64..64) -> 0..1 {
    uses [];
    requires level != 0;
    ensures result == (level < 0 ? 1 : 0);
}
fn mentions implements Mentions {
    return [level] = level > 0 ? 0 : 1;
}

// Allocate after parsing the operands. Source text and imported graphs
// share the same tables, including the full signed range of a literal.
intent NewExpression<i64>(total[1]: 0..65535, kindCell[1]: 0..65535,
    valueCell[1]: -9223372036854775808..9223372036854775807,
    sourceCell[1]: 0..129048577, levelCell[1]: -64..64,
    tag: -65535..65535, payload: -9223372036854775808..9223372036854775807,
    position: 1..129048577) -> 1..65535 {
    uses [];
    requires tag != 0 && total[0] < 65535 && kindCell[0] == 0 && valueCell[0] == 0 &&
        sourceCell[0] == 0 && levelCell[0] == 0;
    updates total[0] = total[0] + 1;
    updates kindCell[0] = tag < 0 ? -tag : tag;
    updates valueCell[0] = payload;
    updates sourceCell[0] = position;
    updates levelCell[0] = tag < 0 ? -1 : 1;
    ensures result == total[0] + 1;
}
proc newExpression implements NewExpression {
    [kindCell,tag] kindCell[0] = tag < 0 ? -tag : tag;
    [valueCell,payload] valueCell[0] = payload;
    [sourceCell,position] sourceCell[0] = position;
    [levelCell,tag] levelCell[0] = tag < 0 ? -1 : 1;
    [total] total[0] = total[0] + 1;
    [total] return total[0];
}

// Only the newest node can gain operands. Each operand is already
// complete and strictly older. Magnitude is tree height. A negative
// sign records result anywhere in the parent or the new operand.
intent AttachOperand(sizeCell[1]: 0..8, levelCell[1]: -64..64, edgeCell[1]: 0..65535,
    parentNode: 1..65535, lastNode: 1..65535, operand: 1..65535,
    subHeight: -64..64, offset: 8..524287) -> 0..65535 {
    uses [];
    requires levelCell[0] != 0 && subHeight != 0 && parentNode == lastNode && operand < parentNode && sizeCell[0] < 8 &&
        offset == parentNode * 8 + sizeCell[0] && edgeCell[0] == 0;
    updates edgeCell[0] = subHeight == -64 || subHeight == 64 ? edgeCell[0] : operand;
    updates levelCell[0] = subHeight == -64 || subHeight == 64 ? levelCell[0] : levelCell[0] < 0 ?
        (subHeight < 0 ? (levelCell[0] < subHeight ? levelCell[0] : subHeight - 1) :
                         (levelCell[0] < -subHeight ? levelCell[0] : -subHeight - 1)) :
        (subHeight < 0 ? (-levelCell[0] < subHeight ? -levelCell[0] : subHeight - 1) :
                         (levelCell[0] > subHeight ? levelCell[0] : subHeight + 1));
    updates sizeCell[0] = subHeight == -64 || subHeight == 64 ? sizeCell[0] : sizeCell[0] + 1;
    ensures result == (subHeight == -64 || subHeight == 64 ? 0 : parentNode) && (result == 0 || operand < result);
}
proc attachOperand implements AttachOperand {
    [subHeight] if (subHeight == -64 || subHeight == 64) {
        [edgeCell] edgeCell[0] = edgeCell[0];
        [levelCell] levelCell[0] = levelCell[0];
        [sizeCell] sizeCell[0] = sizeCell[0];
        [] return 0;
    }
    [edgeCell,operand] edgeCell[0] = operand;
    [levelCell] var level = levelCell[0] < 0 ? -levelCell[0] : levelCell[0];
    [subHeight] var depth = subHeight < 0 ? -subHeight : subHeight;
    [level,depth] var nextLevel = depth >= level ? depth + 1 : level;
    [levelCell,subHeight,nextLevel] levelCell[0] = levelCell[0] < 0 || subHeight < 0 ? -nextLevel : nextLevel;
    [sizeCell] sizeCell[0] = sizeCell[0] + 1;
    [parentNode] return parentNode;
}

// Compare only bound expressions within one frame and snapshot. Calls
// are excluded by the walker. Match every field, including both slots
// and the complete signed literal, before inspecting ordered operands.
intent SameNode<i64>(kindA: 1..65535, kindB: 1..65535,
    valueA: -9223372036854775808..9223372036854775807,
    valueB: -9223372036854775808..9223372036854775807,
    slotA: 0..63, slotB: 0..63, arityA: 0..8, arityB: 0..8) -> 0..1 {
    uses [];
    ensures result == (kindA == kindB && valueA == valueB && slotA == slotB && arityA == arityB ? 1 : 0);
}
fn sameNode implements SameNode {
    return [kindA,kindB,arityA,arityB,slotA,slotB,valueA,valueB] =
        kindA != kindB || arityA != arityB || slotA != slotB || valueA != valueB ? 0 : 1;
}

// Consume one row. A negative result rejects the comparison, zero
// means the scan is complete unless an operand extends it.
intent MatchOperands(a: 1..65535, b: 1..65535, remaining: 1..65535,
                     width: 0..8, equal: 0..1, invoked: 0..1) -> -1..65534 {
    uses [];
    ensures result == (equal == 0 || invoked == 1 || width > 3 || remaining > a || remaining > b ?
        -1 : remaining - 1) && result < a && result < b;
}
proc matchOperands implements MatchOperands {
    [invoked,equal,width] if (invoked == 1 || equal == 0 || width > 3) { [] return -1; }
    [remaining,a,b] if (remaining > a || remaining > b) { [] return -1; }
    [remaining] return remaining - 1;
}

// An active edge extends both scans by the same positive distance.
// Since 0 < a - x < b, equality with b - y also implies 0 < y < b.
// Unused slots preserve a valid count. A mismatch cannot be undone.
intent ExtendMatch(a: 1..65535, b: 1..65535, x: 0..65535, y: 0..65535,
                   width: 0..8, position: 0..2, covered: -1..65534) -> -1..65534 {
    uses [];
    ensures result == (covered < 0 || covered >= a || covered >= b ? -1 :
        position >= width ? covered :
        x > 0 && x < a && a - x < b && a - x == b - y ?
        (a - x > covered ? a - x : covered) : -1) &&
        result < a && result < b;
}
proc extendMatch implements ExtendMatch {
    [covered,a,b] if (covered < 0 || covered >= a || covered >= b) { [] return -1; }
    [position,width] if (position >= width) { [covered] return covered; }
    [x,a,b] if (x == 0 || x >= a || a - x >= b) { [] return -1; }
    [a,x,b,y] if (a - x != b - y) { [] return -1; }
    [a,x,covered] return a - x > covered ? a - x : covered;
}

// Variadic nodes keep eight slots per enclosing operator until their
// closing delimiter. Parentheses alone do not consume an operator level.
intent PendingSlot(level: 0..63, position: 0..7) -> 0..511 {
    uses [];
    ensures result / 8 == level && result % 8 == position && result == level * 8 + position;
}
fn pendingSlot implements PendingSlot {
    return [level,position] = 8 * level + position;
}
intent SaveOperand(cell[1]: 0..65535, position: 0..7,
                   operand: 1..65535, latest: 1..65535) -> 1..8 {
    uses [];
    requires cell[0] == 0 && operand == latest;
    updates cell[0] = operand;
    ensures result == position + 1;
}
proc saveOperand implements SaveOperand {
    [cell,operand] cell[0] = operand;
    [position] return position + 1;
}
intent TakeOperand(cell[1]: 0..65535, parentNode: 1..65535) -> 1..65534 {
    uses [];
    requires cell[0] > 0 && cell[0] < parentNode;
    updates cell[0] = 0;
    ensures result == cell[0] && result < parentNode;
}
proc takeOperand implements TakeOperand {
    [cell] var saved: 1..65534 = cell[0];
    [cell] cell[0] = 0;
    [saved] return saved;
}

// A pending expression cannot be entered a second time. Completing a
// child releases its edge. A root never needs an edge to return through.
// Rejecting a fresh node consumes no steps and leaves no pending edge.
intent EnterNode(edgeSlot[1]: 0..524287, nodeId: 1..65535, linkId: 0..524287, meter[1]: 0..1000000) -> 0..65535 {
    uses [ChargeSteps];
    requires edgeSlot[0] == 0 && (linkId == 0 || linkId >= 8 && linkId / 8 != nodeId);
    updates edgeSlot[0] = meter[0] < 1000000 ? linkId : 0;
    updates meter[0] = meter[0] < 1000000 ? meter[0]+1 : meter[0];
    ensures result == (meter[0] == 1000000 ? 0 : nodeId);
}
proc enterNode implements EnterNode {
    [chargeSteps,meter] var accepted = chargeSteps(meter,1);
    [edgeSlot,linkId,accepted] edgeSlot[0] = accepted == 1 ? linkId : 0;
    [accepted,nodeId] return accepted == 1 ? nodeId : 0;
}

intent ResumePosition(linkId: 8..524287) -> 1..8 {
    uses [];
    ensures result == linkId % 8 + 1;
}
fn resumePosition implements ResumePosition {
    return [linkId] = linkId % 8 + 1;
}

intent ResumeNode(edgeSlot[1]: 0..524287) -> 1..65535 {
    uses [];
    requires edgeSlot[0] >= 8;
    updates edgeSlot[0] = 0;
    ensures result == edgeSlot[0] / 8;
}
proc resumeNode implements ResumeNode {
    [edgeSlot] var parentNode: 1..65535 = edgeSlot[0] / 8;
    [edgeSlot] edgeSlot[0] = 0;
    [parentNode] return parentNode;
}

// The call graph is acyclic. A callee's two continuation cells are
// vacant on entry, and hold its caller and call expression until return.
intent EnterCall(parentSlot[1]: 0..1024, pointSlot[1]: 0..65535,
                 caller: 1..1024, callee: 1..1024, nodeId: 1..65535) -> 1..1024 {
    uses [];
    requires caller != callee && parentSlot[0] == 0 && pointSlot[0] == 0;
    updates parentSlot[0] = caller;
    updates pointSlot[0] = nodeId;
    ensures result == callee;
}
proc enterCall implements EnterCall {
    [parentSlot,caller] parentSlot[0] = caller;
    [pointSlot,nodeId] pointSlot[0] = nodeId;
    [callee] return callee;
}

// Pop a non-root frame only after the interpreter saved both links.
// The return value may use the entire signed range of a Codelang value.
intent LeaveCall<i64>(parentSlot[1]: 0..1024, pointSlot[1]: 0..65535,
    valueSlot[1]: -9223372036854775808..9223372036854775807,
    completed: -9223372036854775808..9223372036854775807, activeFrame: 64..65472) -> 0..65408 {
    uses [];
    requires parentSlot[0] > 0 && pointSlot[0] > 0 && activeFrame % 64 == 0;
    updates parentSlot[0] = 0;
    updates pointSlot[0] = 0;
    updates valueSlot[0] = completed;
    ensures result == activeFrame - 64;
}
proc leaveCall implements LeaveCall {
    [valueSlot,completed] valueSlot[0] = completed;
    [pointSlot] pointSlot[0] = 0;
    [parentSlot] parentSlot[0] = 0;
    [activeFrame] return activeFrame - 64;
}

// The first eight slots hold the input arguments. A static declaration
// uses its capacity, even if an unrelated scalar occupies the same slot.
intent LogicalWidth<i64>(arguments[8]: -9223372036854775808..9223372036854775807,
                   position: 0..7, dynamic: 0..1, capacityLimit: 1..1024) -> 0..1024 {
    uses [];
    requires dynamic == 0 || (arguments[position] >= 0 && arguments[position] <= capacityLimit);
    ensures result == (dynamic == 0 ? capacityLimit : arguments[position]);
}
proc logicalWidth implements LogicalWidth {
    [dynamic] if (dynamic == 1) { [arguments,position] return arguments[position]; }
    [capacityLimit] return capacityLimit;
}
