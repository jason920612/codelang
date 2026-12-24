// A zero width denotes a scalar. On 0..1024 the quotient is one only
// at zero. The executable body needs neither a division nor a loop.
intent InputWidth(width: 0..1024) -> 1..1024 {
    uses [];
    ensures result == width + (1024 - width) / 1024;
}
fn inputWidth implements InputWidth {
    return [width] = width == 0 ? 1 : width;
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
intent FrameSlot(baseFrame: 0..32704, position: 0..63) -> 0..32767 {
    uses [];
    requires baseFrame % 64 == 0;
    ensures result == baseFrame + position && result >= baseFrame && result < baseFrame + 64;
}
fn frameSlot implements FrameSlot {
    return [baseFrame,position] = baseFrame + position;
}

intent ArgumentSlot(baseFrame: 0..32704, position: 0..7) -> 0..32711 {
    uses [FrameSlot];
    requires baseFrame % 64 == 0;
    ensures result == baseFrame + position && result < baseFrame + 8;
}
fn argumentSlot implements ArgumentSlot {
    return [frameSlot,baseFrame,position] = frameSlot(baseFrame,position);
}

intent DataSlot(baseFrame: 0..32704, params: 0..8, functionId: 1..512, rowId: 32..16415,
                nodes: 1..32) -> 0..32743 {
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

// Allocate after parsing the operands. Source text and imported graphs
// share the same tables, including the full signed range of a literal.
intent NewExpression<i64>(total[1]: 0..65535, kindCell[1]: 0..65535,
    valueCell[1]: -9223372036854775808..9223372036854775807,
    sourceCell[1]: 0..129048577, levelCell[1]: 0..64,
    tag: 1..65535, payload: -9223372036854775808..9223372036854775807,
    position: 1..129048577) -> 1..65535 {
    uses [];
    requires total[0] < 65535 && kindCell[0] == 0 && valueCell[0] == 0 &&
        sourceCell[0] == 0 && levelCell[0] == 0;
    updates total[0] = total[0] + 1;
    updates kindCell[0] = tag;
    updates valueCell[0] = payload;
    updates sourceCell[0] = position;
    updates levelCell[0] = 1;
    ensures result == total[0] + 1;
}
proc newExpression implements NewExpression {
    [kindCell,tag] kindCell[0] = tag;
    [valueCell,payload] valueCell[0] = payload;
    [sourceCell,position] sourceCell[0] = position;
    [levelCell] levelCell[0] = 1;
    [total] total[0] = total[0] + 1;
    [total] return total[0];
}

// Only the newest node can gain operands. Each operand is already
// complete and strictly older. Following any edge decreases its ID.
intent AttachOperand(sizeCell[1]: 0..8, levelCell[1]: 1..64, edgeCell[1]: 0..65535,
    parentNode: 1..65535, lastNode: 1..65535, operand: 1..65535,
    subHeight: 1..63, offset: 8..524287) -> 1..65535 {
    uses [];
    requires parentNode == lastNode && operand < parentNode && sizeCell[0] < 8 &&
        offset == parentNode * 8 + sizeCell[0] && edgeCell[0] == 0;
    updates edgeCell[0] = operand;
    updates levelCell[0] = levelCell[0] > subHeight ? levelCell[0] : subHeight + 1;
    updates sizeCell[0] = sizeCell[0] + 1;
    ensures result == parentNode && operand < result;
}
proc attachOperand implements AttachOperand {
    [edgeCell,operand] edgeCell[0] = operand;
    [levelCell,subHeight] levelCell[0] = subHeight >= levelCell[0] ? subHeight + 1 : levelCell[0];
    [sizeCell] sizeCell[0] = sizeCell[0] + 1;
    [parentNode] return parentNode;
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
intent EnterNode(edgeSlot[1]: 0..524287, nodeId: 1..65535, linkId: 0..524287) -> 1..65535 {
    uses [];
    requires edgeSlot[0] == 0 && (linkId == 0 || linkId >= 8 && linkId / 8 != nodeId);
    updates edgeSlot[0] = linkId;
    ensures result == nodeId;
}
proc enterNode implements EnterNode {
    [edgeSlot,linkId] edgeSlot[0] = linkId;
    [nodeId] return nodeId;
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
intent EnterCall(parentSlot[1]: 0..512, pointSlot[1]: 0..65535,
                 caller: 1..512, callee: 1..512, nodeId: 1..65535) -> 1..512 {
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
intent LeaveCall<i64>(parentSlot[1]: 0..512, pointSlot[1]: 0..65535,
    valueSlot[1]: -9223372036854775808..9223372036854775807,
    completed: -9223372036854775808..9223372036854775807, activeFrame: 64..32704) -> 0..32640 {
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
