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
intent ChildEdge(parentNode: 1..32767, position: 0..7) -> 8..262143 {
    uses [];
    ensures result == parentNode * 8 + position;
}
fn childEdge implements ChildEdge {
    return [parentNode,position] = parentNode * 8 + position;
}

// A pending expression cannot be entered a second time. Completing a
// child releases its edge. A root never needs an edge to return through.
intent EnterNode(edgeSlot[1]: 0..262143, nodeId: 1..32767, linkId: 0..262143) -> 1..32767 {
    uses [];
    requires edgeSlot[0] == 0 && (linkId == 0 || linkId >= 8 && linkId / 8 != nodeId);
    updates edgeSlot[0] = linkId;
    ensures result == nodeId;
}
proc enterNode implements EnterNode {
    [edgeSlot,linkId] edgeSlot[0] = linkId;
    [nodeId] return nodeId;
}

intent ResumePosition(linkId: 8..262143) -> 1..8 {
    uses [];
    ensures result == linkId % 8 + 1;
}
fn resumePosition implements ResumePosition {
    return [linkId] = linkId % 8 + 1;
}

intent ResumeNode(edgeSlot[1]: 0..262143) -> 1..32767 {
    uses [];
    requires edgeSlot[0] >= 8;
    updates edgeSlot[0] = 0;
    ensures result == edgeSlot[0] / 8;
}
proc resumeNode implements ResumeNode {
    [edgeSlot] var parentNode: 1..32767 = edgeSlot[0] / 8;
    [edgeSlot] edgeSlot[0] = 0;
    [parentNode] return parentNode;
}

// The call graph is acyclic. A callee's two continuation cells are
// vacant on entry, and hold its caller and call expression until return.
intent EnterCall(parentSlot[1]: 0..512, pointSlot[1]: 0..32767,
                 caller: 1..512, callee: 1..512, nodeId: 1..32767) -> 1..512 {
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
intent LeaveCall<i64>(parentSlot[1]: 0..512, pointSlot[1]: 0..32767,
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
