// A pending expression cannot be entered a second time. Completing a
// child releases its edge. A root never needs an edge to return through.
// Rejecting a fresh node consumes no steps and leaves no pending edge.
intent EnterNode(edgeSlot[1]: 0..1048575, nodeId: 1..131071, linkId: 0..1048575, meter[1]: 0..10000000) -> 0..131071 {
    uses [ChargeSteps];
    requires edgeSlot[0] == 0 && (linkId == 0 || linkId >= 8 && linkId / 8 != nodeId);
    updates edgeSlot[0] = meter[0] < 10000000 ? linkId : 0;
    updates meter[0] = meter[0] < 10000000 ? meter[0]+1 : meter[0];
    ensures result == (meter[0] == 10000000 ? 0 : nodeId);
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
proc enterNode implements EnterNode {
    [chargeSteps,meter] var accepted = chargeSteps(meter,1);
    [edgeSlot,linkId,accepted] edgeSlot[0] = accepted == 1 ? linkId : 0;
    [accepted,nodeId] return accepted == 1 ? nodeId : 0;
}

intent ResumePosition(linkId: 8..1048575) -> 1..8 {
    uses [];
    ensures result == linkId % 8 + 1;
}
fn resumePosition implements ResumePosition {
    return [linkId] = linkId % 8 + 1;
}

intent ResumeNode(edgeSlot[1]: 0..1048575) -> 1..131071 {
    uses [];
    requires edgeSlot[0] >= 8;
    updates edgeSlot[0] = 0;
    ensures result == edgeSlot[0] / 8;
}
proc resumeNode implements ResumeNode {
    [edgeSlot] var parentNode: 1..131071 = edgeSlot[0] / 8;
    [edgeSlot] edgeSlot[0] = 0;
    [parentNode] return parentNode;
}

// The call graph is acyclic. A callee's two continuation cells are
// vacant on entry, and hold its caller and call expression until return.
intent EnterCall(parentSlot[1]: 0..1024, pointSlot[1]: 0..131071,
                 caller: 1..1024, callee: 1..1024, nodeId: 1..131071) -> 1..1024 {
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
intent LeaveCall<i64>(parentSlot[1]: 0..1024, pointSlot[1]: 0..131071,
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
