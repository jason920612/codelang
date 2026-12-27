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
intent ChildEdge(parentNode: 1..131071, position: 0..7) -> 8..1048575 {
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
intent NewExpression<i64>(total[1]: 0..131071, kindCell[1]: 0..65535,
    valueCell[1]: -9223372036854775808..9223372036854775807,
    sourceCell[1]: 0..129048577, levelCell[1]: -64..64,
    tag: -65535..65535, payload: -9223372036854775808..9223372036854775807,
    position: 1..129048577) -> 1..131071 {
    uses [];
    requires tag != 0 && total[0] < 131071 && kindCell[0] == 0 && valueCell[0] == 0 &&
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
intent AttachOperand(sizeCell[1]: 0..8, levelCell[1]: -64..64, edgeCell[1]: 0..131071,
    parentNode: 1..131071, lastNode: 1..131071, operand: 1..131071,
    subHeight: -64..64, offset: 8..1048575) -> 0..131071 {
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

// Compare bound expressions within one frame and snapshot. Calls cannot
// match by syntax alone. Only nodes with at most three operands can be
// covered by the three ordered edge checks in identical.
intent SameNode<i64>(kindA: string, kindB: string,
    valueA: -9223372036854775808..9223372036854775807,
    valueB: -9223372036854775808..9223372036854775807,
    slotA: 0..63, slotB: 0..63, arityA: 0..8, arityB: 0..8) -> 0..1 {
    uses [];
    ensures result == (kindA != "call" && arityA <= 3 &&
        kindA == kindB && valueA == valueB && slotA == slotB && arityA == arityB ? 1 : 0);
}
fn sameNode implements SameNode {
    return [kindA,kindB,arityA,arityB,slotA,slotB,valueA,valueB] =
        kindA == "call" || arityA > 3 || kindA != kindB ||
        arityA != arityB || slotA != slotB || valueA != valueB ? 0 : 1;
}

// Consume one row and keep the longest outstanding distance. A zero
// child yields a distance at least as large as one parent, so it cannot
// authorize a match. The sole synthetic binding is the contract's
// "each" cursor on the left and its loop-local declaration on the right.
// The identifier, slot and both arities must already agree in SameNode.
intent MatchOperands(a: 1..131071, b: 1..131071, remaining: 1..131071, equal: 0..1,
        span: -1..131071, targetA: -1..65535, targetB: -1..65535, eachIndex: 0..1) -> -1..131070 {
    uses [];
    ensures result == (equal == 0 || remaining > a || remaining > b ||
        span < 0 || span >= a || span >= b ||
        targetA != targetB && !(eachIndex == 1 && targetA == 0 && targetB > 0 && targetB < 16384) ?
        -1 : span >= remaining ? span : remaining - 1) && result < a && result < b;
}
proc matchOperands implements MatchOperands {
    [equal] if (equal == 0) { [] return -1; }
    [remaining,a,b] if (remaining > a || remaining > b) { [] return -1; }
    [span,a,b] if (span < 0 || span >= a || span >= b) { [] return -1; }
    [targetA,targetB,eachIndex] if (targetA != targetB &&
            !(eachIndex == 1 && targetA == 0 && targetB > 0 && targetB < 16384)) { [] return -1; }
    [span,remaining] if (span >= remaining) { [span] return span; }
    [remaining] return remaining - 1;
}

// Both readonly windows start at the first child of their parent.
// Compare every active edge at its own position. The smallest child
// index gives the longest distance, even with shared or reordered edges.
// MatchOperands checks that distance against BOTH cursors before moving.
intent ExtendMatch(a:1..131071, b:1..131071, width:0..8,
        left[3]:0..131071, right[3]:0..131071) -> -1..131071 {
    uses [];
    ensures result==(width>3 ||
        width>0 && (left[0]>=a || a-left[0]!=b-right[0]) ||
        width>1 && (left[1]>=a || a-left[1]!=b-right[1]) ||
        width>2 && (left[2]>=a || a-left[2]!=b-right[2]) ? -1 :
        width==0 ? 0 :
        width>2 && left[2]<left[1] && left[2]<left[0] ? a-left[2] :
        width>1 && left[1]<left[0] ? a-left[1] : a-left[0]);
}
fn extendMatch implements ExtendMatch {
    return [width,left,right,a,b] = (width>3 ||
        width>0 && (left[0]>=a || a-left[0]!=b-right[0]) ||
        width>1 && (left[1]>=a || a-left[1]!=b-right[1]) ||
        width>2 && (left[2]>=a || a-left[2]!=b-right[2]) ? -1 :
        width==0 ? 0 :
        width>2 && left[2]<left[1] && left[2]<left[0] ? a-left[2] :
        width>1 && left[1]<left[0] ? a-left[1] : a-left[0]);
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
intent SaveOperand(cell[1]: 0..131071, position: 0..7,
                   operand: 1..131071, latest: 1..131071) -> 1..8 {
    uses [];
    requires cell[0] == 0 && operand == latest;
    updates cell[0] = operand;
    ensures result == position + 1;
}
proc saveOperand implements SaveOperand {
    [cell,operand] cell[0] = operand;
    [position] return position + 1;
}
intent TakeOperand(cell[1]: 0..131071, parentNode: 1..131071) -> 1..131070 {
    uses [];
    requires cell[0] > 0 && cell[0] < parentNode;
    updates cell[0] = 0;
    ensures result == cell[0] && result < parentNode;
}
proc takeOperand implements TakeOperand {
    [cell] var saved: 1..131070 = cell[0];
    [cell] cell[0] = 0;
    [saved] return saved;
}
