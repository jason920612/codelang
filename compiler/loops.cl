// A string rank carries length and identity, never byte order.
// Return -1 to evaluate an ordered string guard through the ordinary
// symbolic expression. Zero means the comparison shortcut is inapplicable.
intent LoopPredicate(kind: string, orderedText: 0..1) -> -1..6 @Predicate {
    uses [];
    ensures result == (kind == "==" ? 2 : kind == "!=" ? 5 :
        kind == "<" ? (orderedText == 1 ? -1 : 1) : kind == "<=" ? (orderedText == 1 ? -1 : 3) :
        kind == ">" ? (orderedText == 1 ? -1 : 4) : kind == ">=" ? (orderedText == 1 ? -1 : 6) : 0);
}
proc loopPredicate implements LoopPredicate {
    [kind] if (kind == "==") { [] return 2; }
    [kind] if (kind == "!=") { [] return 5; }
    [kind] if (kind != "<" && kind != "<=" && kind != ">" && kind != ">=") { [] return 0; }
    [orderedText] if (orderedText == 1) { [] return -1; }
    [kind] return kind == "<" ? 1 : kind == "<=" ? 3 : kind == ">" ? 4 : 6;
}

// A compound operand can introduce its own branches. Only a number
// or a bound name on both sides is eligible for the interval shortcut.
intent LoopOperands(left: string, right: string) -> 0..1 {
    uses [];
    ensures result == ((left == "num" || left == "id") && (right == "num" || right == "id") ? 1 : 0);
}
fn loopOperands implements LoopOperands {
    return [left,right] = left != "num" && left != "id" || right != "num" && right != "id" ? 0 : 1;
}

// A normal loop uses induction. A returning body cannot reach a
// back edge. If a borrowed output can change on a back edge we
// must enumerate the steps and check each declared write instead.
intent LoopPlan(before: 0..131071, afterBody: 0..131071, exits: 0..1) -> 0..2 {
    uses [];
    requires before <= afterBody;
    ensures result == (exits == 1 ? 1 : before == afterBody ? 0 : 2);
}
proc loopPlan implements LoopPlan {
    [exits] if (exits == 1) { [] return 1; }
    [afterBody,before] return afterBody > before ? 2 : 0;
}

// 0 exits, 1 proves a single induction or return step, 2 repeats.
// Remaining counts guard checks, including the final one at the limit.
// That last check can prove an exit but cannot authorize another body.
intent LoopTurn(mode: 0..2, remaining: 1..17, condition: 0..1) -> -1..2 {
    uses [];
    ensures result == (condition == 0 ? 0 : mode != 2 ? 1 : remaining == 1 ? -1 : 2);
}
proc loopTurn implements LoopTurn {
    [condition] if (condition == 0) { [] return 0; }
    [mode] if (mode < 2) { [] return 1; }
    [remaining] return remaining > 1 ? 2 : -1;
}

// For any successful call the index satisfies both the argument range
// and the parameter declaration. Compare before clipping to the domain
// of offsets, even when one endpoint is the minimum signed integer.
intent WriteBound<i64>(actual: -9223372036854775808..9223372036854775807,
    formal: -9223372036854775808..9223372036854775807, known: 0..1,
    declared: 0..1, upperSide: 0..1) -> -1..1048575 {
    uses [LiteralOffset];
    ensures result == (known == 1 && (declared == 0 ||
        (upperSide == 0 ? actual >= formal : actual <= formal)) ?
        (actual >= 0 && actual < 1048576 ? actual : -1) :
        (declared == 1 && formal >= 0 && formal < 1048576 ? formal : -1));
}
proc writeBound implements WriteBound {
    [declared,known,upperSide,formal,actual] if (declared == 1 &&
        (known == 0 || (upperSide == 0 ? formal > actual : formal < actual))) {
        [literalOffset,formal] return literalOffset(1,formal);
    }
    [literalOffset,known,actual] return literalOffset(known,actual);
}

// A nonzero region packs its first and past-the-end indices. A
// relative region that is unknown or too wide covers the entire view.
// If the base itself is unknown, zero hides the whole owner instead.
intent ProjectWrite(startLow: -1..1048575, startHigh: -1..1048575,
    width: 1..1024, firstIndex: 0..1023, pastIndex: 0..1024) -> 0..33522688 {
    uses [];
    ensures result == (startLow < 0 || startHigh < startLow || startHigh + width > 1024 || startLow + width > 1024 ? 0 :
        firstIndex < pastIndex && pastIndex <= width ?
            (startLow + firstIndex) * 32768 + startHigh + pastIndex :
            startLow * 32768 + startHigh + width) &&
        (result == 0 || result / 32768 < result % 32768 && result % 32768 <= 1024);
}
proc projectWrite implements ProjectWrite {
    [startLow,startHigh,width] if (startLow < 0 || startLow >= startHigh+1 || startHigh >= 1025-width || startLow >= 1025-width) { [] return 0; }
    [firstIndex,pastIndex,width] if (firstIndex >= pastIndex || firstIndex >= width || pastIndex > width) {
        [startLow,startHigh,width] return startLow * 32768 + (startHigh + width);
    }
    [startLow,firstIndex] var first: 0..1023 = startLow + firstIndex;
    // The base can move by startHigh - startLow. Add that distance
    // to the positive relative length to prove first < limit.
    [first,startHigh,startLow,pastIndex,firstIndex] var limit: 1..1024 =
        first + ((startHigh - startLow) + (pastIndex - firstIndex));
    [first,limit] return first * 32768 + limit;
}

// Region positions 0..8190 produce negative heads -1..-8191. The
// last cell is a spare for a full table. A whole-array mask cannot
// expose prior versions and leaves the history and its size unchanged.
intent MaskWrite<i64>(head[1]: -16383..131056, record[1]: 0..158313568272383,
                      used[1]: 0..8191, site: 1..8191, span: 0..33522688) -> 0..0 {
    uses [HistoryEntry];
    requires (head[0] <= -8193 || head[0] >= -used[0]) &&
        (span == 0 || span / 32768 < span % 32768 && span % 32768 <= 1024);
    updates head[0] = span == 0 || used[0] == 8191 ? -8192 - site : -1 - used[0];
    updates record[0] = span == 0 || used[0] == 8191 ? record[0] :
        (head[0] + 16384) * 1073741824 + (span / 32768) * 32768 + span % 32768;
    updates used[0] = span == 0 || used[0] == 8191 ? used[0] : used[0] + 1;
    ensures result == 0;
}
proc maskWrite implements MaskWrite {
    [span,used] var whole = span == 0 || used[0] == 8191 ? 1 : 0;
    [record,whole,historyEntry,head,span] record[0] = whole == 1 ?
        record[0] : historyEntry(head[0],span / 32768,span % 32768);
    [head,whole,site,used] head[0] = whole == 1 ? -8192 - site : -1 - used[0];
    [used,whole] used[0] = whole == 1 ? used[0] : used[0] + 1;
    [] return 0;
}

// The old value survives only when every possible read lies outside
// the half-open write region. Adjacent cells do not overlap.
intent OutsideRegion(left: 0..1023, right: 0..1023, start: 0..1023, limit: 1..1024) -> 0..1 {
    uses [];
    requires left <= right && start < limit;
    ensures result == (left < limit && right >= start ? 0 : 1);
}
fn outsideRegion implements OutsideRegion {
    return [left,right,start,limit] = right < start || left >= limit ? 1 : 0;
}

