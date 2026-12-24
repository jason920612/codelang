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
intent CellAddress(baseFrame: 0..32704, startCell: 0..1023, width: 1..1024, subscript: -2147483648..2147483647) -> -1..524287 {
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

// Access states: 1 mutable, 2 sealed, 3 released. Zero reports an illegal
// transition. Releasing is permitted from either live state.
intent ChangeAccess(prior: 1..3 @Access, sealing: 0..1) -> 0..3 @Access {
    uses [];
    ensures result == (prior == 3 ? 0 : sealing == 0 ? 3 : prior == 1 ? 2 : 0);
}
proc changeAccess implements ChangeAccess {
    [prior] if (prior == 3) { [] return 0; }
    [sealing] if (sealing == 0) { [] return 3; }
    [prior] if (prior == 2) { [] return 0; }
    [] return 2;
}

// A zero state represents a non-resource local. Ignore an exiting arm.
// The join of two different live states must fail with -1.
intent MergeAccess(a: 0..3 @Access, b: 0..3 @Access, exitsA: 0..1, exitsB: 0..1) -> -1..3 @Access {
    uses [];
    ensures result == (exitsB == 1 || a == b ? a : exitsA == 1 ? b : -1);
}
proc mergeAccess implements MergeAccess {
    [exitsB] if (exitsB == 1) { [a] return a; }
    [exitsA] if (exitsA == 1) { [b] return b; }
    [a,b] if (a != b) { [] return -1; }
    [a] return a;
}

// Frame-local storage is lexical. Sibling branches get the same base.
intent ReserveCells(prior: 0..1024 @Cells, needCells: 1..1024 @Cells) -> -1..1024 @Cells {
    uses [];
    ensures result == (prior + needCells > 1024 ? -1 : prior + needCells);
}
fn reserveCells implements ReserveCells {
    return [prior,needCells] = needCells <= 1024 - prior ? prior + needCells : -1;
}

// Zero is reserved for the root frame. A child has 64 scalar slots.
intent PushFrame(baseFrame: 0..32704) -> 0..32704 {
    uses [];
    requires baseFrame % 64 == 0;
    ensures result == (baseFrame + 64 + 63 < 32768 ? baseFrame + 64 : 0);
}
fn pushFrame implements PushFrame {
    return [baseFrame] = baseFrame <= 32640 ? baseFrame + 64 : 0;
}

// The resume slot is one past the last visited operand. For a conditional,
// visit exactly one arm. A short-circuit operator may end after operand 0.
intent NextOperand(total: 0..8, resumeAt: 0..8, selection: 0..1, firstTrue: 0..1, stop: 0..1) -> -1..7 {
    uses [];
    ensures result == (resumeAt >= total ? -1 : resumeAt == 0 ? 0 : stop == 1 ? -1 :
        selection == 1 && total == 3 ? (resumeAt == 1 ? (firstTrue == 1 ? 1 : 2) : -1) : resumeAt);
}
proc nextOperand implements NextOperand {
    [total,resumeAt] if (total <= resumeAt) { [] return -1; }
    [resumeAt] if (resumeAt == 0) { [] return 0; }
    [stop] if (stop == 1) { [] return -1; }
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

intent ChoiceRange(factKind: 0..3, first: -1..7, last: -1..7) -> 0..1 {
    uses [];
    ensures result == (first > last ? 0 : factKind == 3 ? (first == 0 && last >= 1 ? 1 : 0) :
        last > 1 || factKind == 2 && first != last ? 0 : 1);
}
proc choiceRange implements ChoiceRange {
    [factKind] if (factKind == 3) { [first,last] return first == 0 && last > 0 ? 1 : 0; }
    [first,last] if (first > last || last >= 2) { [] return 0; }
    [factKind,first,last] return factKind != 2 || first == last ? 1 : 0;
}

intent SameChoice(savedNode: 1..65535, nextNode: 1..65535, savedKind: 0..3, nextKind: 0..3,
                  savedLo: -1..7, nextLo: -1..7, savedHi: -1..7, nextHi: -1..7) -> 0..1 {
    uses [];
    ensures result == (savedNode == nextNode && savedKind == nextKind &&
        savedLo == nextLo && savedHi == nextHi ? 1 : 0);
}
proc sameChoice implements SameChoice {
    [savedNode,nextNode] if (savedNode != nextNode) { [] return 0; }
    [savedKind,nextKind] if (savedKind != nextKind) { [] return 0; }
    [savedLo,nextLo,savedHi,nextHi] return savedLo != nextLo || savedHi != nextHi ? 0 : 1;
}

// Advance one sign or argument. Sentinel 8 means no further choice here.
intent NextDirection(factKind: 0..3, previous: -1..7, ceiling: -1..7) -> -1..8 {
    uses [];
    requires previous <= ceiling;
    ensures result == (factKind == 2 || previous == ceiling ? 8 : previous + 1);
}
fn nextDirection implements NextDirection {
    return [factKind,previous,ceiling] = factKind != 2 && previous < ceiling ? previous + 1 : 8;
}

// A writable loan must be named by the caller's own update contract.
// A loop may mutate local storage, but may not repeat an external write.
// Return 1 for permission, 0 for read-only, and -1 for a loop violation.
intent WriteAccess(borrowed: 0..1, named: 0..1, stateCode: 0..3, inLoop: 0..1) -> -1..1 {
    uses [];
    ensures result == (borrowed == 0 ? (stateCode == 1 ? 1 : 0) :
                       named == 0 ? 0 : inLoop == 1 ? -1 : 1);
}
proc writeAccess implements WriteAccess {
    [borrowed] if (borrowed == 0) { [stateCode] return stateCode != 1 ? 0 : 1; }
    [named] if (named == 0) { [] return 0; }
    [inLoop] return inLoop == 0 ? 1 : -1;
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

// A path owns 32 choice slots, with zero reserved. Only the requested
// slot may change. Fixed or exhausted slots stay at their previous value.
intent StepChoice(choices[33]: -1..7, position: 1..32, factKind: 0..3, first: -1..7, ceiling: -1..7) -> 0..1 {
    uses [NextDirection];
    requires first <= choices[position] && choices[position] <= ceiling &&
        (factKind != 2 || first == ceiling);
    updates choices[position] = (factKind != 2 && choices[position] < ceiling ?
        choices[position] + 1 : choices[position]);
    ensures result == (factKind == 2 || choices[position] == ceiling ? 0 : 1);
}
proc stepChoice implements StepChoice {
    [choices,position] var previous: -1..7 = choices[position];
    [nextDirection,factKind,previous,ceiling] var next: -1..8 = nextDirection(factKind,previous,ceiling);
    [next] if (next == 8) {
        [choices,position,previous] choices[position] = previous;
        [] return 0;
    }
    [choices,position,next] choices[position] = next;
    [] return 1;
}

// Each 1024-cell region belongs to a single call frame or to the
// external argument block. No view may straddle two such regions.
intent ViewAddress(viewBase: 0..525311, width: 1..1024, subscript: -2147483648..2147483647) -> -1..525311 {
    uses [];
    ensures result == (viewBase + width <= 525312 && viewBase % 1024 + width <= 1024 &&
        subscript >= 0 && subscript < width ? viewBase + subscript : -1);
}
proc viewAddress implements ViewAddress {
    [viewBase,width] if (viewBase + width > 525312) { [] return -1; }
    [viewBase,width] if (viewBase % 1024 + width > 1024) { [] return -1; }
    [subscript,width] if (subscript < 0 || width <= subscript) { [] return -1; }
    [viewBase,subscript] var absolute: 0..525311 = viewBase + subscript;
    [absolute,viewBase,width] assert absolute >= viewBase && absolute < viewBase + width;
    [absolute] return absolute;
}

// A proof choice and its replay metadata must refer to the same slot.
// An inconsistent interval leaves all four arrays unchanged.
intent StartChoice(choices[33]: -1..7, nodes[33]: 0..65535, starts[33]: -1..7, ends[33]: -1..7,
                   position: 1..32, expressionId: 1..65535, first: -1..7, last: -1..7) -> 0..1 {
    uses [];
    updates choices[position] = (first <= last ? first : choices[position]);
    updates nodes[position] = (first <= last ? expressionId : nodes[position]);
    updates starts[position] = (first <= last ? first : starts[position]);
    updates ends[position] = (first <= last ? last : ends[position]);
    ensures result == (first <= last ? 1 : 0);
}
proc startChoice implements StartChoice {
    [first,last] if (last < first) {
        [choices,position] choices[position] = choices[position];
        [nodes,position] nodes[position] = nodes[position];
        [starts,position] starts[position] = starts[position];
        [ends,position] ends[position] = ends[position];
        [] return 0;
    }
    [choices,position,first] choices[position] = first;
    [nodes,position,expressionId] nodes[position] = expressionId;
    [starts,position,first] starts[position] = first;
    [ends,position,last] ends[position] = last;
    [] return 1;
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

// A concrete candidate has just one source expression per physical cell.
// Re-reading an alias must preserve the established source, not replace it.
intent ClaimCell(sources[1024]: 0..65535, address: 0..1023, expressionId: 1..65535) -> 1..65535 {
    uses [];
    updates sources[address] = (sources[address] == 0 ? expressionId : sources[address]);
    ensures result == (sources[address] == 0 ? expressionId : sources[address]);
}
proc claimCell implements ClaimCell {
    [sources,address] var selected: 0..65535 = sources[address];
    [selected] if (selected == 0) { [expressionId] selected = expressionId; }
    [sources,address,selected] sources[address] = selected;
    [selected] return selected;
}

// A statement owns a block of 16 rows, one per contract clause.
intent StoreRow(statement: 1..8191, ordinal: 0..15) -> 1..131056 {
    uses [];
    ensures result == (statement-1)*16+ordinal+1;
}
proc storeRow implements StoreRow {
    [statement,ordinal] var rowIndex: 1..131056 = statement*16+ordinal-15;
    [statement,rowIndex] assert rowIndex > (statement-1)*16 && rowIndex <= statement*16;
    [rowIndex] return rowIndex;
}

// Positive versions are store sites. Negative versions name loop heads.
// Owner and version must both agree before relating two reads.
intent SameSnapshot(ownerA: 1..12295, versionA: -1000000..131056, ownerB: 1..12295, versionB: -1000000..131056) -> 0..1 {
    uses [];
    ensures result == (ownerA == ownerB && versionA == versionB ? 1 : 0);
}
fn sameSnapshot implements SameSnapshot {
    return [ownerA,versionA,ownerB,versionB] = versionA != versionB || ownerA != ownerB ? 0 : 1;
}

// Each site records a set of accesses. Zero is unseen, 1 read, 2 write,
// 3 both. A repeated read or write must never erase the other access.
intent MergeUse(priorMode: 0..3, accessMode: 1..2) -> 1..3 {
    uses [];
    ensures result == (priorMode == 0 || priorMode == accessMode ? accessMode : 3);
}
proc mergeUse implements MergeUse {
    [priorMode] if (priorMode == 0) { [accessMode] return accessMode; }
    [accessMode,priorMode] if (accessMode != priorMode) { [] return 3; }
    [accessMode] return accessMode;
}

// The gap is startB - startA for two already bounded, nonempty windows.
// All possible gaps are disjoint (1), all overlap (0), or the interval
// alone is insufficient (-1). Adjacent half-open ranges are disjoint.
intent SliceGap(lowGap: -1023..1023, highGap: -1023..1023,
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
