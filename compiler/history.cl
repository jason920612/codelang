// The declaration counters describe all writes, the distinct owners
// and the total declarations for this particular owner.
intent DeclareWrite(total[1]: 0..16, owners[1]: 0..8, countCell[1]: 0..16,
                    specId: 1..512) -> 16..8207 {
    uses [];
    requires total[0] < 16 && countCell[0] <= total[0] &&
        (countCell[0] != 0 || owners[0] < 8);
    updates total[0] = total[0] + 1;
    updates owners[0] = owners[0] + (countCell[0] == 0 ? 1 : 0);
    updates countCell[0] = countCell[0] + 1;
    ensures result == specId * 16 + total[0];
}
proc declareWrite implements DeclareWrite {
    [specId,total] var clause: 16..8207 = specId * 16 + total[0];
    [owners,countCell] owners[0] = countCell[0] == 0 ? owners[0] + 1 : owners[0];
    [countCell] countCell[0] = countCell[0] + 1;
    [total] total[0] = total[0] + 1;
    [clause] return clause;
}

// Parameter owners are the eight consecutive descriptors of the
// function being proved. Aliased slices spend the same owner's quota.
intent WritePosition(owner: 1..512, descriptor: 8200..12295) -> 0..7 {
    uses [];
    requires 8192 + owner * 8 <= descriptor && descriptor < 8200 + owner * 8;
    ensures result + 8192 + owner * 8 == descriptor;
}
fn writePosition implements WritePosition {
    return [descriptor,owner] = descriptor - (8192 + owner * 8);
}

intent BeginWrites(head[1]: 0..131056, remaining[1]: 0..16, declared: 0..16) -> 0..0 {
    uses [];
    updates head[0] = 0;
    updates remaining[0] = declared;
    ensures result == 0;
}
proc beginWrites implements BeginWrites {
    [head] head[0] = 0;
    [remaining,declared] remaining[0] = declared;
    [] return 0;
}

intent SpendWrite(remaining[1]: 0..16) -> 0..1 {
    uses [];
    updates remaining[0] = (remaining[0] > 0 ? remaining[0] - 1 : 0);
    ensures result == (remaining[0] == 0 ? 0 : 1);
}
proc spendWrite implements SpendWrite {
    [remaining] if (remaining[0] == 0) {
        [remaining] remaining[0] = 0;
        [] return 0;
    }
    [remaining] remaining[0] = remaining[0] - 1;
    [] return 1;
}

// A fresh row must follow the preceding write. This preserves an
// acyclic history even when a call appends several writes at one site.
intent LinkStore(head[1]: -16383..131056, previousCell[1]: -16383..131056,
                 keyCell[1]: 0..32767, valueCell[1]: 0..32767,
                 rowId: 1..131056, indexId: 33..32767, valueId: 33..32767) -> 0..0 {
    uses [];
    requires head[0] < rowId;
    updates keyCell[0] = indexId;
    updates valueCell[0] = valueId;
    updates previousCell[0] = head[0];
    updates head[0] = rowId;
    ensures result == 0;
}
proc linkStore implements LinkStore {
    [keyCell,indexId] keyCell[0] = indexId;
    [valueCell,valueId] valueCell[0] = valueId;
    [previousCell,head] previousCell[0] = head[0];
    [head,rowId] head[0] = rowId;
    [] return 0;
}

// Save the completed history and restore the input view before the
// specification reads any array, including those written by the body.
intent FinishWrites(head[1]: 0..131056, saved[1]: 0..131056, remaining: 0..16) -> 0..1 {
    uses [];
    updates saved[0] = head[0];
    updates head[0] = 0;
    ensures result == (remaining == 0 && head[0] != 0 ? 1 : 0);
}
proc finishWrites implements FinishWrites {
    [saved,head] saved[0] = head[0];
    [head] head[0] = 0;
    [saved,remaining] return saved[0] > 0 && remaining == 0 ? 1 : 0;
}
