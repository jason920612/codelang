// The declaration counters describe all writes, the distinct owners
// and the total declarations for this particular owner.
intent DeclareWrite(total[1]: 0..16, owners[1]: 0..8, countCell[1]: 0..16,
                    specId: 1..1024) -> 16..16399 {
    uses [];
    requires total[0] < 16 && countCell[0] <= total[0] &&
        (countCell[0] != 0 || owners[0] < 8);
    updates total[0] = total[0] + 1;
    updates owners[0] = owners[0] + (countCell[0] == 0 ? 1 : 0);
    updates countCell[0] = countCell[0] + 1;
    ensures result == specId * 16 + total[0];
}
proc declareWrite implements DeclareWrite {
    [specId,total] var clause: 16..16399 = specId * 16 + total[0];
    [owners,countCell] owners[0] = countCell[0] == 0 ? owners[0] + 1 : owners[0];
    [countCell] countCell[0] = countCell[0] + 1;
    [total] total[0] = total[0] + 1;
    [clause] return clause;
}

// Parameter owners are the eight consecutive descriptors of the
// function being proved. Aliased slices spend the same owner's quota.
intent WritePosition(owner: 1..1024, descriptor: 1..24583) -> 0..8 {
    uses [];
    requires descriptor < 16384 || 16384 + owner * 8 <= descriptor && descriptor < 16392 + owner * 8;
    ensures result == (descriptor < 16384 ? 8 : descriptor - (16384 + owner * 8));
}
fn writePosition implements WritePosition {
    return [descriptor,owner] = descriptor < 16384 ? 8 : descriptor - (16384 + owner * 8);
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

// Each history entry contains one previous version and two 15-bit
// fields. A store uses symbolic row IDs. A loop uses a half-open range.
// All divisions are on nonnegative values. Prove exact recovery here,
// before any packed entry is used in a value or aliasing proof.
intent HistoryEntry<i64>(prior: -16383..131056, first: 0..32767, second: 0..32767)
    -> 1073741824..158313568272383 {
    uses [];
    ensures result == (prior + 16384) * 1073741824 + first * 32768 + second &&
        result / 32768 / 32768 - 16384 == prior &&
        result / 32768 % 32768 == first && result % 32768 == second;
}
fn historyEntry implements HistoryEntry {
    return [prior,first,second] = ((prior + 16384) * 32768 + first) * 32768 + second;
}

intent HistoryPrevious<i64>(entry: 1073741824..158313568272383) -> -16383..131056 {
    uses [];
    ensures result == entry / 32768 / 32768 - 16384;
}
fn historyPrevious implements HistoryPrevious {
    return [entry] = entry / 32768 / 32768 - 16384;
}
intent HistoryFirst<i64>(entry: 1073741824..158313568272383) -> 0..32767 {
    uses [];
    ensures result == entry / 32768 % 32768;
}
fn historyFirst implements HistoryFirst {
    return [entry] = entry / 32768 % 32768;
}
intent HistorySecond<i64>(entry: 1073741824..158313568272383) -> 0..32767 {
    uses [];
    ensures result == entry % 32768;
}
fn historySecond implements HistorySecond {
    return [entry] = entry % 32768;
}

// Local stores use position 8 and spend no external quota. A rejected
// store leaves the quota, history record and public head unchanged.
intent RecordWrite<i64>(remaining[9]: 0..16, head[1]: -16383..131056,
                 record[1]: 0..158313568272383, position: 0..8,
                 rowId: 1..131056, indexId: 33..32767, valueId: 33..32767) -> 0..1 {
    uses [HistoryEntry];
    requires head[0] < rowId;
    updates remaining[position] = position < 8 && remaining[position] > 0 ?
        remaining[position] - 1 : remaining[position];
    updates record[0] = position == 8 || remaining[position] != 0 ?
        (head[0] + 16384) * 1073741824 + indexId * 32768 + valueId : record[0];
    updates head[0] = position == 8 || remaining[position] != 0 ? rowId : head[0];
    ensures result == (position < 8 && remaining[position] == 0 ? 0 : 1);
}
proc recordWrite implements RecordWrite {
    [remaining,position] var available = remaining[position];
    [position,available] var accepted = position == 8 || available > 0 ? 1 : 0;
    [remaining,position,available,accepted] remaining[position] = position == 8 || accepted == 0 ? available : available - 1;
    [record,accepted,historyEntry,head,indexId,valueId] record[0] = accepted == 1 ?
        historyEntry(head[0],indexId,valueId) : record[0];
    [head,accepted,rowId] head[0] = accepted == 1 ? rowId : head[0];
    [accepted] return accepted;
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
