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
intent WritePosition<i64>(owner: 1..1024, descriptor: 1..24583) -> 0..8 {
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

// Forwarded stores must name the same owner as the caller's view.
// Only live symbolic indices can enter the history.
intent WriteBorrow(site: 0..16383, descriptor: 0..24583, indexId: 0..32767, binding: 32736..804781823) -> 0..1 {
    uses [ViewOwner];
    ensures result == (site > 0 && descriptor == binding / 32736 && indexId >= 33 ? 1 : 0);
}
proc writeBorrow implements WriteBorrow {
    [site,indexId] if (site == 0 || indexId < 33) { [] return 0; }
    [viewOwner,binding,descriptor] return viewOwner(binding) == descriptor ? 1 : 0;
}

// Reserve the next history row and charge its owner together. Local
// stores use position 8. Full history (-1) precedes exhausted quota (0).
// Neither failure can consume a row or change the history or quota.
intent RecordWrite<i64>(remaining[9]: 0..16, head[1]: -16383..32767, record[1]: 0..158313568272383,
        used[1]: 0..32767, owner: 1..1024, descriptor: 1..24583, indexId: 33..32767, valueId: 33..32767) -> -1..1 {
    uses [HistoryEntry,WritePosition];
    requires head[0] <= used[0] && (descriptor < 16384 || 16384 + owner * 8 <= descriptor && descriptor < 16392 + owner * 8);
    updates remaining[descriptor < 16384 ? 8 : descriptor - (16384 + owner * 8)] = used[0] < 32767 && descriptor >= 16384 &&
        remaining[descriptor < 16384 ? 8 : descriptor - (16384 + owner * 8)] > 0 ?
        remaining[descriptor < 16384 ? 8 : descriptor - (16384 + owner * 8)] - 1 :
        remaining[descriptor < 16384 ? 8 : descriptor - (16384 + owner * 8)];
    updates record[0] = used[0] < 32767 && (descriptor < 16384 || remaining[descriptor < 16384 ? 8 : descriptor - (16384 + owner * 8)] != 0) ?
        (head[0] + 16384) * 1073741824 + indexId * 32768 + valueId : record[0];
    updates head[0] = used[0] < 32767 && (descriptor < 16384 || remaining[descriptor < 16384 ? 8 : descriptor - (16384 + owner * 8)] != 0) ?
        used[0]+1 : head[0];
    updates used[0] = used[0] < 32767 && (descriptor < 16384 || remaining[descriptor < 16384 ? 8 : descriptor - (16384 + owner * 8)] != 0) ?
        used[0]+1 : used[0];
    ensures result == (used[0] == 32767 ? -1 : descriptor >= 16384 && remaining[descriptor < 16384 ? 8 : descriptor - (16384 + owner * 8)] == 0 ? 0 : 1);
}
proc recordWrite implements RecordWrite {
    [writePosition,owner,descriptor] var position: 0..8 = writePosition(owner,descriptor);
    [remaining,position] var available = remaining[position];
    [used,position,available] var status: -1..1 = used[0] == 32767 ? -1 : position == 8 || available > 0 ? 1 : 0;
    [remaining,position,available,status] remaining[position] = position == 8 || status != 1 ? available : available - 1;
    [record,status,historyEntry,head,indexId,valueId] record[0] = status == 1 ?
        historyEntry(head[0],indexId,valueId) : record[0];
    [head,status,used] head[0] = status == 1 ? used[0]+1 : head[0];
    [used,status] used[0] = status == 1 ? used[0]+1 : used[0];
    [status] return status;
}

// The first pass checks pairs (1..n-1), then every declaration
// (0..n-1) is matched to a recorded write.
intent UpdatePosition(pass: 1..31, total: 1..16) -> 0..15 {
    uses [];
    requires pass < 2 * total;
    ensures result == (pass < total ? pass : pass - total) && result < total;
}
proc updatePosition implements UpdatePosition {
    [pass,total] if (pass >= total) { [pass,total] return pass - total; }
    [pass] return pass;
}

// The upper half searches for a known equality before the lower half
// may split paths. The gap at 32768 never denotes a live row.
intent StoreIndex(current: 1..65535) -> 1..32767 {
    uses [];
    requires current != 32768;
    ensures result == (current < 32768 ? current : current - 32768);
}
fn storeIndex implements StoreIndex {
    return [current] = current > 32768 ? current - 32768 : current;
}

// A successful comparison yields the recorded symbolic value directly.
// Only live values have IDs above 32. Zero means no match in either pass.
intent StoreStep<i64>(current: 1..65535, saved: 32769..65535,
        entry: 17592186044416..52776558133247, verdict: -1..1) -> -32767..65535 {
    uses [HistoryPrevious,HistorySecond];
    requires current != 32768 && entry % 32768 >= 33 &&
        (current < 32768 ? current : current - 32768) <= saved - 32768 &&
        entry / 32768 / 32768 - 16384 < (current < 32768 ? current : current - 32768);
    ensures result == (verdict == 1 ? -(entry % 32768) :
        current < 32768 ? entry / 32768 / 32768 - 16384 :
        entry / 32768 / 32768 - 16384 == 0 ? saved - 32768 : 32768 + (entry / 32768 / 32768 - 16384))
        && result < current && result != 32768
        && (result > 32768 ? result - 32768 : result) <= saved - 32768 &&
        (result >= 0 || -result >= 33);
}
proc storeStep implements StoreStep {
    [historyPrevious,entry] var prior = historyPrevious(entry);
    [verdict] if (verdict == 1) { [historySecond,entry] return -historySecond(entry); }
    [current] if (current < 32768) { [prior] return prior; }
    [prior,saved] return prior == 0 ? saved - 32768 : 32768 + prior;
}

// A declared write must spend its full quota and leave a nonempty
// chain. Zero declarations suppress residual counts in non-array slots.
// The quotient is exactly one for an empty chain and zero otherwise.
intent WriteDebt(declared: 0..16, remaining: 0..16, head: 0..32767) -> 0..272 {
    uses [];
    ensures result == declared * (remaining + (32767 - head) / 32767) &&
        (declared == 0 ? result == 0 : remaining > 0 || head == 0 ? result > 0 : result == 0);
}
proc writeDebt implements WriteDebt {
    [declared] if (declared == 0) { [] return 0; }
    [head] if (head == 0) { [declared,remaining] return declared * (remaining + 1); }
    [remaining] if (remaining == 0) { [] return 0; }
    [declared,remaining] return declared * remaining;
}

// Tag each chain head for the first search and restore the input views.
// Return the first missing parameter's table index, or zero on success.
// A zero head encodes as 32768 and cannot start a search. The ninth
// counter, reserved for local arrays, is outside this slice.
intent FinishWrites(head[8]: 0..32767, saved[8]: 0..65535,
        remaining[8]: 0..16, declared[8]: 0..16, start: 8..8192) -> 0..8199 {
    uses [WriteDebt];
    updates saved[0] = 32768 + head[0];
    updates saved[1] = 32768 + head[1];
    updates saved[2] = 32768 + head[2];
    updates saved[3] = 32768 + head[3];
    updates saved[4] = 32768 + head[4];
    updates saved[5] = 32768 + head[5];
    updates saved[6] = 32768 + head[6];
    updates saved[7] = 32768 + head[7];
    updates head[0] = 0;
    updates head[1] = 0;
    updates head[2] = 0;
    updates head[3] = 0;
    updates head[4] = 0;
    updates head[5] = 0;
    updates head[6] = 0;
    updates head[7] = 0;
    ensures result == (
        declared[0] * (remaining[0] + (32767 - head[0]) / 32767) > 0 ? start :
        declared[1] * (remaining[1] + (32767 - head[1]) / 32767) > 0 ? start + 1 :
        declared[2] * (remaining[2] + (32767 - head[2]) / 32767) > 0 ? start + 2 :
        declared[3] * (remaining[3] + (32767 - head[3]) / 32767) > 0 ? start + 3 :
        declared[4] * (remaining[4] + (32767 - head[4]) / 32767) > 0 ? start + 4 :
        declared[5] * (remaining[5] + (32767 - head[5]) / 32767) > 0 ? start + 5 :
        declared[6] * (remaining[6] + (32767 - head[6]) / 32767) > 0 ? start + 6 :
        declared[7] * (remaining[7] + (32767 - head[7]) / 32767) > 0 ? start + 7 : 0);
}
proc finishWrites implements FinishWrites {
    [] var missing: 0..8 = 8;
    [] var j: 0..8 = 0;
    [j] while (j < 8)
        invariant [j] j <= 8;
        decreases [j] 8-j;
    {
        [missing,writeDebt,declared,j,remaining,head] if (missing == 8 && writeDebt(declared[j],remaining[j],head[j]) > 0) {
            [j] missing = j;
        }
        [saved,j,head] saved[j] = 32768 + head[j];
        [head,j] head[j] = 0;
        [j] j = j+1;
    }
    [missing,start] return missing == 8 ? 0 : start + missing;
}
