// The declaration counters describe all writes, the distinct owners
// and the total declarations for this particular owner.
intent DeclareWrite(total[1]: 0..16, owners[1]: 0..8, countCell[1]: 0..16,
                    specId: 1..1408) -> 16..22543 {
    uses [];
    requires total[0] < 16 && countCell[0] <= total[0] &&
        (countCell[0] != 0 || owners[0] < 8);
    updates total[0] = total[0] + 1;
    updates owners[0] = owners[0] + (countCell[0] == 0 ? 1 : 0);
    updates countCell[0] = countCell[0] + 1;
    ensures result == specId * 16 + total[0];
}
proc declareWrite implements DeclareWrite {
    [specId,total] var clause: 16..22543 = specId * 16 + total[0];
    [owners,countCell] owners[0] = countCell[0] == 0 ? owners[0] + 1 : owners[0];
    [countCell] countCell[0] = countCell[0] + 1;
    [total] total[0] = total[0] + 1;
    [clause] return clause;
}

// Parameter owners are the eight consecutive descriptors of the
// function being proved. Aliased slices spend the same owner's quota.
intent WritePosition<i64>(owner: 1..1408, descriptor: 1..28168) -> 0..8 {
    uses [];
    requires descriptor < 16384 || descriptor >= 27656 || 16384 + owner * 8 <= descriptor && descriptor < 16392 + owner * 8;
    ensures result == (descriptor < 16384 || descriptor >= 27656 ? 8 : descriptor - (16384 + owner * 8));
}
fn writePosition implements WritePosition {
    return [descriptor,owner] = descriptor < 16384 || descriptor >= 27656 ? 8 : descriptor - (16384 + owner * 8);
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

// Two independent append-only tables can alternate in one chain. The
// high field counts remaining loop regions. The low field counts stores.
// Zero is a valid exhausted window, distinct from the initial -1.
intent HistoryWindow(regions: 0..8191, writes: 0..32767) -> 0..268435455 {
    uses [];
    ensures result == regions*32768 + writes &&
        result/32768 == regions && result%32768 == writes;
}
fn historyWindow implements HistoryWindow {
    return [regions,writes] = regions*32768 + writes;
}

// A successful visit consumes its own position and all later positions
// in that table. The other limit stays fixed. The sum strictly decreases
// even when the next parent belongs to the other table. A rejected lookup
// admits no array access. Charge exactly one step as for an ordinary read.
intent TakeHistory(meter[1]: 0..10000000, regions: 0..8191, writes: 0..32767, head: -16383..131056) -> -1..268435455 {
    uses [HistoryWindow,ChargeSteps];
    updates meter[0] = meter[0] < 10000000 ? meter[0]+1 : meter[0];
    ensures result == (meter[0] == 10000000 ? -1 : head > 0 && head <= writes ? regions*32768 + head-1 :
        head < 0 && -head <= regions ? (-1-head)*32768 + writes : -1) &&
        (result < 0 || result/32768 + result%32768 < regions+writes && (head > 0 ?
        result/32768 == regions && result%32768 == head-1 && head <= 32767 :
        result%32768 == writes && result/32768 == -1-head && -1-head < 8191));
}
proc takeHistory implements TakeHistory {
    [chargeSteps,meter] var accepted = chargeSteps(meter,1);
    [accepted] if (accepted == 0) { [] return -1; }
    [head] if (head > 0) {
        [head,writes] if (head > writes) { [] return -1; }
        [historyWindow,regions,head] return historyWindow(regions,head-1);
    }
    [head,regions] if (head == 0 || -head > regions) { [] return -1; }
    [historyWindow,head,writes] return historyWindow(-1-head,writes);
}

// Only a fresh traversal uses the published counts. A nested element
// transform inherits the reduced window from the enclosing traversal.
intent WalkStep(meter[1]: 0..10000000, prior: -1..268435455, counts[3]: 0..32767, head: -16383..131056) -> -1..268435455 {
    uses [TakeHistory];
    requires counts[0] <= 8191;
    updates meter[0] = meter[0] < 10000000 ? meter[0]+1 : meter[0];
    ensures result == (meter[0] == 10000000 ? -1 : prior == -1 ?
        (head > 0 && head <= counts[1] ? counts[0]*32768 + head-1 :
        head < 0 && -head <= counts[0] ? (-1-head)*32768 + counts[1] : -1) :
        head > 0 && head <= prior%32768 ? prior/32768*32768 + head-1 :
        head < 0 && -head <= prior/32768 ? (-1-head)*32768 + prior%32768 : -1);
}
proc walkStep implements WalkStep {
    [prior] if (prior == -1) {
        [takeHistory,meter,counts,head] return takeHistory(meter,counts[0],counts[1],head);
    }
    [takeHistory,meter,prior,head] return takeHistory(meter,prior/32768,prior%32768,head);
    proof { split prior at 0; }
}

// Dispatch on the version tag, not on the packed data. The numerical
// ranges of the two record layouts overlap.
intent HistoryParent<i64>(head: -8191..32767, entry: 1073741824..324226187821842431) -> -16383..131056 {
    uses [HistoryPrevious,RegionParent];
    requires head < 0 && entry >= 2199023255552 || head > 0 && entry <= 158313568272383;
    ensures result == (head < 0 ? entry/2199023255552 : entry/32768/32768) - 16384;
}
proc historyParent implements HistoryParent {
    [head] if (head > 0) { [historyPrevious,entry] return historyPrevious(entry); }
    [regionParent,entry] return regionParent(entry);
}

// Forwarded stores must name the same owner as the caller's view.
// Only live symbolic indices can enter the history.
intent WriteBorrow(site: 0..16383, descriptor: 0..28168, indexId: 0..32767, binding: 32736..922140383) -> 0..1 {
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
        used[1]: 0..32767, owner: 1..1408, descriptor: 1..28168, indexId: 33..32767, valueId: 33..32767) -> -1..1 {
    uses [HistoryEntry,WritePosition];
    requires head[0] <= used[0] && (descriptor < 16384 || descriptor >= 27656 || 16384 + owner * 8 <= descriptor && descriptor < 16392 + owner * 8);
    updates remaining[descriptor < 16384 || descriptor >= 27656 ? 8 : descriptor - (16384 + owner * 8)] = used[0] < 32767 && descriptor >= 16384 && descriptor < 27656 &&
        remaining[descriptor < 16384 || descriptor >= 27656 ? 8 : descriptor - (16384 + owner * 8)] > 0 ?
        remaining[descriptor < 16384 || descriptor >= 27656 ? 8 : descriptor - (16384 + owner * 8)] - 1 :
        remaining[descriptor < 16384 || descriptor >= 27656 ? 8 : descriptor - (16384 + owner * 8)];
    updates record[0] = used[0] < 32767 && (descriptor < 16384 || descriptor >= 27656 || remaining[descriptor < 16384 || descriptor >= 27656 ? 8 : descriptor - (16384 + owner * 8)] != 0) ?
        (head[0] + 16384) * 1073741824 + indexId * 32768 + valueId : record[0];
    updates head[0] = used[0] < 32767 && (descriptor < 16384 || descriptor >= 27656 || remaining[descriptor < 16384 || descriptor >= 27656 ? 8 : descriptor - (16384 + owner * 8)] != 0) ?
        used[0]+1 : head[0];
    updates used[0] = used[0] < 32767 && (descriptor < 16384 || descriptor >= 27656 || remaining[descriptor < 16384 || descriptor >= 27656 ? 8 : descriptor - (16384 + owner * 8)] != 0) ?
        used[0]+1 : used[0];
    ensures result == (used[0] == 32767 ? -1 : descriptor >= 16384 && descriptor < 27656 && remaining[descriptor < 16384 || descriptor >= 27656 ? 8 : descriptor - (16384 + owner * 8)] == 0 ? 0 : 1);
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
    proof { split descriptor at 16384; }
}

// All entry expressions are evaluated in slots 0..total-1. Only
// forwarded writes visit the same slots again, in the same order.
intent UpdatePosition(pass: 0..31, total: 1..16) -> 0..15 {
    uses [];
    requires pass < 2 * total;
    ensures result == (pass < total ? pass : pass - total) && result < total;
}
proc updatePosition implements UpdatePosition {
    [pass,total] if (pass >= total) { [pass,total] return pass - total; }
    [pass] return pass;
}

// A contract owns exactly sixteen slots, including its unused suffix.
intent UpdateRow(owner: 1..1408, position: 0..15) -> 16..22543 {
    uses [];
    ensures result == owner*16+position && result/16 == owner && result%16 == position;
}
fn updateRow implements UpdateRow {
    return [owner,position] = owner*16+position;
}

// Decode both phases through the same row selection. A publication
// can only refer to the row used in its own staging phase.
intent UpdateSlot(owner: 1..1408, pass: 0..31, total: 1..16) -> 16..22543 {
    uses [UpdatePosition,UpdateRow];
    requires pass < 2*total;
    ensures result == owner*16+(pass<total ? pass : pass-total) &&
        result/16 == owner && result%16 < total && result%16 == (pass<total ? pass : pass-total);
}
proc updateSlot implements UpdateSlot {
    [updatePosition,pass,total] var position = updatePosition(pass,total);
    [updateRow,owner,position] return updateRow(owner,position);
}

// Changing the cursor and staging both rows are one operation. The
// definition check uses frame zero and skips the publication phase.
// A call can enter publication only after the final key and value.
intent StageWrite(keys[16]: 0..32767, values[16]: 0..32767, position: 0..15,
        total: 1..16, frame: 0..65472, indexId: 33..32767, valueId: 33..32767) -> 1..32 {
    uses [];
    requires position < total;
    updates keys[position] = indexId;
    updates values[position] = valueId;
    ensures result == (position+1 < total ? position+1 : frame==0 ? 2*total : total) &&
        result > position && result <= 2*total &&
        (result == total ? frame > 0 && position+1 == total : result < total || result == 2*total);
}
proc stageWrite implements StageWrite {
    [keys,position,indexId] keys[position] = indexId;
    [values,position,valueId] values[position] = valueId;
    [frame,position,total] if (frame==0 && position+1==total) { [total] return 2*total; }
    [position] return position+1;
}

// Enumerate h<k before matching a single declaration. Row total is
// reserved for the match pass, which visits columns 0..total-1.
intent UpdateCheck(owner: 1..1408, groupId: 1..16, priorId: 0..15, total: 1..16) -> 16..22543 {
    uses [UpdateRow];
    requires priorId < groupId && groupId <= total;
    ensures result == owner*16+(groupId == total ? priorId : groupId) &&
        result/16 == owner && result%16 < total && result%16 == (groupId == total ? priorId : groupId);
}
proc updateCheck implements UpdateCheck {
    [groupId,total,priorId] var position = groupId == total ? priorId : groupId;
    [updateRow,owner,position] return updateRow(owner,position);
}
intent NextUpdateCheck(groupId: 1..16, priorId: 0..15) -> 17..272 {
    uses [];
    requires priorId < groupId;
    ensures result == (priorId+1 == groupId ? (groupId+1)*16 : groupId*16+(priorId+1)) &&
        result > groupId*16+priorId && result/16 == (priorId+1==groupId ? groupId+1 : groupId) &&
        result%16 == (priorId+1==groupId ? 0 : priorId+1) && result%16 < result/16;
}
proc nextUpdateCheck implements NextUpdateCheck {
    [groupId,priorId] if (priorId+1 == groupId) { [groupId] return (groupId+1)*16; }
    [groupId,priorId] return groupId*16+(priorId+1);
}

// The high field is the original parameter history for the first
// search. The low field is the current row. A second search starts
// at the original head with the high field cleared, exactly once.
intent StoreStart(first:0..32767) -> 0..1073741823 {
    uses [];
    ensures result==first*32768+first && result/32768==first && result%32768==first &&
        (result==0 || result%32768>0);
}
proc storeStart implements StoreStart {
    [first] if (first==0) { [] return 0; }
    [first] return first*32768+first;
}

intent StoreIndex(current:1..1073741823) -> 1..32767 {
    uses [];
    requires current%32768>0;
    ensures result==current%32768;
}
fn storeIndex implements StoreIndex {
    return [current] = current%32768;
}

// Every positive transition decreases the cursor. A hit returns
// the negated value row and zero means there was no match.
// Only an older row is a valid predecessor of a parameter store.
intent StoreStep<i64>(first:0..32767, current:1..32767, entry:17592186044416..52776558133247,
        verdict:-1..1) -> -32767..1073741823 {
    uses [HistoryPrevious,HistorySecond];
    requires (first==0 || current<=first) &&
        entry%32768>=33 && entry/32768/32768-16384<current;
    ensures result==(verdict==1 ? -(entry%32768) :
        entry/32768/32768-16384==0 ? first :
        first*32768+(entry/32768/32768-16384)) &&
        result<first*32768+current && (result<=0 || result%32768>0 &&
            (result/32768==0 || result/32768==first && result%32768<=result/32768)) &&
        (result>=0 || -result>=33);
}
proc storeStep implements StoreStep {
    [historyPrevious,entry] var prior = historyPrevious(entry);
    [verdict] if (verdict==1) { [historySecond,entry] return -historySecond(entry); }
    [prior] if (prior==0) { [first] return first; }
    [first,prior] return first*32768+prior;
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

// Save each first-pass cursor and restore the input views together.
// Return the first missing parameter's table index, or zero on success.
// Zero cannot start a search. The ninth counter, reserved for local
// arrays, is outside this slice.
intent FinishWrites(head[8]: 0..32767, saved[8]: 0..1073741823,
        remaining[8]: 0..16, declared[8]: 0..16, start: 8..11264) -> 0..11271 {
    uses [WriteDebt,StoreStart];
    updates saved[0] = head[0]*32768+head[0];
    updates saved[1] = head[1]*32768+head[1];
    updates saved[2] = head[2]*32768+head[2];
    updates saved[3] = head[3]*32768+head[3];
    updates saved[4] = head[4]*32768+head[4];
    updates saved[5] = head[5]*32768+head[5];
    updates saved[6] = head[6]*32768+head[6];
    updates saved[7] = head[7]*32768+head[7];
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
        [saved,j,storeStart,head] saved[j] = storeStart(head[j]);
        [head,j] head[j] = 0;
        [j] j = j+1;
    }
    [missing,start] return missing == 8 ? 0 : start + missing;
}
