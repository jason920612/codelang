// The loop head must cover every iteration, not just the first one.
// Bounds come from a declaration, not the most recent assignment.
// Zero means hide the entire owner. Otherwise the two fields encode
// the inclusive start and exclusive limit in the history format.
intent ProjectWrite(startLow: -1..1048575, startHigh: -1..1048575,
                    width: 1..1024, relative: -1..1048575) -> 0..33522688 {
    uses [];
    ensures result == (startLow < 0 || startHigh < startLow || startHigh + width > 1024 || startLow + width > 1024 ? 0 :
        relative >= 0 && relative < width ?
            (startLow + relative) * 32768 + startHigh + relative + 1 :
            startLow * 32768 + startHigh + width) &&
        (result == 0 || result / 32768 < result % 32768 && result % 32768 <= 1024);
}
proc projectWrite implements ProjectWrite {
    [startLow,startHigh,width] if (startLow < 0 || startLow > startHigh || startHigh > 1024 - width || startLow > 1024 - width) { [] return 0; }
    [relative,width] if (relative < 0 || relative >= width) {
        [startLow,startHigh,width] return startLow * 32768 + (startHigh + width);
    }
    [startLow,relative] var first: 0..1023 = startLow + relative;
    [startHigh,relative] var limit: 1..1024 = startHigh + relative + 1;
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

