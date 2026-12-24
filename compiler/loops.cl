// Translate a declared write relative to its borrowed window. Unknown
// bases and exhausted history require masking the array (-2). An unknown
// relative index masks the window (-1). Otherwise mask one absolute cell.
intent ProjectWrite(start: -1..1048575, width: 1..1024,
                    relative: -1..1048575, used: 0..8191) -> -2..1023 {
    uses [];
    ensures result == (used == 8191 || start < 0 || start + width > 1024 ? -2 :
        relative >= 0 && relative < width ? start + relative : -1);
}
proc projectWrite implements ProjectWrite {
    [used] if (used == 8191) { [] return -2; }
    [start,width] if (start < 0 || start > 1024 - width) { [] return -2; }
    [relative,width] if (relative < 0 || relative >= width) { [] return -1; }
    [start,relative] return start + relative;
}

// Negative versions -1..-8191 link literal writes at a loop head to
// the preceding array state. Opaque loop versions occupy a disjoint band.
intent MaskRegion(head[1]: -16383..131056, previousCell[1]: -16383..131056,
                  first[1]: 0..1023, limit[1]: 0..1024, rowId: 1..8191,
                  start: 0..1023, width: 1..1024) -> 1..8191 {
    uses [];
    requires start + width <= 1024 && (head[0] <= -8193 || head[0] > -rowId);
    updates previousCell[0] = head[0];
    updates first[0] = start;
    updates limit[0] = start + width;
    updates head[0] = -rowId;
    ensures result == rowId;
}
proc maskRegion implements MaskRegion {
    [previousCell,head] previousCell[0] = head[0];
    [first,start] first[0] = start;
    [limit,start,width] limit[0] = start + width;
    [head,rowId] head[0] = -rowId;
    [rowId] return rowId;
}

intent MaskArray(site: 1..8191) -> -16383..-8193 {
    uses [];
    ensures result + site == -8192;
}
fn maskArray implements MaskArray {
    return [site] = -8192 - site;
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

