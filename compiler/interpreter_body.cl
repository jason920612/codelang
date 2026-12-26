// A call either starts at a real statement or at the first scheduled
// expression of a dataflow function. Index zero is the latter's cursor.
intent InitBody(cursorCell[1]: 0..16383, block: 0..16383, head: 0..16383,
                statementRoot: 0..131071, dataRoot: 0..131071) -> 1..131071 {
    uses [];
    requires block == 0 ? head == 0 && dataRoot > 0 : head >= block && statementRoot > 0;
    updates cursorCell[0] = head;
    ensures result == (block == 0 ? dataRoot : statementRoot);
}
proc initBody implements InitBody {
    [cursorCell,head] cursorCell[0] = head;
    [head,dataRoot,statementRoot] return head == 0 ? dataRoot : statementRoot;
}

// Node positions start at zero. The cursor records how many results are
// already stored, so only a non-final step can name the next position.
// Only that row needs an owner check. Unused rows are unconstrained so
// the raw call boundary does not rescan all 32 entries at every step.
intent PublishPure<i64>(cursorCell[1]: 0..32,
    resultCell[1]: -9223372036854775808..9223372036854775807,
    value: -9223372036854775808..9223372036854775807, nodes: 1..32,
    orderedRows[32]: -9223372036854775808..9223372036854775807,
    functionId: 1..1024) -> 0..32799 {
    uses [];
    requires cursorCell[0] < nodes && (cursorCell[0] + 1 == nodes ||
        orderedRows[cursorCell[0]+1] >= functionId*32 && orderedRows[cursorCell[0]+1] < functionId*32+nodes);
    updates resultCell[0] = value;
    updates cursorCell[0] = cursorCell[0] + 1;
    ensures result == (cursorCell[0] + 1 == nodes ? 0 : orderedRows[cursorCell[0]+1]) &&
        (cursorCell[0] + 1 == nodes || result >= functionId*32 && result < functionId*32+nodes);
}
proc publishPure implements PublishPure {
    [resultCell,value] resultCell[0] = value;
    [cursorCell] cursorCell[0] = cursorCell[0] + 1;
    [cursorCell,nodes,orderedRows] return cursorCell[0] < nodes ? orderedRows[cursorCell[0]] : 0;
}
