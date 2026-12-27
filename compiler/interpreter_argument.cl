// The entry frame already holds the decoded inputs. A nested call takes
// its value from a completed operand. Array inputs carry a checked base.
intent FrameArgument<i64>(cell[1]: -9223372036854775808..9223372036854775807, baseFrame: 0..65472,
        passed: -9223372036854775808..9223372036854775807, width: 0..1024,
        minValue: -9223372036854775808..9223372036854775807, maxValue: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    requires baseFrame % 64 == 0 && minValue <= maxValue;
    updates cell[0] = baseFrame == 0 ? cell[0] : passed;
    ensures result == (width > 0 ? 1 : baseFrame == 0 ?
        (minValue <= cell[0] && cell[0] <= maxValue ? 1 : 0) : (minValue <= passed && passed <= maxValue ? 1 : 0));
}

// Entry arrays have a separate region even when all 1024 frames are live.
// The output path checks the stored base again before printing updates.
intent EntryCell(startCell: 1048576..1049599, width: 1..1024, position: 0..1023) -> 1048576..1049599 {
    uses [];
    requires startCell + width <= 1049600 && position < width;
    ensures result == startCell + position && result < startCell + width;
}
fn entryCell implements EntryCell {
    return [startCell,position] = startCell + position;
}

// A full region admits a one-past cursor, never an address for a load.
intent EntryEnd(startCell: 1048576..1049599, width: 1..1024) -> 1048577..1049600 {
    uses [EntryCell];
    requires startCell + width <= 1049600;
    ensures result == startCell + width;
}
fn entryEnd implements EntryEnd {
    return [entryCell,startCell,width] = entryCell(startCell,width,width - 1) + 1;
}
proc frameArgument implements FrameArgument {
    [cell,baseFrame,passed] cell[0] = baseFrame != 0 ? passed : cell[0];
    [width] if (width != 0) { [] return 1; }
    [cell,minValue,maxValue] return cell[0] < minValue || cell[0] > maxValue ? 0 : 1;
}
