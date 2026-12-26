// The prefix before an input gives its starting position. Taking the
// entire prefix gives argc. Native main skips argv[0], while run also
// skips the command, source and entry name.
intent EntryOffset(header: 1..4, params: 0..8, widths[8]: 0..1024) -> 1..8196 {
    uses [InputWidth];
    requires header == 1 || header == 4;
    ensures result == header +
        (params < 1 ? 0 : widths[0] + (1024 - widths[0]) / 1024) +
        (params < 2 ? 0 : widths[1] + (1024 - widths[1]) / 1024) +
        (params < 3 ? 0 : widths[2] + (1024 - widths[2]) / 1024) +
        (params < 4 ? 0 : widths[3] + (1024 - widths[3]) / 1024) +
        (params < 5 ? 0 : widths[4] + (1024 - widths[4]) / 1024) +
        (params < 6 ? 0 : widths[5] + (1024 - widths[5]) / 1024) +
        (params < 7 ? 0 : widths[6] + (1024 - widths[6]) / 1024) +
        (params < 8 ? 0 : widths[7] + (1024 - widths[7]) / 1024);
}
fn entryOffset implements EntryOffset {
    return [header,params,widths,inputWidth] = header +
        (params < 1 ? 0 : inputWidth(widths[0])) +
        (params < 2 ? 0 : inputWidth(widths[1])) +
        (params < 3 ? 0 : inputWidth(widths[2])) +
        (params < 4 ? 0 : inputWidth(widths[3])) +
        (params < 5 ? 0 : inputWidth(widths[4])) +
        (params < 6 ? 0 : inputWidth(widths[5])) +
        (params < 7 ? 0 : inputWidth(widths[6])) +
        (params < 8 ? 0 : inputWidth(widths[7]));
}

// Only aligned frames may index the scalar store. Arguments occupy a
// prefix, while dataflow nodes follow that prefix in declaration order.
intent FrameSlot(baseFrame: 0..65472, position: 0..63) -> 0..65535 {
    uses [];
    requires baseFrame % 64 == 0;
    ensures result == baseFrame + position && result >= baseFrame && result < baseFrame + 64;
}
fn frameSlot implements FrameSlot {
    return [baseFrame,position] = baseFrame + position;
}
