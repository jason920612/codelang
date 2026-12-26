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
proc frameArgument implements FrameArgument {
    [cell,baseFrame,passed] cell[0] = baseFrame != 0 ? passed : cell[0];
    [width] if (width != 0) { [] return 1; }
    [cell,minValue,maxValue] return cell[0] < minValue || cell[0] > maxValue ? 0 : 1;
}
