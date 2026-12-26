// The first eight slots hold the input arguments. A static declaration
// uses its capacity, even if an unrelated scalar occupies the same slot.
intent LogicalWidth<i64>(arguments[8]: -9223372036854775808..9223372036854775807,
                   position: 0..7, dynamic: 0..1, capacityLimit: 1..1024) -> 0..1024 {
    uses [];
    requires dynamic == 0 || (arguments[position] >= 0 && arguments[position] <= capacityLimit);
    ensures result == (dynamic == 0 ? capacityLimit : arguments[position]);
}
proc logicalWidth implements LogicalWidth {
    [dynamic] if (dynamic == 1) { [arguments,position] return arguments[position]; }
    [capacityLimit] return capacityLimit;
}
