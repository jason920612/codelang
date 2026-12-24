// Once the counter is full it must stay at the maximum, without wrapping.
intent NextCount<i64>(current: 0..9223372036854775807 @Count) -> 0..9223372036854775807 @Count {
    uses [];
    ensures result == (current < 9223372036854775807 ? current + 1 : current);
}
proc nextCount implements NextCount {
    [current] if (current == 9223372036854775807) { [current] return current; }
    [current] return current + 1;
}
