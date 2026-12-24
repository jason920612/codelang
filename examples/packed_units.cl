// A request is rounded down to a whole number of boxes. Loading
// more boxes is allowed as long as the total does not exceed 100.
intent PackedUnits<i64>(boxes: -9223372036854775808..9223372036854775807,
                        capacity: 2..4, target: 15..80) -> 12..100 {
    uses [];
    requires boxes >= target/capacity && boxes <= 100/capacity;
    ensures result == boxes*capacity;
}
fn packedUnits implements PackedUnits {
    return [boxes,capacity] = capacity*boxes;
}
