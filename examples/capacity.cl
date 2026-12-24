// Both counts may reach the machine maximum. Establish available space
// before evaluating the sum. The capacity can vary on every call.
intent TotalUnits<i64>(stored: 0..9223372036854775807, incoming: 0..9223372036854775807,
                       capacity: 0..1000000) -> 0..1000000 {
    uses [];
    requires incoming <= capacity-stored;
    ensures result == stored+incoming && result <= capacity;
}
fn totalUnits implements TotalUnits {
    return [stored,incoming] = incoming+stored;
}
