// A withdrawal is recorded as a decrease. Reconcile the actual quantity
// against the declared one, even if the opening balance is a wide input.
intent Withdrawn<i64>(opening: 0..9223372036854775807, remaining: 0..1000000,
                      quantity: 1..100) -> 1..100 {
    uses [];
    requires remaining == opening-quantity;
    ensures result == quantity && result == opening-remaining;
}
fn withdrawn implements Withdrawn {
    return [opening,remaining] = opening-remaining;
}
