// Incoming and outgoing boxes have opposite signs. An unchanged
// box count would leave the per-box quantity undetermined.
intent PerChange<i64>(base: 0..100000000000000000 @Item, bonus: 0..100 @Item,
                      before: 0..90, after: 0..90) -> 0..100000000000000100 @Item {
    uses [];
    requires after != before;
    ensures result * (after - before) == (base + bonus) * (after - before);
}
fn perChange implements PerChange {
    return [base,bonus] = base + bonus;
}

// The caller receives the exact quantity from the contract even
// though the direction of movement is unknown at compile time.
intent NetChange<i64>(base: 0..100000000000000000 @Item, bonus: 0..100 @Item,
                      before: 0..90, after: 0..90) -> -9000000000000009000..9000000000000009000 @Item {
    uses [PerChange];
    requires after != before;
    ensures result == (base + bonus) * (after - before);
}
fn netChange implements NetChange {
    let quantity [perChange,base,bonus,before,after] = perChange(base,bonus,before,after);
    return [quantity,after,before] = quantity * (after - before);
}
