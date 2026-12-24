// Two counters describe the same delivery. Use the received count in
// the computation and the independently recorded count in the contract.
intent LeftOver<i64>(received: 0..9223372036854775807,
                     recorded: 0..9223372036854775807,
                     capacity: 1..65535) -> 0..65534 {
    uses [];
    requires received == recorded;
    ensures result == recorded % capacity;
}
fn leftOver implements LeftOver {
    return [received,capacity] = received % capacity;
}

// The sum fits even at the two extreme inputs. The proof preserves the
// original addition and checks it before using the exact quotient.
intent AverageCopies<i64>(first: -4611686018427387904..4611686018427387903,
                          second: -4611686018427387904..4611686018427387903)
    -> -4611686018427387904..4611686018427387903 {
    uses [];
    requires first == second;
    ensures result == first;
}
proc averageCopies implements AverageCopies {
    [first,second] var total = first + second;
    [total] assert total % 2 == 0;
    [total] return total / 2;
}
