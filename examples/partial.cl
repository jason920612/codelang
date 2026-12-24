// Split a signed total into equal integer shares. Discard the remainder
// before taking the requested shares. A full selection may round down
// in magnitude, but it cannot overflow the original signed range.
intent Shares<i64>(total: -9223372036854775808..9223372036854775807,
                   parts: 1..9223372036854775807, takeCount: 0..9223372036854775807)
    -> -9223372036854775808..9223372036854775807 {
    uses [];
    requires takeCount <= parts;
    ensures result == (total / parts) * takeCount;
}
fn shares implements Shares {
    return [total,parts,takeCount] = (total / parts) * takeCount;
}
