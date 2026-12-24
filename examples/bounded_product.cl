// A signed adjustment must stay within one million in either
// direction. The multiplication executes only for admitted inputs.
intent BoundedProduct<i64>(amount: -9223372036854775808..9223372036854775807,
                          rate: -9223372036854775808..9223372036854775807)
    -> -1000000..1000000 {
    uses [];
    requires rate == 0 ||
        rate > 0 && amount >= -1000000/rate && amount <= 1000000/rate ||
        rate < 0 && amount >= 1000000/rate && amount <= -1000000/rate;
    ensures result == amount*rate;
}
fn boundedProduct implements BoundedProduct {
    return [amount,rate] = rate*amount;
}
