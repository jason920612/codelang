// A voucher can never reduce a price below zero.
intent Checkout(price: 0..100, voucher: 0..100) -> 0..100 {
    uses [Subtract];
    ensures result == (price > voucher ? price - voucher : 0);
}

fn checkout implements Checkout {
    // Node order is inferred from explicit edges. The call is conditional.
    let due [price, saved, sub] = price > saved ? sub(price, saved) : 0;
    let saved [voucher] = voucher;
    return [due] = due;
}

intent Subtract(a: 0..100, b: 0..100) -> 0..100 {
    uses [];
    requires a >= b;
    ensures result == a - b;
}

fn sub implements Subtract {
    return [a, b] = a - b;
}
