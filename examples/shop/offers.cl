intent Savings(price:0..100, voucher:0..100) -> 0..100 {
    uses [NetPrice];
    ensures result==(voucher<price ? voucher : price);
}
fn savings implements Savings {
    return [price,netPrice,voucher] = price-netPrice(price,voucher);
}
