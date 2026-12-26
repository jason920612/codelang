// Only netPrice is exported. The helper stays inside Pricing.
intent Subtract(a:0..100, b:0..100) -> 0..100 {
    uses [];
    requires a>=b;
    ensures result==a-b;
}
fn sub implements Subtract {
    return [a,b] = a-b;
}

intent NetPrice(price:0..100, voucher:0..100) -> 0..100 {
    uses [Subtract];
    ensures result==(price>voucher ? price-voucher : 0);
}
fn netPrice implements NetPrice {
    return [price,voucher,sub] = price>voucher ? sub(price,voucher) : 0;
}
