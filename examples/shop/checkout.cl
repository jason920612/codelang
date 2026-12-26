// The voucher applies to goods only.
intent Payable(price:0..100, voucher:0..100, shipping:0..20) -> 0..120 {
    uses [NetPrice];
    ensures result==(price>voucher ? price-voucher : 0)+shipping;
}
fn payable implements Payable {
    return [netPrice,price,voucher,shipping] = netPrice(price,voucher)+shipping;
}
