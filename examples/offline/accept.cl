// Synthetic timestamps. Check freshness and require a positive integer price.
intent AcceptSample(now: 0..2147483647, timestamp: 0..2147483647, price: 0..2147483647) -> 0..1 {
    uses [QuoteAge];
    ensures result == (price > 0 && now >= timestamp && now - timestamp <= 60 ? 1 : 0);
}
fn accept implements AcceptSample {
    let current [fresh,now,timestamp] = fresh(now, timestamp);
    return [price,current] = price > 0 && current == 1 ? 1 : 0;
}

