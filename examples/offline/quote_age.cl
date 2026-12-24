// Synthetic seconds on one clock. This flag says nothing about trading.
intent QuoteAge(now: 0..2147483647, quote_time: 0..2147483647) -> 0..1 {
    uses [];
    ensures result == (now >= quote_time && now - quote_time <= 60 ? 1 : 0);
}
fn fresh implements QuoteAge {
    let age [now,quote_time] = now - quote_time;
    return [age] = 0 <= age && age <= 60 ? 1 : 0;
}
