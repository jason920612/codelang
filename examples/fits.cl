intent Fits<i64>(available: -9223372036854775808..9223372036854775807,
                 payload: 1..1024, header: 0..1024) -> 0..1 {
    uses [];
    ensures result == (available >= payload + header ? 1 : 0);
}
proc fits implements Fits {
    [payload,header] var needed = header + payload;
    [needed,available] return needed > available ? 0 : 1;
}
