// An exponential moving average over binary64 samples. The state stays in
// its range because both products are bounded by the same weights.
intent Smooth<i64>(level[1]: -1000.0..1000.0, sample: -1000.0..1000.0) -> -1000.0..1000.0 {
    uses [];
    updates level[0] = level[0] * 0.75 + sample * 0.25;
    ensures result == level[0] * 0.75 + sample * 0.25;
}
proc smooth implements Smooth {
    [level,sample] var next: -1000.0..1000.0 = level[0] * 0.75 + sample * 0.25;
    [level,next] level[0] = next;
    [next] return next;
}
