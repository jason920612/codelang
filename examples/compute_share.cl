// Distribute a whole budget evenly. The first remainder positions get
// one extra unit. Use the same budget in each active input word to split
// a single pool. Allocation slack and padded GPU threads get no share.
intent Share<i64>(budget:0..4294967295, index:0..4294967295,
        lanes:1..4294967295) -> 0..4294967295 {
    uses [];
    ensures result==budget/lanes+(index<budget%lanes ? 1 : 0);
}
fn share implements Share {
    let base [budget,lanes] = budget/lanes;
    let extra [budget,lanes] = budget%lanes;
    return [base,index,extra] = base+(index<extra ? 1 : 0);
    proof { split lanes at 2; }
}
