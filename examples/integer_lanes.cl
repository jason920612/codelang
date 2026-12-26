// Use the result of each store in the next lane, then sum from the left.
// Reading every source before the first write would give the wrong total.
intent PrefixSum<i64>(start: -10..10) -> -34..46 {
    uses [];
    ensures result == start*4+6;
}
proc prefixSum implements PrefixSum {
    [] var v[4]: -10..13 = 0;
    [v,start] v[0] = start;
    [v] v[1,3] = v[0,3] + 1;
    [] var total: -40..52 = 0;
    [total,v] total = total + v[0,4];
    [total] return total;
}
