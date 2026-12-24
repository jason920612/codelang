// i may be any nonnegative i64. Prove the next step from i < n,
// and prove that the remaining distance shrinks without enumeration.
intent CountWide<i64>(n: 0..9223372036854775807) -> 0..9223372036854775807 {
    uses [];
    ensures result == n;
}
proc countWide implements CountWide {
    [] var i: 0..9223372036854775807 = 0;
    [i,n] while (i < n)
        invariant [i,n] i <= n;
        decreases [n,i] n - i;
    {
        [i] i = 1 + i;
    }
    [i] return i;
}
