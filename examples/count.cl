// Verification cost is independent of the number of loop iterations.
intent Count(n: 0..1000000000) -> 0..1000000000 {
    uses [];
    ensures result == n;
}
proc countTo implements Count {
    [] var i: 0..1000000000 = 0;
    [i,n] while (i < n)
        invariant [i,n] i <= n;
        decreases [n,i] n - i;
    {
        [i] i = i + 1;
    }
    [i] return i;
}

intent Store(n: 0..1000000000, index: 0..3) -> 0..1000000000 {
    uses [Count];
    ensures result == n;
}
proc store implements Store {
    [] var cells[4]: 0..1000000000 = 0;
    [cells,index,countTo,n] cells[index] = countTo(n);
    [cells,index] return cells[index];
}
