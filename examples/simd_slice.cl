// A pointwise binary64 operation. Multiplication rounds before addition.
intent Shift<i64>(n: 0..1000000, data[n]: -2.0..2.0) -> 0..1000000 {
    uses [];
    updates data[each] = data[each] * 0.5 + 1.0;
    ensures result == n;
}
proc shift implements Shift {
    [] var each: 0..1000000 = 0;
    [each,n] while (each < n)
        invariant [each,n] each <= n;
        decreases [n,each] n - each;
    {
        [data,each] data[each] = data[each] * 0.5 + 1.0;
        [each] each = each + 1;
    }
    [each] return each;
}

// The first lane is eight bytes past the aligned base. Positions 0
// and n+1 let the caller observe both guards around the borrowed range.
intent Probe<i64>(n: 0..1000000, size: 2..1000002,
                  position: 0..1000001, x: -2.0..2.0) -> -2.0..2.0 {
    uses [Shift];
    requires size == n + 2 && position <= n + 1;
    ensures result == (position == 0 ? -2.0 : position == n+1 ? -1.0 : x * 0.5 + 1.0);
}
proc probe implements Probe {
    [size] var data[heap size]: -2.0..2.0 = 0.0;
    [data] data[0] = -2.0;
    [data,n] data[n+1] = -1.0;
    [position,n] if (position > 0 && position <= n) {
        [data,position,x] data[position] = x;
    }
    [shift,n,data] var countDone = shift(n, data[1,n]);
    [n,countDone] assert countDone == n;
    [data,position] return data[position];
}

// Apply the same transform repeatedly so timing includes only one
// heap allocation and one process start.
intent Repeat<i64>(n: 1..1000000, rounds: 1..256) -> 1..256 {
    uses [Shift];
    ensures result == rounds;
}
proc repeatShift implements Repeat {
    [n] var data[heap n]: -2.0..2.0 = 0.0;
    [data] data[0] = -2.0;
    [n,data] data[n-1] = 2.0;
    [] var i: 0..256 = 0;
    [i,rounds] while (i < rounds)
        invariant [i,rounds] i <= rounds;
        decreases [i,rounds] rounds - i;
    {
        [shift,n,data] var done = shift(n, data[0,n]);
        [i] i = i + 1;
    }
    [i] return i;
}
