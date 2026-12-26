// One proof covers every cell of the borrowed half-open interval.
intent Reflect(n: 0..100000, data[n]: 0..100) -> 0..100000 {
    uses [];
    updates data[each] = 100 - data[each];
    ensures result == n;
}
proc reflect implements Reflect {
    [] var each: 0..100000 = 0;
    [each,n] while (each < n)
        invariant [each,n] each <= n;
        decreases [n,each] n - each;
    {
        [data,each] data[each] = 100 - data[each];
        [each] each = each + 1;
    }
    [each] return each;
}

// The sentinels do not belong to the loan, even when n is zero.
intent Window(n: 0..100000, size: 2..100002) -> 0..100 {
    uses [Reflect];
    requires size == n + 2;
    ensures result == (n == 0 ? 0 : 73);
}
proc window implements Window {
    [size] var data[heap size]: 0..100 = 0;
    [data] data[0] = 9;
    [data,n] data[n+1] = 8;
    [n] if (n > 0) {
        [data,n] data[n] = 27;
    }
    [reflect,data,n] var done = reflect(n, data[1,n]);
    [done,n] assert done == n;
    [data,n] assert data[0] == 9 && data[n+1] == 8;
    [n] if (n == 0) { [] return 0; }
    [data,n] return data[n];
}

// Two neighboring loans share a heap array. Only dest is writable.
intent Mark(n: 1..100000, dest[n]: 0..100, src[n]: 0..100) -> 0..0 {
    uses [];
    updates dest[n-1] = src[0];
    ensures result == 0;
}
proc mark implements Mark {
    [n,dest,src] dest[n-1] = src[0];
    [] return 0;
}

intent Adjacent(n: 1..100000, total: 2..200000) -> 0..100 {
    uses [Mark];
    requires total == n + n;
    ensures result == 42;
}
proc adjacent implements Adjacent {
    [total] var data[heap total]: 0..100 = 0;
    [data,n] data[n] = 42;
    [mark,n,data] var done = mark(n, data[0,n], data[n,n]);
    [data,n] return data[n-1];
}
