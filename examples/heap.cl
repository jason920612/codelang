// A heap array takes its length from a read-only parameter and its
// storage from the operating system. The proof rules are those of
// length.cl: every index must be below n. The mapping returns to the
// system at release, at the end of the block and on every return.
intent HeapBack(n: 0..1000000, index: 0..999999, item: -100..100) -> -100..100 {
    uses [];
    ensures result == (index < n ? item : 0);
}
proc heapBack implements HeapBack {
    [n] var data[heap n]: -100..100 = 0;
    [index,n] if (index >= n) { [] return 0; }
    [data,index,item] data[index] = item;
    [data] seal data;
    [data,index,item] assert data[index] == item;
    [data,index] return data[index];
}

// A fixed-width callee receives a window of the heap array.
intent Mark(cells[64]: 0..9, value: 0..9) -> 0..0 {
    uses [];
    updates cells[0] = value;
    ensures result == 0;
}
proc mark implements Mark {
    [cells,value] cells[0] = value;
    [] return 0;
}

// Each round maps two arrays. One returns early through release, the
// other when the loop body ends, so memory use stays at one round.
intent Churn(n: 64..500000, rounds: 1..1000) -> 0..1000 {
    uses [Mark];
    ensures result == rounds;
}
proc churn implements Churn {
    [] var total: 0..1000 = 0;
    [] var r: 0..1000 = 0;
    [r,rounds] while (r < rounds)
        invariant [r,rounds,total] r <= rounds && total == r;
        decreases [rounds,r] rounds - r;
    {
        [n] var first[heap n]: 0..9 = 0;
        [n] var second[heap n]: 0..9 = 0;
        [first,mark] var done: 0..0 = mark(first[0,64], 1);
        [first,n] first[n - 1] = 5;
        [second,first] second[0] = first[0];
        [first] release first;
        [total,second] total = total + second[0];
        [r] r = r + 1;
    }
    [total] return total;
}
