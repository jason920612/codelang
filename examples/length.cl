// n is the logical length, including the empty case. Its upper bound is
// the size reserved in the native frame.
intent ReadBack(n: 0..64, index: 0..63, item: -100..100) -> -100..100 {
    uses [];
    ensures result == (index < n ? item : 0);
}
proc readBack implements ReadBack {
    [n] var data[n]: -100..100 = 0;
    [index,n] if (index >= n) { [] return 0; }
    [data,index,item] data[index] = item;
    [data] seal data;
    [data,index,item] assert data[index] == item;
    [data,index] return data[index];
}
