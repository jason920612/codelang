// The two squares share x. Bounding both independently gives 32.
// On 0..1 the sum is at most 17. On 2..4 it is at most 20.
intent Pick(values[21]: 0..99, x: 0..4) -> 0..99 {
    uses [];
    ensures result == values[x*x + (4-x)*(4-x)];
}
proc pick implements Pick {
    [x] var index = x*x + (4-x)*(4-x);
    [values,index] return values[index];
    proof { split x at 2; }
}
