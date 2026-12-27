// A loop writes the final cell through a borrowed view. The prior
// cell keeps its value for zero iterations and for one iteration.
intent Copy(dst[1]: 0..9, src[1]: 0..9) -> 0..0 {
    uses [];
    updates dst[0] = src[0];
    ensures result == 0;
}
proc copy implements Copy {
    [dst,src] dst[0] = src[0];
    [] return 0;
}
intent Across(n: 1048576..1048576, rounds: 0..1) -> 0..9 {
    uses [Copy];
    ensures result == 7;
}
proc across implements Across {
    [n] var a[heap n]: 0..9 = 0;
    [a] a[0] = 7;
    [copy,a] var out: 0..0 = copy(a[1048575,1], a[0,1]);
    [a] a[0] = 0;
    [copy,a] var back: 0..0 = copy(a[0,1], a[1048575,1]);
    [a] a[1048574] = a[0];
    [] var i: 0..1 = 0;
    [i,rounds] while (i < rounds)
        invariant [i,rounds] i <= rounds;
        decreases [rounds,i] rounds - i;
    {
        [copy,a] var step: 0..0 = copy(a[1048575,1], a[1,1]);
        [i] i = i + 1;
    }
    [a] return a[1048574];
}
