// Compare unsigned bytes from left to right. A proper prefix sorts first.
intent CompareText(a: string, b: string) -> -1..1 {
    uses [];
    ensures result == (a < b ? -1 : a == b ? 0 : 1);
}
proc compareText implements CompareText {
    [a,b] if (a == b) { [] return 0; }
    [a,b] return b <= a ? 1 : -1;
}

intent Earlier(a: string, b: string) -> string {
    uses [];
    ensures result == (a <= b ? a : b);
}
fn earlier implements Earlier {
    return [a,b] = b < a ? b : a;
}
