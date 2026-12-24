// The explicit split also works with the original C reference checker.
// The self-hosted checker recognizes an equal-operand square directly.
intent Square(x: -46340..46340) -> 0..2147395600 {
    uses [];
    ensures result == x * x;
}

fn square implements Square {
    return [x] = x * x;
    proof { split x at 0; }
}
