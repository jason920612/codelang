// One symbolic path covers all 1,000,000 combinations.
intent Sum(x: 0..999, y: 0..999) -> 0..1998 {
    uses [];
    ensures result == x + y;
}

fn add implements Sum {
    return [x,y] = y + x;
}
