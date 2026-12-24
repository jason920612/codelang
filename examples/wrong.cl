intent Absolute(x: -2..2) -> -2..2 {
    uses [];
    ensures result == (x < 0 ? -x : x);
}

fn absolute implements Absolute {
    return [x] = x;
}
