package Base "1.0" uses [];
intent Twice(x:0..100) -> 0..200 {
    uses [];
    ensures result==x*2;
}
fn twice implements Twice {
    return [x] = x*2;
}
