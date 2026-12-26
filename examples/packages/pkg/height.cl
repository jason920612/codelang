package Height "1.2" uses [Base "1.0"];
intent HeightOf(x:0..100) -> 2..202 {
    uses [Twice];
    ensures result==x*2+2;
}
fn height implements HeightOf {
    return [twice,x] = twice(x)+2;
}
