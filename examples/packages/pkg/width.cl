package Width "1.1" uses [Base "1.0"];
intent WidthOf(x:0..100) -> 1..201 {
    uses [Twice];
    ensures result==x*2+1;
}
fn width implements WidthOf {
    return [twice,x] = twice(x)+1;
}
