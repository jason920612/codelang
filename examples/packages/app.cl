package App "1.0" uses [Width "1.1", Height "1.2"];
intent Extent(x:0..100) -> 3..403 {
    uses [WidthOf, HeightOf];
    ensures result==x*4+3;
}
fn extent implements Extent {
    return [width,height,x] = width(x)+height(x);
}
