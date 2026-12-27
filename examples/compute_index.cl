// Draw alternating 8x8 squares on a 64-pixel wide RGBA8 surface.
// Preserve alpha and invert only the RGB channels on the dark squares.
intent Checker<i64>(index:0..4294967295) -> 0..1 {
    uses [];
    ensures result==(index/8%2+index/512%2)%2;
}
fn checker implements Checker {
    let column [index] = index/8%2;
    let row [index] = index/512%2;
    return [column,row] = (column+row)%2;
}

intent CheckerTint<i64>(pixel:0..4294967295, index:0..4294967295) -> 0..4294967295 {
    uses [Checker];
    ensures result==((index/8%2+index/512%2)%2==0 ? pixel :
        pixel/16777216*16777216+(16777215-pixel%16777216));
}
fn checkerTint implements CheckerTint {
    let invert [checker,index] = checker(index);
    let alpha [pixel] = pixel/16777216*16777216;
    let rgb [pixel] = 16777215-pixel%16777216;
    return [invert,pixel,alpha,rgb] = invert==0 ? pixel : alpha+rgb;
}
