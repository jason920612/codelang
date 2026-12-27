// Packed RGBA8, least significant byte first. One invocation per pixel.
intent Luminance<i64>(pixel:0..4294967295) -> 0..255 {
    uses [];
    ensures result==(pixel%256*77+pixel/256%256*150+pixel/65536%256*29)/256;
}
fn luminance implements Luminance {
    let red [pixel] = pixel%256;
    let green [pixel] = pixel/256%256;
    let blue [pixel] = pixel/65536%256;
    let weighted [red,green,blue] = red*77+green*150+blue*29;
    return [weighted] = weighted/256;
}

// Exchange red and blue. Preserve the green and alpha channels.
intent SwapRB<i64>(pixel:0..4294967295) -> 0..4294967295 {
    uses [];
    ensures result==pixel%256*65536+pixel/256%256*256+
        pixel/65536%256+pixel/16777216*16777216;
}
fn swapRB implements SwapRB {
    let swapped [red,green,blue,alpha] = red*65536+green*256+blue+alpha*16777216;
    let red [pixel] = pixel%256;
    let green [pixel] = pixel/256%256;
    let blue [pixel] = pixel/65536%256;
    let alpha [pixel] = pixel/16777216;
    return [swapped] = swapped;
}

intent InvertWord<i64>(pixel:0..4294967295) -> 0..4294967295 {
    uses [];
    ensures result+pixel==4294967295;
}
fn invertWord implements InvertWord {
    return [pixel] = 4294967295-pixel;
}

// A packed grid address. The high half stores the width minus one,
// the low half stores a linear cell index. Return row:column as u16s.
intent GridCell<i64>(address:0..4294967295) -> 0..4294967295 {
    uses [];
    ensures result==address%65536/(address/65536+1)*65536+address%65536%(address/65536+1);
}
fn gridCell implements GridCell {
    let row [index,width] = index/width;
    let column [index,width] = index%width;
    let width [address] = address/65536+1;
    let index [address] = address%65536;
    return [row,column] = row*65536+column;
}

// Green screen on RGBA8. Clear bright green pixels, preserving the
// complete original word (including alpha) on red or blue ties.
intent ChromaKey<i64>(pixel:0..4294967295) -> 0..4294967295 {
    uses [];
    ensures result==(pixel/256%256>=128 &&
        pixel/256%256>pixel%256 && pixel/256%256>pixel/65536%256 ? 0 : pixel);
}
fn chromaKey implements ChromaKey {
    let red [pixel] = pixel%256;
    let green [pixel] = pixel/256%256;
    let blue [pixel] = pixel/65536%256;
    return [pixel,red,green,blue] = green>=128 && green>red && green>blue ? 0 : pixel;
}
