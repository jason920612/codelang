// RGBA8, least significant byte first. Convert RGB to rounded luma and keep alpha.
intent Channel<i64>(pixel:0..4294967295, divisor:1..65536) -> 0..255 {
    uses [];
    ensures result==pixel/divisor%256;
}
fn channel implements Channel {
    let shifted [pixel,divisor] = pixel/divisor;
    return [shifted] = shifted%256;
}

intent Shade<i64>(red:0..255, green:0..255, blue:0..255) -> 0..255 {
    uses [];
    ensures result==(77*red+150*green+29*blue+128)/256;
}
fn shade implements Shade {
    let weighted [red,green,blue] = 77*red+150*green+29*blue;
    return [weighted] = (weighted+128)/256;
}

intent PackGray<i64>(level:0..255, alpha:0..255) -> 0..4294967295 {
    uses [];
    ensures result==alpha*16777216+level*65793;
}
fn packGray implements PackGray {
    return [level,alpha] = alpha*16777216+level*65793;
}

intent ToneMap<i64>(pixel:0..4294967295) -> 0..4294967295 {
    uses [Channel,Shade,PackGray];
    ensures result==pixel/16777216*16777216+
        (77*(pixel%256)+150*(pixel/256%256)+29*(pixel/65536%256)+128)/256*65793;
}
fn toneMap implements ToneMap {
    let brightness [shade,channel,pixel] = shade(channel(pixel,1),channel(pixel,256),channel(pixel,65536));
    return [packGray,brightness,pixel] = packGray(brightness,pixel/16777216);
}
