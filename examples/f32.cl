// Each operation rounds to the nearest finite binary32 value, ties to even.
// Convert before arithmetic to choose binary32, and widen explicitly to
// return the exact result to a binary64 caller.
intent VertexScale<i64>(data[2]:f32 -64.0..64.0 @Pixel,
                        scale:f32 0.0..1.0) -> f64 @Pixel {
    uses [];
    updates data[0]=data[0]*scale;
    updates data[1]=data[1]*scale;
    ensures result==toF64(data[0]*scale);
}
proc vertexScale implements VertexScale {
    [data,scale] data[0]=data[0]*scale;
    [data,scale] data[1]=data[1]*scale;
    [data] return toF64(data[0]);
}

// Convert an integer exactly once. Passing through binary64 first can
// change the answer for integers just above a binary32 midpoint.
intent Single<i64>(value:-9223372036854775808..9223372036854775807) -> f32 {
    uses [];
    ensures result==toF32(value);
}
fn single implements Single {
    return [value] = toF32(value);
}

intent Ratio32<i64>(width:1..16384 @Pixel, height:1..16384 @Pixel) -> f32 0.00006103515625..16384.0 {
    uses [];
    ensures result==toF32(width)/toF32(height);
}
fn ratio32 implements Ratio32 {
    return [width,height] = toF32(width)/toF32(height);
}

intent Address32<i64>(width:1..16384 @Pixel, height:1..16384 @Pixel,
                      x:f32 0.0..16384.0) -> 0..16383 @Pixel {
    uses [Ratio32];
    ensures result==(truncI64(x/(toF32(width)/toF32(height))*toF32(width))<width ?
        truncI64(x/(toF32(width)/toF32(height))*toF32(width)) : width-1) && result<width;
}
proc address32 implements Address32 {
    [ratio32,width,height] var ratio=ratio32(width,height);
    [x,ratio,width] var column:0..4398046511104 @Pixel=truncI64(x/ratio*toF32(width));
    [column,width] return column<width ? column : width-1;
}
