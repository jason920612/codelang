// Pixel counts retain their units through conversion. Dividing them
// produces a dimensionless aspect ratio.
intent Aspect<i64>(width:1..16384 @Pixel, height:1..16384 @Pixel) -> 0.00006103515625..16384.0 {
    uses [];
    ensures result==toF64(width)/toF64(height);
}
fn aspect implements Aspect {
    return [width,height] = toF64(width)/toF64(height);
}

// x is in units of the viewport height, measured from the left.
// Project into the row and keep the right edge inside the last pixel.
intent Pixel<i64>(width:1..16384 @Pixel, height:1..16384 @Pixel,
                  x:0.0..16384.0) -> 0..16383 @Pixel {
    uses [Aspect];
    ensures result==(truncI64(x/(toF64(width)/toF64(height))*toF64(width))<width ?
        truncI64(x/(toF64(width)/toF64(height))*toF64(width)) : width-1) && result<width;
}
proc pixel implements Pixel {
    [aspect,width,height] var ratio=aspect(width,height);
    [x,ratio,width] var column:0..4398046511104 @Pixel=truncI64(x/ratio*toF64(width));
    [column,width] return column<width ? column : width-1;
}

// A caller can branch before truncating any finite value. Here the
// invalid case is distinguishable from every legal pixel coordinate.
intent TryPixel<i64>(x:f64 @Pixel, width:1..16384 @Pixel) -> -1..16383 @Pixel {
    uses [];
    ensures result==(x>=0.0 && x<toF64(width) ? truncI64(x) : -1);
}
fn tryPixel implements TryPixel {
    return [x,width] = x>=0.0 && x<toF64(width) ? truncI64(x) : -1;
}
