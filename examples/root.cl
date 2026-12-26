// The squared distance has unit Meter*Meter. Taking its root restores
// Meter, including at zero. Inputs are integral grid coordinates.
intent Length<i64>(x:-1000000..1000000 @Meter,y:-1000000..1000000 @Meter) -> 0.0..1500000.0 @Meter {
    uses [];
    ensures result==sqrt(toF64(x)*toF64(x)+toF64(y)*toF64(y));
}
fn length implements Length {
    let a [x] = toF64(x);
    let b [y] = toF64(y);
    return [a,b] = sqrt(a*a+b*b);
}

// A nonzero grid vector has length at least one. Clamp each component
// so downstream contracts can use the closed interval [-1,1].
intent NormalX<i64>(x:-1000000..1000000 @Meter,y:-1000000..1000000 @Meter) -> -1.0..1.0 {
    uses [Length];
    ensures result==(sqrt(toF64(x)*toF64(x)+toF64(y)*toF64(y))<1.0 ? 0.0 :
        toF64(x)/sqrt(toF64(x)*toF64(x)+toF64(y)*toF64(y))< -1.0 ? -1.0 :
        toF64(x)/sqrt(toF64(x)*toF64(x)+toF64(y)*toF64(y))>1.0 ? 1.0 : toF64(x)/sqrt(toF64(x)*toF64(x)+toF64(y)*toF64(y)));
}
proc normalX implements NormalX {
    [length,x,y] var radius:0.0..1500000.0 @Meter=length(x,y);
    [radius] assert radius>=0.0;
    [radius] if (radius<1.0) { [] return 0.0; }
    [x,radius] var a=toF64(x)/radius;
    [a] return a< -1.0 ? -1.0 : a>1.0 ? 1.0 : a;
}

// Expose explicit failure as -1. The negative branch never calls sqrt.
intent Root64<i64>(x:f64) -> -1.0..1.3407807929942597e154 {
    uses [];
    ensures result==(x<0.0 ? -1.0 : sqrt(x));
}
fn root64 implements Root64 { return [x] = x<0.0 ? -1.0 : sqrt(x); }

intent Root32<i64>(x:f32) -> f32 -1.0..1.8446744073709552e19 {
    uses [];
    ensures result==(x<toF32(0) ? toF32(-1) : sqrt(x));
}
fn root32 implements Root32 { return [x] = x<toF32(0) ? toF32(-1) : sqrt(x); }
