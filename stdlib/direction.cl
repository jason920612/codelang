// The camera obtains a heading in radians and can use it directly
// with both trigonometric functions without any clamp at the call site.
intent Direction<i64>(y:-1.0e70..1.0e70,x:-1.0e70..1.0e70) -> 1..1 {
    uses [Atan2, Sin, Cos];
    ensures result==1;
}
proc direction implements Direction {
    [atan2,x,y] var radians=atan2(y,x);
    [sin,radians] var up=sin(radians);
    [cos,radians] var right=cos(radians);
    [up,right] return up>= -1.0 && up<=1.0 && right>= -1.0 && right<=1.0 ? 1 : 0;
}
