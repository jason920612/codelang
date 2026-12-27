// The host supplies two coordinates, a second point, a selected
// coordinate and a result slot. Move the second point halfway to p.
intent MovePoint<i64>(p:Point, target[2]:-100.0..100.0, axis:0..1) -> -100.0..100.0 {
    uses [];
    requires p.x<=p.y;
    updates target[0]=(p.x+target[0])*0.5;
    updates target[1]=(p.y+target[1])*0.5;
    ensures result==(axis==0 ? (p.x+target[0])*0.5 : (p.y+target[1])*0.5);
}
proc movePoint implements MovePoint {
    [p.x,target] target[0]=(p.x+target[0])*0.5;
    [p.y,target] target[1]=(p.y+target[1])*0.5;
    [axis,target] return axis==0 ? target[0] : target[1];
}
