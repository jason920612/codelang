// Rotate +X to +Y, then translate by (3,4,5). Invert the composed
// frame on the point, and check the same matrix on a free direction.
intent FrameExample<i64>() -> 1..1 {
    uses [RigidTransform, Translation, ComposeAffine, TransformPoint, TransformDirection, InverseAffine, RestorePoint];
    ensures result==1;
}
proc frameExample implements FrameExample {
    [] var q[4]:-1.0..1.0=0.0;
    [] var origin[3]:-1.0..1.0=0.0;
    [] var rot[12]:-1.0e5..1.0e5=0.0;
    [] var delta[3]:-5.0..5.0=0.0;
    [] var offset[12]:-1.0e5..1.0e5=0.0;
    [] var world[12]:-5.0e10..5.0e10=0.0;
    [] var back[12]:-1.0e50..1.0e50=0.0;
    [] var local[3]:-1.0..1.0=0.0;
    [] var point[3]:-5.0e40..5.0e40=0.0;
    [] var vector[3]:-5.0e40..5.0e40=0.0;
    [] var restored[3]:-2.0e91..2.0e91=0.0;
    // The rationally representable quaternion (0,0,1,1) gives an exact
    // quarter turn. Dividing by its squared norm cancels the scale.
    [q] q[2]=1.0;
    [q] q[3]=1.0;
    [rigidTransform,q,origin,rot] var valid=rigidTransform(q,origin,rot);
    [valid] assert valid==1;
    [delta] delta[0]=3.0;
    [delta] delta[1]=4.0;
    [delta] delta[2]=5.0;
    [local] local[0]=1.0;
    [translation,delta,offset] var init=translation(delta,offset);
    [composeAffine,offset,rot,world] var composed=composeAffine(offset,rot,world);
    [transformPoint,world,local,point] var moved=transformPoint(world,local,point);
    [transformDirection,world,local,vector] var turned=transformDirection(world,local,vector);
    [inverseAffine,world,back] var ok=inverseAffine(world,back);
    [ok] assert ok==1;
    [restorePoint,back,point,restored] var reversed=restorePoint(back,point,restored);
    [point] assert point[0]==3.0 && point[1]==5.0 && point[2]==5.0;
    [vector] assert vector[0]==0.0 && vector[1]==1.0 && vector[2]==0.0;
    [restored] assert restored[0]==1.0 && restored[1]==0.0 && restored[2]==0.0;
    [] return 1;
}
