// Binary64 Cartesian components. Use a different output view for
// every operation. Normalize writes zero and returns status 0 for a
// computed length below 1e-70. Other vectors return status 1.
// Components are rounded once per operation, left to right.

intent Add2<i64>(a[2]:-1.0e70..1.0e70,b[2]:-1.0e70..1.0e70,out[2]:-2.0e70..2.0e70) -> 0..0 {
    uses [];
    updates out[0]=a[0]+b[0];
    updates out[1]=a[1]+b[1];
    ensures result==0;
}
proc add2 implements Add2 {
    [a,b,out] out[0,2]=a[0,2]+b[0,2];
    [] return 0;
}

intent Sub2<i64>(a[2]:-1.0e70..1.0e70,b[2]:-1.0e70..1.0e70,out[2]:-2.0e70..2.0e70) -> 0..0 {
    uses [];
    updates out[0]=a[0]-b[0];
    updates out[1]=a[1]-b[1];
    ensures result==0;
}
proc sub2 implements Sub2 {
    [a,b,out] out[0,2]=a[0,2]-b[0,2];
    [] return 0;
}

intent Scale2<i64>(a[2]:-1.0e70..1.0e70,b:-1.0e70..1.0e70,out[2]:-1.1e140..1.1e140) -> 0..0 {
    uses [];
    updates out[0]=a[0]*b;
    updates out[1]=a[1]*b;
    ensures result==0;
}
proc scale2 implements Scale2 {
    [a,b,out] out[0,2]=a[0,2]*b;
    [] return 0;
}

intent Dot2<i64>(a[2]:-1.0e70..1.0e70,b[2]:-1.0e70..1.0e70) -> -5.0e140..5.0e140 {
    uses [];
    ensures result==a[0]*b[0]+a[1]*b[1];
}
fn dot2 implements Dot2 {
    return [a,b] = a[0]*b[0]+a[1]*b[1];
}

intent Length2<i64>(v[2]:-1.0e70..1.0e70) -> 0.0..2.1e70 {
    uses [];
    ensures result==sqrt(v[0]*v[0]+v[1]*v[1]);
}
fn length2 implements Length2 {
    return [v] = sqrt(v[0]*v[0]+v[1]*v[1]);
}

intent Normalize2<i64>(v[2]:-1.0e70..1.0e70,out[2]:-1.0..1.0) -> 0..1 {
    uses [Length2];
    updates out[0]=sqrt(v[0]*v[0]+v[1]*v[1])<1.0e-70 ? 0.0 : v[0]/sqrt(v[0]*v[0]+v[1]*v[1]);
    updates out[1]=sqrt(v[0]*v[0]+v[1]*v[1])<1.0e-70 ? 0.0 : v[1]/sqrt(v[0]*v[0]+v[1]*v[1]);
    ensures result==(sqrt(v[0]*v[0]+v[1]*v[1])<1.0e-70 ? 0 : 1);
}
proc normalize2 implements Normalize2 {
    [length2,v] var r=length2(v);
    [v,r,out] out[0]=r<1.0e-70 ? 0.0 : v[0]/r;
    [v,r,out] out[1]=r<1.0e-70 ? 0.0 : v[1]/r;
    [r] return r<1.0e-70 ? 0 : 1;
}

intent Add3<i64>(a[3]:-1.0e70..1.0e70,b[3]:-1.0e70..1.0e70,out[3]:-2.0e70..2.0e70) -> 0..0 {
    uses [];
    updates out[0]=a[0]+b[0];
    updates out[1]=a[1]+b[1];
    updates out[2]=a[2]+b[2];
    ensures result==0;
}
proc add3 implements Add3 {
    [a,b,out] out[0,3]=a[0,3]+b[0,3];
    [] return 0;
}

intent Sub3<i64>(a[3]:-1.0e70..1.0e70,b[3]:-1.0e70..1.0e70,out[3]:-2.0e70..2.0e70) -> 0..0 {
    uses [];
    updates out[0]=a[0]-b[0];
    updates out[1]=a[1]-b[1];
    updates out[2]=a[2]-b[2];
    ensures result==0;
}
proc sub3 implements Sub3 {
    [a,b,out] out[0,3]=a[0,3]-b[0,3];
    [] return 0;
}

intent Scale3<i64>(a[3]:-1.0e70..1.0e70,b:-1.0e70..1.0e70,out[3]:-1.1e140..1.1e140) -> 0..0 {
    uses [];
    updates out[0]=a[0]*b;
    updates out[1]=a[1]*b;
    updates out[2]=a[2]*b;
    ensures result==0;
}
proc scale3 implements Scale3 {
    [a,b,out] out[0,3]=a[0,3]*b;
    [] return 0;
}

intent Dot3<i64>(a[3]:-1.0e70..1.0e70,b[3]:-1.0e70..1.0e70) -> -5.0e140..5.0e140 {
    uses [];
    ensures result==a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
}
fn dot3 implements Dot3 {
    return [a,b] = a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
}

intent Length3<i64>(v[3]:-1.0e70..1.0e70) -> 0.0..2.1e70 {
    uses [];
    ensures result==sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]);
}
fn length3 implements Length3 {
    return [v] = sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]);
}

intent Normalize3<i64>(v[3]:-1.0e70..1.0e70,out[3]:-1.0..1.0) -> 0..1 {
    uses [Length3];
    updates out[0]=sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2])<1.0e-70 ? 0.0 : v[0]/sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]);
    updates out[1]=sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2])<1.0e-70 ? 0.0 : v[1]/sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]);
    updates out[2]=sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2])<1.0e-70 ? 0.0 : v[2]/sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]);
    ensures result==(sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2])<1.0e-70 ? 0 : 1);
}
proc normalize3 implements Normalize3 {
    [length3,v] var r=length3(v);
    [v,r,out] out[0]=r<1.0e-70 ? 0.0 : v[0]/r;
    [v,r,out] out[1]=r<1.0e-70 ? 0.0 : v[1]/r;
    [v,r,out] out[2]=r<1.0e-70 ? 0.0 : v[2]/r;
    [r] return r<1.0e-70 ? 0 : 1;
}

intent Add4<i64>(a[4]:-1.0e70..1.0e70,b[4]:-1.0e70..1.0e70,out[4]:-2.0e70..2.0e70) -> 0..0 {
    uses [];
    updates out[0]=a[0]+b[0];
    updates out[1]=a[1]+b[1];
    updates out[2]=a[2]+b[2];
    updates out[3]=a[3]+b[3];
    ensures result==0;
}
proc add4 implements Add4 {
    [a,b,out] out[0,4]=a[0,4]+b[0,4];
    [] return 0;
}

intent Sub4<i64>(a[4]:-1.0e70..1.0e70,b[4]:-1.0e70..1.0e70,out[4]:-2.0e70..2.0e70) -> 0..0 {
    uses [];
    updates out[0]=a[0]-b[0];
    updates out[1]=a[1]-b[1];
    updates out[2]=a[2]-b[2];
    updates out[3]=a[3]-b[3];
    ensures result==0;
}
proc sub4 implements Sub4 {
    [a,b,out] out[0,4]=a[0,4]-b[0,4];
    [] return 0;
}

intent Scale4<i64>(a[4]:-1.0e70..1.0e70,b:-1.0e70..1.0e70,out[4]:-1.1e140..1.1e140) -> 0..0 {
    uses [];
    updates out[0]=a[0]*b;
    updates out[1]=a[1]*b;
    updates out[2]=a[2]*b;
    updates out[3]=a[3]*b;
    ensures result==0;
}
proc scale4 implements Scale4 {
    [a,b,out] out[0,4]=a[0,4]*b;
    [] return 0;
}

intent Dot4<i64>(a[4]:-1.0e70..1.0e70,b[4]:-1.0e70..1.0e70) -> -5.0e140..5.0e140 {
    uses [];
    ensures result==a[0]*b[0]+a[1]*b[1]+a[2]*b[2]+a[3]*b[3];
}
fn dot4 implements Dot4 {
    return [a,b] = a[0]*b[0]+a[1]*b[1]+a[2]*b[2]+a[3]*b[3];
}

intent Length4<i64>(v[4]:-1.0e70..1.0e70) -> 0.0..2.1e70 {
    uses [];
    ensures result==sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]+v[3]*v[3]);
}
fn length4 implements Length4 {
    return [v] = sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]+v[3]*v[3]);
}

intent Normalize4<i64>(v[4]:-1.0e70..1.0e70,out[4]:-1.0..1.0) -> 0..1 {
    uses [Length4];
    updates out[0]=sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]+v[3]*v[3])<1.0e-70 ? 0.0 : v[0]/sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]+v[3]*v[3]);
    updates out[1]=sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]+v[3]*v[3])<1.0e-70 ? 0.0 : v[1]/sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]+v[3]*v[3]);
    updates out[2]=sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]+v[3]*v[3])<1.0e-70 ? 0.0 : v[2]/sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]+v[3]*v[3]);
    updates out[3]=sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]+v[3]*v[3])<1.0e-70 ? 0.0 : v[3]/sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]+v[3]*v[3]);
    ensures result==(sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]+v[3]*v[3])<1.0e-70 ? 0 : 1);
}
proc normalize4 implements Normalize4 {
    [length4,v] var r=length4(v);
    [v,r,out] out[0]=r<1.0e-70 ? 0.0 : v[0]/r;
    [v,r,out] out[1]=r<1.0e-70 ? 0.0 : v[1]/r;
    [v,r,out] out[2]=r<1.0e-70 ? 0.0 : v[2]/r;
    [v,r,out] out[3]=r<1.0e-70 ? 0.0 : v[3]/r;
    [r] return r<1.0e-70 ? 0 : 1;
}

// Signed area and right-handed vector product.
intent Cross2<i64>(a[2]:-1.0e70..1.0e70,b[2]:-1.0e70..1.0e70) -> -2.1e140..2.1e140 {
    uses [];
    ensures result==a[0]*b[1]-a[1]*b[0];
}
fn cross2 implements Cross2 {
    return [a,b] = a[0]*b[1]-a[1]*b[0];
}

intent Cross3<i64>(a[3]:-1.0e70..1.0e70,b[3]:-1.0e70..1.0e70,out[3]:-2.1e140..2.1e140) -> 0..0 {
    uses [];
    updates out[0]=a[1]*b[2]-a[2]*b[1];
    updates out[1]=a[2]*b[0]-a[0]*b[2];
    updates out[2]=a[0]*b[1]-a[1]*b[0];
    ensures result==0;
}
proc cross3 implements Cross3 {
    [a,b,out] out[0]=a[1]*b[2]-a[2]*b[1];
    [a,b,out] out[1]=a[2]*b[0]-a[0]*b[2];
    [a,b,out] out[2]=a[0]*b[1]-a[1]*b[0];
    [] return 0;
}
