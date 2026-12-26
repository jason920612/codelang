// Hamilton quaternions in [x,y,z,w] order. The real part is last.
// Use right-handed active rotations and column vectors. See GEOMETRY.md.

intent QuatConjugate<i64>(q[4]:-8.0..8.0,out[4]:-8.0..8.0) -> 0..0 {
    uses [];
    updates out[0]=-q[0];
    updates out[1]=-q[1];
    updates out[2]=-q[2];
    updates out[3]=q[3];
    ensures result==0;
}
proc quatConjugate implements QuatConjugate {
    [q,out] out[0]=-q[0];
    [q,out] out[1]=-q[1];
    [q,out] out[2]=-q[2];
    [q,out] out[3]=q[3];
    [] return 0;
}

intent QuatMultiply<i64>(a[4]:-1.0..1.0,b[4]:-1.0..1.0,out[4]:-4.0..4.0) -> 0..0 {
    uses [];
    updates out[0]=a[3]*b[0]+a[0]*b[3]+a[1]*b[2]-a[2]*b[1];
    updates out[1]=a[3]*b[1]-a[0]*b[2]+a[1]*b[3]+a[2]*b[0];
    updates out[2]=a[3]*b[2]+a[0]*b[1]-a[1]*b[0]+a[2]*b[3];
    updates out[3]=a[3]*b[3]-a[0]*b[0]-a[1]*b[1]-a[2]*b[2];
    ensures result==0;
}
proc quatMultiply implements QuatMultiply {
    [a,b,out] out[0]=a[3]*b[0]+a[0]*b[3]+a[1]*b[2]-a[2]*b[1];
    [a,b,out] out[1]=a[3]*b[1]-a[0]*b[2]+a[1]*b[3]+a[2]*b[0];
    [a,b,out] out[2]=a[3]*b[2]+a[0]*b[1]-a[1]*b[0]+a[2]*b[3];
    [a,b,out] out[3]=a[3]*b[3]-a[0]*b[0]-a[1]*b[1]-a[2]*b[2];
    [] return 0;
}

// Pass a normalized axis and sin(angle/2), cos(angle/2) for a rotation.

intent QuatFromHalf<i64>(axis[3]:-1.0..1.0,s:-1.0..1.0,c:-1.0..1.0,out[4]:-1.0..1.0) -> 0..0 {
    uses [];
    updates out[0]=axis[0]*s;
    updates out[1]=axis[1]*s;
    updates out[2]=axis[2]*s;
    updates out[3]=c;
    ensures result==0;
}
proc quatFromHalf implements QuatFromHalf {
    [axis,s,out] out[0]=axis[0]*s;
    [axis,s,out] out[1]=axis[1]*s;
    [axis,s,out] out[2]=axis[2]*s;
    [c,out] out[3]=c;
    [] return 0;
}

// Divide by the squared norm so a non-unit quaternion also rotates.
// Return status 0 and the identity if the squared norm is below 1e-12.

intent QuatMatrix<i64>(q[4]:-8.0..8.0,out[9]:-3.0e14..3.0e14) -> 0..1 {
    uses [];
    updates out[0]=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 1.0 : 1.0-2.0*(q[1]*q[1]+q[2]*q[2])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    updates out[1]=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 0.0 : 2.0*(q[0]*q[1]-q[2]*q[3])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    updates out[2]=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 0.0 : 2.0*(q[0]*q[2]+q[1]*q[3])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    updates out[3]=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 0.0 : 2.0*(q[1]*q[0]+q[2]*q[3])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    updates out[4]=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 1.0 : 1.0-2.0*(q[2]*q[2]+q[0]*q[0])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    updates out[5]=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 0.0 : 2.0*(q[1]*q[2]-q[0]*q[3])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    updates out[6]=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 0.0 : 2.0*(q[2]*q[0]-q[1]*q[3])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    updates out[7]=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 0.0 : 2.0*(q[2]*q[1]+q[0]*q[3])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    updates out[8]=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 1.0 : 1.0-2.0*(q[0]*q[0]+q[1]*q[1])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    ensures result==((q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 0 : 1);
}
proc quatMatrix implements QuatMatrix {
    [q] var norm=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    [norm] if (norm<1.0e-12) {
        [out] out[0]=1.0;
        [out] out[1]=0.0;
        [out] out[2]=0.0;
        [out] out[3]=0.0;
        [out] out[4]=1.0;
        [out] out[5]=0.0;
        [out] out[6]=0.0;
        [out] out[7]=0.0;
        [out] out[8]=1.0;
        [] return 0;
    }
    [q,norm,out] out[0]=1.0-2.0*(q[1]*q[1]+q[2]*q[2])/norm;
    [q,norm,out] out[1]=2.0*(q[0]*q[1]-q[2]*q[3])/norm;
    [q,norm,out] out[2]=2.0*(q[0]*q[2]+q[1]*q[3])/norm;
    [q,norm,out] out[3]=2.0*(q[1]*q[0]+q[2]*q[3])/norm;
    [q,norm,out] out[4]=1.0-2.0*(q[2]*q[2]+q[0]*q[0])/norm;
    [q,norm,out] out[5]=2.0*(q[1]*q[2]-q[0]*q[3])/norm;
    [q,norm,out] out[6]=2.0*(q[2]*q[0]-q[1]*q[3])/norm;
    [q,norm,out] out[7]=2.0*(q[2]*q[1]+q[0]*q[3])/norm;
    [q,norm,out] out[8]=1.0-2.0*(q[0]*q[0]+q[1]*q[1])/norm;
    [] return 1;
}

intent Rotate3<i64>(q[4]:-8.0..8.0,v[3]:-1.0e20..1.0e20,out[3]:-5.0e40..5.0e40) -> 0..1 {
    uses [QuatMatrix, Apply3];
    updates out[0]=((q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 1.0 : 1.0-2.0*(q[1]*q[1]+q[2]*q[2])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]))*v[0]+
        ((q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 0.0 : 2.0*(q[0]*q[1]-q[2]*q[3])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]))*v[1]+
        ((q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 0.0 : 2.0*(q[0]*q[2]+q[1]*q[3])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]))*v[2];
    updates out[1]=((q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 0.0 : 2.0*(q[1]*q[0]+q[2]*q[3])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]))*v[0]+
        ((q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 1.0 : 1.0-2.0*(q[2]*q[2]+q[0]*q[0])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]))*v[1]+
        ((q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 0.0 : 2.0*(q[1]*q[2]-q[0]*q[3])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]))*v[2];
    updates out[2]=((q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 0.0 : 2.0*(q[2]*q[0]-q[1]*q[3])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]))*v[0]+
        ((q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 0.0 : 2.0*(q[2]*q[1]+q[0]*q[3])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]))*v[1]+
        ((q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-12 ? 1.0 : 1.0-2.0*(q[0]*q[0]+q[1]*q[1])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]))*v[2];
    ensures result==(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]<1.0e-12 ? 0 : 1);
}
proc rotate3 implements Rotate3 {
    [] var basis[9]:-3.0e14..3.0e14=0.0;
    [quatMatrix,q,basis] var ok=quatMatrix(q,basis);
    [apply3,basis,v,out] var status=apply3(basis,v,out);
    [status] assert status==0;
    [ok] return ok;
}

// Compose-ready affine form. Supply a normalized quaternion. A tiny
// squared norm falls back to translation only, with status zero.
intent RigidTransform<i64>(q[4]:-1.0..1.0,t[3]:-1.0e5..1.0e5,out[12]:-1.0e5..1.0e5) -> 0..1 {
    uses [];
    updates out[0]=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-4 ? 1.0 : 1.0-2.0*(q[1]*q[1]+q[2]*q[2])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    updates out[1]=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-4 ? 0.0 : 2.0*(q[0]*q[1]-q[2]*q[3])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    updates out[2]=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-4 ? 0.0 : 2.0*(q[0]*q[2]+q[1]*q[3])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    updates out[3]=t[0];
    updates out[4]=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-4 ? 0.0 : 2.0*(q[1]*q[0]+q[2]*q[3])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    updates out[5]=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-4 ? 1.0 : 1.0-2.0*(q[2]*q[2]+q[0]*q[0])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    updates out[6]=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-4 ? 0.0 : 2.0*(q[1]*q[2]-q[0]*q[3])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    updates out[7]=t[1];
    updates out[8]=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-4 ? 0.0 : 2.0*(q[2]*q[0]-q[1]*q[3])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    updates out[9]=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-4 ? 0.0 : 2.0*(q[2]*q[1]+q[0]*q[3])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    updates out[10]=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-4 ? 1.0 : 1.0-2.0*(q[0]*q[0]+q[1]*q[1])/(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    updates out[11]=t[2];
    ensures result==((q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3])<1.0e-4 ? 0 : 1);
}
proc rigidTransform implements RigidTransform {
    [q] var norm=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]+q[3]*q[3]);
    [t,out] out[3]=t[0];
    [t,out] out[7]=t[1];
    [t,out] out[11]=t[2];
    [norm] if (norm<1.0e-4) {
        [out] out[0]=1.0;
        [out] out[1]=0.0;
        [out] out[2]=0.0;
        [out] out[4]=0.0;
        [out] out[5]=1.0;
        [out] out[6]=0.0;
        [out] out[8]=0.0;
        [out] out[9]=0.0;
        [out] out[10]=1.0;
        [] return 0;
    }
    [q,norm,out] out[0]=1.0-2.0*(q[1]*q[1]+q[2]*q[2])/norm;
    [q,norm,out] out[1]=2.0*(q[0]*q[1]-q[2]*q[3])/norm;
    [q,norm,out] out[2]=2.0*(q[0]*q[2]+q[1]*q[3])/norm;
    [q,norm,out] out[4]=2.0*(q[1]*q[0]+q[2]*q[3])/norm;
    [q,norm,out] out[5]=1.0-2.0*(q[2]*q[2]+q[0]*q[0])/norm;
    [q,norm,out] out[6]=2.0*(q[1]*q[2]-q[0]*q[3])/norm;
    [q,norm,out] out[8]=2.0*(q[2]*q[0]-q[1]*q[3])/norm;
    [q,norm,out] out[9]=2.0*(q[2]*q[1]+q[0]*q[3])/norm;
    [q,norm,out] out[10]=1.0-2.0*(q[0]*q[0]+q[1]*q[1])/norm;
    [] return 1;
}
