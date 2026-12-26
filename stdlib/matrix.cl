// Binary64, row-major matrices applied to column vectors. A*B applies B first.
// Never alias an output view with its inputs. See GEOMETRY.md.

intent Identity2<i64>(out[4]:0.0..1.0) -> 0..0 {
    uses [];
    updates out[0]=1.0;
    updates out[1]=0.0;
    updates out[2]=0.0;
    updates out[3]=1.0;
    ensures result==0;
}
proc identity2 implements Identity2 {
    [out] out[0]=1.0;
    [out] out[1]=0.0;
    [out] out[2]=0.0;
    [out] out[3]=1.0;
    [] return 0;
}

intent Transpose2<i64>(a[4]:-1.0e20..1.0e20,out[4]:-1.0e20..1.0e20) -> 0..0 {
    uses [];
    updates out[0]=a[0];
    updates out[1]=a[2];
    updates out[2]=a[1];
    updates out[3]=a[3];
    ensures result==0;
}
proc transpose2 implements Transpose2 {
    [a,out] out[0]=a[0];
    [a,out] out[1]=a[2];
    [a,out] out[2]=a[1];
    [a,out] out[3]=a[3];
    [] return 0;
}

intent Mul2<i64>(a[4]:-1.0e8..1.0e8,b[4]:-1.0e8..1.0e8,out[4]:-5.0e16..5.0e16) -> 0..0 {
    uses [];
    updates out[0]=a[0]*b[0]+a[1]*b[2];
    updates out[1]=a[0]*b[1]+a[1]*b[3];
    updates out[2]=a[2]*b[0]+a[3]*b[2];
    updates out[3]=a[2]*b[1]+a[3]*b[3];
    ensures result==0;
}
proc mul2 implements Mul2 {
    [a,b,out] out[0]=a[0]*b[0]+a[1]*b[2];
    [a,b,out] out[1]=a[0]*b[1]+a[1]*b[3];
    [a,b,out] out[2]=a[2]*b[0]+a[3]*b[2];
    [a,b,out] out[3]=a[2]*b[1]+a[3]*b[3];
    [] return 0;
}

intent Apply2<i64>(a[4]:-1.0e20..1.0e20,v[2]:-1.0e20..1.0e20,out[2]:-5.0e40..5.0e40) -> 0..0 {
    uses [];
    updates out[0]=a[0]*v[0]+a[1]*v[1];
    updates out[1]=a[2]*v[0]+a[3]*v[1];
    ensures result==0;
}
proc apply2 implements Apply2 {
    [a,v,out] out[0]=a[0]*v[0]+a[1]*v[1];
    [a,v,out] out[1]=a[2]*v[0]+a[3]*v[1];
    [] return 0;
}

intent Identity3<i64>(out[9]:0.0..1.0) -> 0..0 {
    uses [];
    updates out[0]=1.0;
    updates out[1]=0.0;
    updates out[2]=0.0;
    updates out[3]=0.0;
    updates out[4]=1.0;
    updates out[5]=0.0;
    updates out[6]=0.0;
    updates out[7]=0.0;
    updates out[8]=1.0;
    ensures result==0;
}
proc identity3 implements Identity3 {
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

intent Transpose3<i64>(a[9]:-1.0e20..1.0e20,out[9]:-1.0e20..1.0e20) -> 0..0 {
    uses [];
    updates out[0]=a[0];
    updates out[1]=a[3];
    updates out[2]=a[6];
    updates out[3]=a[1];
    updates out[4]=a[4];
    updates out[5]=a[7];
    updates out[6]=a[2];
    updates out[7]=a[5];
    updates out[8]=a[8];
    ensures result==0;
}
proc transpose3 implements Transpose3 {
    [a,out] out[0]=a[0];
    [a,out] out[1]=a[3];
    [a,out] out[2]=a[6];
    [a,out] out[3]=a[1];
    [a,out] out[4]=a[4];
    [a,out] out[5]=a[7];
    [a,out] out[6]=a[2];
    [a,out] out[7]=a[5];
    [a,out] out[8]=a[8];
    [] return 0;
}

intent Mul3<i64>(a[9]:-1.0e8..1.0e8,b[9]:-1.0e8..1.0e8,out[9]:-5.0e16..5.0e16) -> 0..0 {
    uses [];
    updates out[0]=a[0]*b[0]+a[1]*b[3]+a[2]*b[6];
    updates out[1]=a[0]*b[1]+a[1]*b[4]+a[2]*b[7];
    updates out[2]=a[0]*b[2]+a[1]*b[5]+a[2]*b[8];
    updates out[3]=a[3]*b[0]+a[4]*b[3]+a[5]*b[6];
    updates out[4]=a[3]*b[1]+a[4]*b[4]+a[5]*b[7];
    updates out[5]=a[3]*b[2]+a[4]*b[5]+a[5]*b[8];
    updates out[6]=a[6]*b[0]+a[7]*b[3]+a[8]*b[6];
    updates out[7]=a[6]*b[1]+a[7]*b[4]+a[8]*b[7];
    updates out[8]=a[6]*b[2]+a[7]*b[5]+a[8]*b[8];
    ensures result==0;
}
proc mul3 implements Mul3 {
    [a,b,out] out[0]=a[0]*b[0]+a[1]*b[3]+a[2]*b[6];
    [a,b,out] out[1]=a[0]*b[1]+a[1]*b[4]+a[2]*b[7];
    [a,b,out] out[2]=a[0]*b[2]+a[1]*b[5]+a[2]*b[8];
    [a,b,out] out[3]=a[3]*b[0]+a[4]*b[3]+a[5]*b[6];
    [a,b,out] out[4]=a[3]*b[1]+a[4]*b[4]+a[5]*b[7];
    [a,b,out] out[5]=a[3]*b[2]+a[4]*b[5]+a[5]*b[8];
    [a,b,out] out[6]=a[6]*b[0]+a[7]*b[3]+a[8]*b[6];
    [a,b,out] out[7]=a[6]*b[1]+a[7]*b[4]+a[8]*b[7];
    [a,b,out] out[8]=a[6]*b[2]+a[7]*b[5]+a[8]*b[8];
    [] return 0;
}

intent Apply3<i64>(a[9]:-1.0e20..1.0e20,v[3]:-1.0e20..1.0e20,out[3]:-5.0e40..5.0e40) -> 0..0 {
    uses [];
    updates out[0]=a[0]*v[0]+a[1]*v[1]+a[2]*v[2];
    updates out[1]=a[3]*v[0]+a[4]*v[1]+a[5]*v[2];
    updates out[2]=a[6]*v[0]+a[7]*v[1]+a[8]*v[2];
    ensures result==0;
}
proc apply3 implements Apply3 {
    [a,v,out] out[0]=a[0]*v[0]+a[1]*v[1]+a[2]*v[2];
    [a,v,out] out[1]=a[3]*v[0]+a[4]*v[1]+a[5]*v[2];
    [a,v,out] out[2]=a[6]*v[0]+a[7]*v[1]+a[8]*v[2];
    [] return 0;
}

intent Identity4<i64>(out[16]:0.0..1.0) -> 0..0 {
    uses [];
    updates out[0]=1.0;
    updates out[1]=0.0;
    updates out[2]=0.0;
    updates out[3]=0.0;
    updates out[4]=0.0;
    updates out[5]=1.0;
    updates out[6]=0.0;
    updates out[7]=0.0;
    updates out[8]=0.0;
    updates out[9]=0.0;
    updates out[10]=1.0;
    updates out[11]=0.0;
    updates out[12]=0.0;
    updates out[13]=0.0;
    updates out[14]=0.0;
    updates out[15]=1.0;
    ensures result==0;
}
proc identity4 implements Identity4 {
    [out] out[0]=1.0;
    [out] out[1]=0.0;
    [out] out[2]=0.0;
    [out] out[3]=0.0;
    [out] out[4]=0.0;
    [out] out[5]=1.0;
    [out] out[6]=0.0;
    [out] out[7]=0.0;
    [out] out[8]=0.0;
    [out] out[9]=0.0;
    [out] out[10]=1.0;
    [out] out[11]=0.0;
    [out] out[12]=0.0;
    [out] out[13]=0.0;
    [out] out[14]=0.0;
    [out] out[15]=1.0;
    [] return 0;
}

intent Transpose4<i64>(a[16]:-1.0e20..1.0e20,out[16]:-1.0e20..1.0e20) -> 0..0 {
    uses [];
    updates out[0]=a[0];
    updates out[1]=a[4];
    updates out[2]=a[8];
    updates out[3]=a[12];
    updates out[4]=a[1];
    updates out[5]=a[5];
    updates out[6]=a[9];
    updates out[7]=a[13];
    updates out[8]=a[2];
    updates out[9]=a[6];
    updates out[10]=a[10];
    updates out[11]=a[14];
    updates out[12]=a[3];
    updates out[13]=a[7];
    updates out[14]=a[11];
    updates out[15]=a[15];
    ensures result==0;
}
proc transpose4 implements Transpose4 {
    [a,out] out[0]=a[0];
    [a,out] out[1]=a[4];
    [a,out] out[2]=a[8];
    [a,out] out[3]=a[12];
    [a,out] out[4]=a[1];
    [a,out] out[5]=a[5];
    [a,out] out[6]=a[9];
    [a,out] out[7]=a[13];
    [a,out] out[8]=a[2];
    [a,out] out[9]=a[6];
    [a,out] out[10]=a[10];
    [a,out] out[11]=a[14];
    [a,out] out[12]=a[3];
    [a,out] out[13]=a[7];
    [a,out] out[14]=a[11];
    [a,out] out[15]=a[15];
    [] return 0;
}

intent Apply4<i64>(a[16]:-1.0e20..1.0e20,v[4]:-1.0e20..1.0e20,out[4]:-5.0e40..5.0e40) -> 0..0 {
    uses [];
    updates out[0]=a[0]*v[0]+a[1]*v[1]+a[2]*v[2]+a[3]*v[3];
    updates out[1]=a[4]*v[0]+a[5]*v[1]+a[6]*v[2]+a[7]*v[3];
    updates out[2]=a[8]*v[0]+a[9]*v[1]+a[10]*v[2]+a[11]*v[3];
    updates out[3]=a[12]*v[0]+a[13]*v[1]+a[14]*v[2]+a[15]*v[3];
    ensures result==0;
}
proc apply4 implements Apply4 {
    [a,v,out] out[0]=a[0]*v[0]+a[1]*v[1]+a[2]*v[2]+a[3]*v[3];
    [a,v,out] out[1]=a[4]*v[0]+a[5]*v[1]+a[6]*v[2]+a[7]*v[3];
    [a,v,out] out[2]=a[8]*v[0]+a[9]*v[1]+a[10]*v[2]+a[11]*v[3];
    [a,v,out] out[3]=a[12]*v[0]+a[13]*v[1]+a[14]*v[2]+a[15]*v[3];
    [] return 0;
}

// Store only the first three rows of an affine 4 by 4 matrix.
// The implicit last row is [0,0,0,1]. A general matrix uses all four.

intent Mul4Row<i64>(row[4]:-1.0e8..1.0e8,b[16]:-1.0e8..1.0e8,out[4]:-5.0e16..5.0e16) -> 0..0 {
    uses [];
    updates out[0]=row[0]*b[0]+row[1]*b[4]+row[2]*b[8]+row[3]*b[12];
    updates out[1]=row[0]*b[1]+row[1]*b[5]+row[2]*b[9]+row[3]*b[13];
    updates out[2]=row[0]*b[2]+row[1]*b[6]+row[2]*b[10]+row[3]*b[14];
    updates out[3]=row[0]*b[3]+row[1]*b[7]+row[2]*b[11]+row[3]*b[15];
    ensures result==0;
}
proc mul4Row implements Mul4Row {
    [row,b,out] out[0]=row[0]*b[0]+row[1]*b[4]+row[2]*b[8]+row[3]*b[12];
    [row,b,out] out[1]=row[0]*b[1]+row[1]*b[5]+row[2]*b[9]+row[3]*b[13];
    [row,b,out] out[2]=row[0]*b[2]+row[1]*b[6]+row[2]*b[10]+row[3]*b[14];
    [row,b,out] out[3]=row[0]*b[3]+row[1]*b[7]+row[2]*b[11]+row[3]*b[15];
    [] return 0;
}

intent Affine4<i64>(a[12]:-1.0e20..1.0e20,out[16]:-1.0e20..1.0e20) -> 0..0 {
    uses [];
    updates out[0]=a[0];
    updates out[1]=a[1];
    updates out[2]=a[2];
    updates out[3]=a[3];
    updates out[4]=a[4];
    updates out[5]=a[5];
    updates out[6]=a[6];
    updates out[7]=a[7];
    updates out[8]=a[8];
    updates out[9]=a[9];
    updates out[10]=a[10];
    updates out[11]=a[11];
    updates out[12]=0.0;
    updates out[13]=0.0;
    updates out[14]=0.0;
    updates out[15]=1.0;
    ensures result==0;
}
proc affine4 implements Affine4 {
    [a,out] out[0]=a[0];
    [a,out] out[1]=a[1];
    [a,out] out[2]=a[2];
    [a,out] out[3]=a[3];
    [a,out] out[4]=a[4];
    [a,out] out[5]=a[5];
    [a,out] out[6]=a[6];
    [a,out] out[7]=a[7];
    [a,out] out[8]=a[8];
    [a,out] out[9]=a[9];
    [a,out] out[10]=a[10];
    [a,out] out[11]=a[11];
    [out] out[12]=0.0;
    [out] out[13]=0.0;
    [out] out[14]=0.0;
    [out] out[15]=1.0;
    [] return 0;
}

intent Translation<i64>(v[3]:-1.0e5..1.0e5,out[12]:-1.0e5..1.0e5) -> 0..0 {
    uses [];
    updates out[0]=1.0;
    updates out[1]=0.0;
    updates out[2]=0.0;
    updates out[3]=v[0];
    updates out[4]=0.0;
    updates out[5]=1.0;
    updates out[6]=0.0;
    updates out[7]=v[1];
    updates out[8]=0.0;
    updates out[9]=0.0;
    updates out[10]=1.0;
    updates out[11]=v[2];
    ensures result==0;
}
proc translation implements Translation {
    [out] out[0]=1.0;
    [out] out[1]=0.0;
    [out] out[2]=0.0;
    [v,out] out[3]=v[0];
    [out] out[4]=0.0;
    [out] out[5]=1.0;
    [out] out[6]=0.0;
    [v,out] out[7]=v[1];
    [out] out[8]=0.0;
    [out] out[9]=0.0;
    [out] out[10]=1.0;
    [v,out] out[11]=v[2];
    [] return 0;
}

intent ComposeAffine<i64>(a[12]:-1.0e5..1.0e5,b[12]:-1.0e5..1.0e5,out[12]:-5.0e10..5.0e10) -> 0..0 {
    uses [];
    updates out[0]=a[0]*b[0]+a[1]*b[4]+a[2]*b[8];
    updates out[1]=a[0]*b[1]+a[1]*b[5]+a[2]*b[9];
    updates out[2]=a[0]*b[2]+a[1]*b[6]+a[2]*b[10];
    updates out[3]=a[0]*b[3]+a[1]*b[7]+a[2]*b[11]+a[3];
    updates out[4]=a[4]*b[0]+a[5]*b[4]+a[6]*b[8];
    updates out[5]=a[4]*b[1]+a[5]*b[5]+a[6]*b[9];
    updates out[6]=a[4]*b[2]+a[5]*b[6]+a[6]*b[10];
    updates out[7]=a[4]*b[3]+a[5]*b[7]+a[6]*b[11]+a[7];
    updates out[8]=a[8]*b[0]+a[9]*b[4]+a[10]*b[8];
    updates out[9]=a[8]*b[1]+a[9]*b[5]+a[10]*b[9];
    updates out[10]=a[8]*b[2]+a[9]*b[6]+a[10]*b[10];
    updates out[11]=a[8]*b[3]+a[9]*b[7]+a[10]*b[11]+a[11];
    ensures result==0;
}
proc composeAffine implements ComposeAffine {
    [a,b,out] out[0]=a[0]*b[0]+a[1]*b[4]+a[2]*b[8];
    [a,b,out] out[1]=a[0]*b[1]+a[1]*b[5]+a[2]*b[9];
    [a,b,out] out[2]=a[0]*b[2]+a[1]*b[6]+a[2]*b[10];
    [a,b,out] out[3]=a[0]*b[3]+a[1]*b[7]+a[2]*b[11]+a[3];
    [a,b,out] out[4]=a[4]*b[0]+a[5]*b[4]+a[6]*b[8];
    [a,b,out] out[5]=a[4]*b[1]+a[5]*b[5]+a[6]*b[9];
    [a,b,out] out[6]=a[4]*b[2]+a[5]*b[6]+a[6]*b[10];
    [a,b,out] out[7]=a[4]*b[3]+a[5]*b[7]+a[6]*b[11]+a[7];
    [a,b,out] out[8]=a[8]*b[0]+a[9]*b[4]+a[10]*b[8];
    [a,b,out] out[9]=a[8]*b[1]+a[9]*b[5]+a[10]*b[9];
    [a,b,out] out[10]=a[8]*b[2]+a[9]*b[6]+a[10]*b[10];
    [a,b,out] out[11]=a[8]*b[3]+a[9]*b[7]+a[10]*b[11]+a[11];
    [] return 0;
}

intent TransformPoint<i64>(a[12]:-1.0e20..1.0e20,v[3]:-1.0e20..1.0e20,out[3]:-5.0e40..5.0e40) -> 0..0 {
    uses [];
    updates out[0]=a[0]*v[0]+a[1]*v[1]+a[2]*v[2]+a[3];
    updates out[1]=a[4]*v[0]+a[5]*v[1]+a[6]*v[2]+a[7];
    updates out[2]=a[8]*v[0]+a[9]*v[1]+a[10]*v[2]+a[11];
    ensures result==0;
}
proc transformPoint implements TransformPoint {
    [a,v,out] out[0]=a[0]*v[0]+a[1]*v[1]+a[2]*v[2]+a[3];
    [a,v,out] out[1]=a[4]*v[0]+a[5]*v[1]+a[6]*v[2]+a[7];
    [a,v,out] out[2]=a[8]*v[0]+a[9]*v[1]+a[10]*v[2]+a[11];
    [] return 0;
}

intent TransformDirection<i64>(a[12]:-1.0e20..1.0e20,v[3]:-1.0e20..1.0e20,out[3]:-5.0e40..5.0e40) -> 0..0 {
    uses [];
    updates out[0]=a[0]*v[0]+a[1]*v[1]+a[2]*v[2];
    updates out[1]=a[4]*v[0]+a[5]*v[1]+a[6]*v[2];
    updates out[2]=a[8]*v[0]+a[9]*v[1]+a[10]*v[2];
    ensures result==0;
}
proc transformDirection implements TransformDirection {
    [a,v,out] out[0]=a[0]*v[0]+a[1]*v[1]+a[2]*v[2];
    [a,v,out] out[1]=a[4]*v[0]+a[5]*v[1]+a[6]*v[2];
    [a,v,out] out[2]=a[8]*v[0]+a[9]*v[1]+a[10]*v[2];
    [] return 0;
}

// This view accepts the range returned by inverseAffine and the
// transformed point from transformPoint. The formula is unchanged.
intent RestorePoint<i64>(a[12]:-1.0e50..1.0e50,v[3]:-5.0e40..5.0e40,out[3]:-2.0e91..2.0e91) -> 0..0 {
    uses [];
    updates out[0]=a[0]*v[0]+a[1]*v[1]+a[2]*v[2]+a[3];
    updates out[1]=a[4]*v[0]+a[5]*v[1]+a[6]*v[2]+a[7];
    updates out[2]=a[8]*v[0]+a[9]*v[1]+a[10]*v[2]+a[11];
    ensures result==0;
}
proc restorePoint implements RestorePoint {
    [a,v,out] out[0]=a[0]*v[0]+a[1]*v[1]+a[2]*v[2]+a[3];
    [a,v,out] out[1]=a[4]*v[0]+a[5]*v[1]+a[6]*v[2]+a[7];
    [a,v,out] out[2]=a[8]*v[0]+a[9]*v[1]+a[10]*v[2]+a[11];
    [] return 0;
}

intent PerspectiveDivide<i64>(v[4]:-1.0e70..1.0e70,out[3]:-1.1e140..1.1e140) -> 0..1 {
    uses [];
    updates out[0]=v[3]> -1.0e-70 && v[3]<1.0e-70 ? 0.0 : v[0]/v[3];
    updates out[1]=v[3]> -1.0e-70 && v[3]<1.0e-70 ? 0.0 : v[1]/v[3];
    updates out[2]=v[3]> -1.0e-70 && v[3]<1.0e-70 ? 0.0 : v[2]/v[3];
    ensures result==(v[3]> -1.0e-70 && v[3]<1.0e-70 ? 0 : 1);
}
proc perspectiveDivide implements PerspectiveDivide {
    [v,out] out[0]=v[3]> -1.0e-70 && v[3]<1.0e-70 ? 0.0 : v[0]/v[3];
    [v,out] out[1]=v[3]> -1.0e-70 && v[3]<1.0e-70 ? 0.0 : v[1]/v[3];
    [v,out] out[2]=v[3]> -1.0e-70 && v[3]<1.0e-70 ? 0.0 : v[2]/v[3];
    [v] return v[3]> -1.0e-70 && v[3]<1.0e-70 ? 0 : 1;
}
