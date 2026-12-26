// Column-major projection times pitch and yaw. The eye is five units
// away and the near/far planes are at one and nine units.
intent GpuCamera<i64>(sx:0.0..4.0, sy:0.0..4.0, cy:-1.0..1.0, sn:-1.0..1.0,
        cp:-1.0..1.0, sp:-1.0..1.0, matrix[16]:-5.0..5.0) -> 0..0 {
    uses [];
    updates matrix[0]=sx*cy;
    updates matrix[1]=sy*sp*sn;
    updates matrix[2]=1.25*cp*sn;
    updates matrix[3]=cp*sn;
    updates matrix[4]=0.0;
    updates matrix[5]=sy*cp;
    updates matrix[6]=-1.25*sp;
    updates matrix[7]=-sp;
    updates matrix[8]=sx*sn;
    updates matrix[9]=-(sy*sp*cy);
    updates matrix[10]=-(1.25*cp*cy);
    updates matrix[11]=-(cp*cy);
    updates matrix[12]=0.0;
    updates matrix[13]=0.0;
    updates matrix[14]=4.0;
    updates matrix[15]=5.0;
    ensures result==0;
}
proc gpuCamera implements GpuCamera {
    [matrix,sx,cy] matrix[0]=sx*cy;
    [matrix,sy,sp,sn] matrix[1]=sy*sp*sn;
    [matrix,cp,sn] matrix[2]=1.25*cp*sn;
    [matrix,cp,sn] matrix[3]=cp*sn;
    [matrix] matrix[4]=0.0;
    [matrix,sy,cp] matrix[5]=sy*cp;
    [matrix,sp] matrix[6]=-1.25*sp;
    [matrix,sp] matrix[7]=-sp;
    [matrix,sx,sn] matrix[8]=sx*sn;
    [matrix,sy,sp,cy] matrix[9]=-(sy*sp*cy);
    [matrix,cp,cy] matrix[10]=-(1.25*cp*cy);
    [matrix,cp,cy] matrix[11]=-(cp*cy);
    [matrix] matrix[12]=0.0;
    [matrix] matrix[13]=0.0;
    [matrix] matrix[14]=4.0;
    [matrix] matrix[15]=5.0;
    [] return 0;
}
