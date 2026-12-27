// OpenGL 4.3 barrier for the next consumer of a shader storage buffer.
// A buffer update includes a host readback or upload. A compute command
// must bind both ranges to the same active prefix that gpuDispatch sized.
intent GpuGlPlan<i64>(hazards:0..7, bytes:1..2147483647, groups:0..65535,
        blockBytes:0..2147483647, groupLimit:0..2147483647) -> 0..8192 {
    uses [];
    requires groups==0 || (bytes%4==0 && bytes<=blockBytes && groups<=groupLimit &&
        256*(groups-1)<bytes && bytes<=256*groups);
    ensures result==(hazards==0 ? 0 : groups>0 ? 8192 : 512);
}
fn gpuGlPlan implements GpuGlPlan {
    return [hazards,groups] = hazards==0 ? 0 : groups==0 ? 512 : 8192;
}
