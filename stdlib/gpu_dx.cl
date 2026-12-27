// One ExecuteCommandLists per copy or dispatch. Root SRV/UAV bindings
// carry no length, so bind the checked range and both allocation sizes.
// Copy regions are byte-addressed. Dispatches start at the buffer base.
intent GpuDxPlan<i64>(limits[4]:0..2147483647,sourceBytes:1..2147483647,
        targetBytes:1..2147483647,start:0..2147483647,offset:0..2147483647,
        bytes:1..2147483647,groups:0..65535) -> 0..65535 {
    uses [];
    requires start+bytes<=sourceBytes && offset+bytes<=targetBytes &&
        (groups==0 || (start==0 && offset==0 && bytes%4==0 &&
            256*(groups-1)<bytes && bytes<=256*groups));
    updates limits[0]=groups==0 ? 0 : bytes/4;
    updates limits[1]=sourceBytes;
    updates limits[2]=targetBytes;
    updates limits[3]=0;
    ensures result==groups;
}
proc gpuDxPlan implements GpuDxPlan {
    [limits,groups,bytes] limits[0]=groups==0 ? 0 : bytes/4;
    [limits,sourceBytes] limits[1]=sourceBytes;
    [limits,targetBytes] limits[2]=targetBytes;
    [limits] limits[3]=0;
    [groups] return groups;
}
