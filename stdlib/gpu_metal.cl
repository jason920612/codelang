// Metal queue command words. Blits (7) require word alignment on macOS.
// The byte kernel (8) covers a partial tail or an unaligned offset with
// at most 65535 groups, iterating by the grid width for larger regions.
// An application dispatch (9) binds a lane count and both byte lengths.
intent GpuMetalPlan<i64>(words[4]:0..2147483647,sourceBytes:1..2147483647,
        targetBytes:1..2147483647,start:0..2147483647,offset:0..2147483647,
        bytes:1..2147483647,groups:0..65535) -> 7..9 {
    uses [];
    requires start+bytes<=sourceBytes && offset+bytes<=targetBytes &&
        (groups==0 || (start==0 && offset==0 && bytes%4==0 &&
            256*(groups-1)<bytes && bytes<=256*groups));
    updates words[0]=groups==0 ? start : bytes/4;
    updates words[1]=groups==0 ? offset : sourceBytes;
    updates words[2]=groups==0 ? bytes : targetBytes;
    updates words[3]=groups>0 ? groups : bytes>4194240 ? 65535 : (bytes+63)/64;
    ensures result==(groups>0 ? 9 : start%4==0 && offset%4==0 && bytes%4==0 ? 7 : 8);
}
proc gpuMetalPlan implements GpuMetalPlan {
    [words,groups,start,bytes] words[0]=groups==0 ? start : bytes/4;
    [words,groups,offset,sourceBytes] words[1]=groups==0 ? offset : sourceBytes;
    [words,groups,bytes,targetBytes] words[2]=groups==0 ? bytes : targetBytes;
    [words,groups,bytes] words[3]=groups>0 ? groups : bytes>4194240 ? 65535 : (bytes+63)/64;
    [groups,start,offset,bytes] return groups>0 ? 9 :
        start%4==0 && offset%4==0 && bytes%4==0 ? 7 : 8;
}
