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

// The Metal transport uses the public filter and wrap order. These are
// wire values, independent of the platform's MTLSamplerAddressMode.
intent GpuMetalSampler(settings[3]:0..2, filter:0..1 @TextureFilter,
        u:0..2 @TextureWrap, v:0..2 @TextureWrap) -> 0..17 {
    uses [];
    updates settings[0]=filter==TextureFilter.Nearest ? 0 : 1;
    updates settings[1]=u==TextureWrap.Repeat ? 0 : u==TextureWrap.Clamp ? 1 : 2;
    updates settings[2]=v==TextureWrap.Repeat ? 0 : v==TextureWrap.Clamp ? 1 : 2;
    ensures result==(filter==TextureFilter.Nearest ? 0 : 9)+
        (u==TextureWrap.Repeat ? 0 : u==TextureWrap.Clamp ? 3 : 6)+
        (v==TextureWrap.Repeat ? 0 : v==TextureWrap.Clamp ? 1 : 2);
}
proc gpuMetalSampler implements GpuMetalSampler {
    [settings,filter] settings[0]=filter==TextureFilter.Linear ? 1 : 0;
    [settings,u] settings[1]=u==TextureWrap.Mirror ? 2 : u==TextureWrap.Clamp ? 1 : 0;
    [settings,v] settings[2]=v==TextureWrap.Mirror ? 2 : v==TextureWrap.Clamp ? 1 : 0;
    [settings] return settings[0]*9+settings[1]*3+settings[2];
}

// A 64-byte camera block precedes count packed 48-byte models.
intent GpuMetalDraw(offset[1]:0..48000016, count:1..1000000, index:0..999999) -> 112..48000064 {
    uses [];
    requires index<count;
    updates offset[0]=64+48*index;
    ensures result==64+48*count && 64+48*index+48<=result;
}
proc gpuMetalDraw implements GpuMetalDraw {
    [offset,index] offset[0]=64+48*index;
    [count,index] var remaining=count-index-1;
    [remaining] assert remaining>=0;
    [offset,remaining] return offset[0]+48+48*remaining;
}
