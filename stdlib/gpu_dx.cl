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

// RGBA8 staging reserves a whole number of 256-byte blocks for every
// row, including the last. One fewer block would truncate the row.
intent GpuDxFootprint(pitch[1]:0..16384, width:1..4096, height:1..4096) -> 256..67108864 {
    uses [];
    updates pitch[0]=((width*4+255)/256)*256;
    ensures result==((width*4+255)/256)*256*height;
}
proc gpuDxFootprint implements GpuDxFootprint {
    [width] var row=((width*4+255)/256)*256;
    [row] assert row%256==0;
    [width] var tail=(width*4+255)%256;
    // Thus row - width*4 = 255 - tail is in [0,255].
    [row,tail,width] assert row+tail==width*4+255 && 0<=tail && tail<256;
    [pitch,row] pitch[0]=row;
    [row,height] return row*height;
}

// Keep the same public slot as the OpenGL and Vulkan samplers.
// D3D12 numbers WRAP, MIRROR and CLAMP from 1, in that order.
intent GpuDxSampler(settings[3]:0..21, filter:0..1 @TextureFilter,
        u:0..2 @TextureWrap, v:0..2 @TextureWrap) -> 0..17 {
    uses [];
    updates settings[0]=filter==TextureFilter.Nearest ? 0 : 21;
    updates settings[1]=u==TextureWrap.Repeat ? 1 : u==TextureWrap.Clamp ? 3 : 2;
    updates settings[2]=v==TextureWrap.Repeat ? 1 : v==TextureWrap.Clamp ? 3 : 2;
    ensures result==(filter==TextureFilter.Nearest ? 0 : 9)+
        (u==TextureWrap.Repeat ? 0 : u==TextureWrap.Clamp ? 3 : 6)+
        (v==TextureWrap.Repeat ? 0 : v==TextureWrap.Clamp ? 1 : 2);
}
proc gpuDxSampler implements GpuDxSampler {
    [settings,filter] settings[0]=filter==TextureFilter.Linear ? 21 : 0;
    [settings,u] settings[1]=u==TextureWrap.Clamp ? 3 : u==TextureWrap.Mirror ? 2 : 1;
    [settings,v] settings[2]=v==TextureWrap.Clamp ? 3 : v==TextureWrap.Mirror ? 2 : 1;
    [filter,u,v] return (filter==TextureFilter.Linear ? 9 : 0)+
        (u==TextureWrap.Clamp ? 3 : u==TextureWrap.Mirror ? 6 : 0)+
        (v==TextureWrap.Clamp ? 1 : v==TextureWrap.Mirror ? 2 : 0);
}

// A copy leaves the image in its creation state. Textures need a full
// upload before patches. Render targets only support full readback.
intent GpuDxImage(plan[2]:0..2048, target:0..1, write:0..1, initial:0..1, full:0..1) -> 1..1 {
    uses [];
    requires (write==1 && target==0 && (initial==0 || full==1)) ||
        (write==0 && initial==0 && full==1);
    updates plan[0]=target==1 ? 4 : 128;
    updates plan[1]=write==1 ? 1024 : 2048;
    ensures result==1;
}
proc gpuDxImage implements GpuDxImage {
    [plan,target] plan[0]=target==0 ? 128 : 4;
    [plan,write] plan[1]=write==0 ? 2048 : 1024;
    [] return 1;
}
