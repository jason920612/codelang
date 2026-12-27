// Without fullDrawIndexUint32 use the guaranteed 24-bit index range.
// GpuMeshRange checks greatest < result on the exact snapshot to upload.
intent GpuVkVertices(vertices:3..67108863, full:0..1) -> 3..67108863 {
    uses [];
    ensures result==(full==1 || vertices<=16777216 ? vertices : 16777216) &&
        result<=vertices && (full==1 || result-1<=16777215);
}
proc gpuVkVertices implements GpuVkVertices {
    [full,vertices] if (full==0 && vertices>16777216) { [] return 16777216; }
    [vertices] return vertices;
}

// Vulkan 1.0, single graphics family. Only the first full upload may
// discard prior contents. Sampling is confined to the fragment stage.
// Each row yields the two stage masks and the two access masks in order.
intent GpuVkBarrier(plan[4]:0..65535, before:0..7, after:0..7, full:0..1) -> 1..1 {
    uses [];
    requires (before==0 && after==7 && full==1) ||
        (before==5 && (after==7 || after==6)) ||
        ((before==6 || before==7) && after==5) || (before==2 && after==6);
    updates plan[0]=before==0 ? 1 : before==2 ? 1024 : before==5 ? 4224 : 4096;
    updates plan[1]=after==5 ? 128 : 4096;
    updates plan[2]=before==0 ? 0 : before==2 ? 256 : before==5 ? 4128 : before==6 ? 2048 : 4096;
    updates plan[3]=after==5 ? 32 : after==6 ? 2048 : 4096;
    ensures result==1;
}
proc gpuVkBarrier implements GpuVkBarrier {
    // A partial replacement must preserve earlier, untouched texels.
    // Include earlier transfer writes even when no sampling intervened.
    [plan,before] plan[0]=before==5 ? 4096+128 : before==2 ? 1024 : before==0 ? 1 : 4096;
    [plan,after] plan[1]=after==5 ? 128 : 4096;
    [plan,before] plan[2]=before==5 ? 4096+32 : before==2 ? 256 :
        before==0 ? 0 : before==7 ? 4096 : 2048;
    [plan,after] plan[3]=after==7 ? 4096 : after==6 ? 2048 : 32;
    [] return 1;
}

// The public sampler slots are shared with OpenGL. Vulkan enumerates
// MIRRORED_REPEAT before CLAMP_TO_EDGE, unlike the public TextureWrap.
intent GpuVkSampler(settings[3]:0..2, filter:0..1 @TextureFilter,
        u:0..2 @TextureWrap, v:0..2 @TextureWrap) -> 0..17 {
    uses [];
    updates settings[0]=filter==TextureFilter.Nearest ? 0 : 1;
    updates settings[1]=u==TextureWrap.Repeat ? 0 : u==TextureWrap.Clamp ? 2 : 1;
    updates settings[2]=v==TextureWrap.Repeat ? 0 : v==TextureWrap.Clamp ? 2 : 1;
    ensures result==(filter==TextureFilter.Nearest ? 0 : 9)+
        (u==TextureWrap.Repeat ? 0 : u==TextureWrap.Clamp ? 3 : 6)+
        (v==TextureWrap.Repeat ? 0 : v==TextureWrap.Clamp ? 1 : 2);
}
proc gpuVkSampler implements GpuVkSampler {
    [settings,filter] settings[0]=filter==TextureFilter.Linear ? 1 : 0;
    [settings,u] settings[1]=u==TextureWrap.Clamp ? 2 : u==TextureWrap.Mirror ? 1 : 0;
    [settings,v] settings[2]=v==TextureWrap.Clamp ? 2 : v==TextureWrap.Mirror ? 1 : 0;
    [filter,u,v] return (filter==TextureFilter.Linear ? 9 : 0)+
        (u==TextureWrap.Clamp ? 3 : u==TextureWrap.Mirror ? 6 : 0)+
        (v==TextureWrap.Clamp ? 1 : v==TextureWrap.Mirror ? 2 : 0);
}
