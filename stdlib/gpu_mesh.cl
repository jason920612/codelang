// Position, normal and UV occupy eight float32 words per vertex.
// The host snapshots patches before reducing their unsigned maximum.
// Unchanged indices remain valid because edits never change the vertex count.
intent GpuMeshRange<i64>(vertices:3..67108863, indices:3..536870911,
        stream:0..1 @MeshStream, first:0..536870911, words:1..536870911,
        greatest:0..4294967295, previous:0..2147483647, after:0..2147483647) -> 0..2147483647 {
    uses [];
    requires indices%3==0 && previous==after &&
        (stream==MeshStream.Vertex ? first<vertices && words%8==0 && first*32+words*4<=vertices*32 && greatest==0 :
            first*4+words*4<=indices*4 && greatest<vertices);
    ensures result==(stream==MeshStream.Vertex ? first*32 : first*4) &&
        result+words*4<=2147483647;
}
proc gpuMeshRange implements GpuMeshRange {
    [stream] if (stream==MeshStream.Vertex) { [first] return first*32; }
    [first] return first*4;
}

// A target can be reused after its prior fence. Concurrent frames
// occupy distinct targets. Color and texture storage are both RGBA8.
intent GpuSurface<i64>(width:1..4096, height:1..4096, previous:0..2147483647,
        after:0..2147483647, completed:0..2147483647) -> 4..67108864 {
    uses [];
    requires previous==after && previous<=completed;
    ensures result==width*height*4;
}
fn gpuSurface implements GpuSurface {
    return [width,height] = width*height*4;
}

// Color is RGBA8. A draw target additionally owns one DEPTH24_STENCIL8
// plane, charged on allocation and written on every clear.
intent GpuImageBytes<i64>(width:1..4096, height:1..4096, depth:0..1,
        previous:0..2147483647, after:0..2147483647, completed:0..2147483647) -> 4..134217728 {
    uses [GpuSurface];
    requires previous==after && previous<=completed;
    ensures result==(depth==0 ? width*height*4 : width*height*4*2);
}
proc gpuImageBytes implements GpuImageBytes {
    [gpuSurface,width,height,previous,after,completed] var color=gpuSurface(width,height,previous,after,completed);
    [depth,color] return depth==0 ? color : color*2;
}

// A packed RGBA8 patch addresses a rectangle in an already initialized
// image. The interval checked by gpuHost includes gaps between its rows.
intent GpuTexelRegion<i64>(start[1]:0..67108860, columns:1..4096, rows:1..4096,
        x:0..4095, y:0..4095, width:1..4096, height:1..4096,
        bytes:4..67108864) -> 4..67108864 {
    uses [];
    requires x+width<=columns && y+height<=rows && bytes==width*height*4;
    updates start[0]=(y*columns+x)*4;
    ensures result==((height-1)*columns+width)*4 &&
        (y+height)*columns<=rows*columns && x+width<=columns;
}
proc gpuTexelRegion implements GpuTexelRegion {
    [start,y,columns,x] start[0]=(y*columns+x)*4;
    [height,columns,width] return ((height-1)*columns+width)*4;
}

// The slot is unique for each immutable (filter, U, V) combination.
// OpenGL uses the same non-mipmapped filter for minification and magnification.
intent GpuSampler<i64>(settings[3]:0..65535, filter:0..1 @TextureFilter,
        u:0..2 @TextureWrap, v:0..2 @TextureWrap) -> 0..17 {
    uses [];
    updates settings[0]=filter==TextureFilter.Nearest ? 9728 : 9729;
    updates settings[1]=u==TextureWrap.Repeat ? 10497 : u==TextureWrap.Clamp ? 33071 : 33648;
    updates settings[2]=v==TextureWrap.Repeat ? 10497 : v==TextureWrap.Clamp ? 33071 : 33648;
    ensures result==(filter==TextureFilter.Nearest ? 0 : 9)+
        (u==TextureWrap.Repeat ? 0 : u==TextureWrap.Clamp ? 3 : 6)+
        (v==TextureWrap.Repeat ? 0 : v==TextureWrap.Clamp ? 1 : 2);
}
proc gpuSampler implements GpuSampler {
    [settings,filter] settings[0]=filter==TextureFilter.Nearest ? 9728 : 9729;
    [settings,u] settings[1]=u==TextureWrap.Repeat ? 10497 : u==TextureWrap.Clamp ? 33071 : 33648;
    [settings,v] settings[2]=v==TextureWrap.Repeat ? 10497 : v==TextureWrap.Clamp ? 33071 : 33648;
    [filter,u,v] return (filter==TextureFilter.Nearest ? 0 : 9)+
        (u==TextureWrap.Repeat ? 0 : u==TextureWrap.Clamp ? 3 : 6)+
        (v==TextureWrap.Repeat ? 0 : v==TextureWrap.Clamp ? 1 : 2);
}

// Two triangles in a row-major rectangular grid. The caller provides
// the upper-left index, row stride, vertex count and diagonal choice.
intent GpuQuad<i64>(quad[6]:0..67108862, base:0..67108862, stride:2..67108863,
        vertices:4..67108863, alternate:0..1) -> 6..6 {
    uses [];
    requires base+stride+1<vertices && base%stride<stride-1;
    updates quad[0]=base;
    updates quad[1]=base+1;
    updates quad[2]=alternate==0 ? base+stride+1 : base+stride;
    updates quad[3]=alternate==0 ? base : base+1;
    updates quad[4]=base+stride+1;
    updates quad[5]=base+stride;
    ensures result==6;
}
proc gpuQuad implements GpuQuad {
    [quad,base] quad[0]=base;
    [quad,base] quad[1]=base+1;
    [quad,base,stride,alternate] quad[2]=alternate==0 ? base+stride+1 : base+stride;
    [quad,base,alternate] quad[3]=alternate==0 ? base : base+1;
    [quad,base,stride] quad[4]=base+stride+1;
    [quad,base,stride] quad[5]=base+stride;
    [] return 6;
}

// Quadratic Bezier segment in (radius,height). Keep the outward normal
// unnormalized: (height derivative, -radius derivative) divided by two.
intent GpuCurve<i64>(curve[6]:-4.0..4.0, t:0.0..1.0, ring[4]:-16.0..16.0) -> 0..0 {
    uses [];
    updates ring[0]=(1.0-t)*(1.0-t)*curve[0]+2.0*t*(1.0-t)*curve[2]+t*t*curve[4];
    updates ring[1]=(1.0-t)*(1.0-t)*curve[1]+2.0*t*(1.0-t)*curve[3]+t*t*curve[5];
    updates ring[2]=(1.0-t)*(curve[3]-curve[1])+t*(curve[5]-curve[3]);
    updates ring[3]=(1.0-t)*(curve[0]-curve[2])+t*(curve[2]-curve[4]);
    ensures result==0;
}
proc gpuCurve implements GpuCurve {
    [t] var a=1.0-t;
    [ring,a,t,curve] ring[0]=a*a*curve[0]+2.0*t*a*curve[2]+t*t*curve[4];
    [ring,a,t,curve] ring[1]=a*a*curve[1]+2.0*t*a*curve[3]+t*t*curve[5];
    [ring,a,t,curve] ring[2]=a*(curve[3]-curve[1])+t*(curve[5]-curve[3]);
    [ring,a,t,curve] ring[3]=a*(curve[0]-curve[2])+t*(curve[2]-curve[4]);
    [] return 0;
}

// Revolve a profile around Y. The fraction at each end of the seam
// is distinct while the direction and position are identical.
intent GpuRevolve<i64>(ring[4]:-16.0..16.0, sn:-1.0..1.0, cs:-1.0..1.0,
        u:0.0..1.0, v:0.0..1.0, vertex[8]:-16.0..16.0) -> 0..0 {
    uses [];
    updates vertex[0]=ring[0]*sn;
    updates vertex[1]=ring[1];
    updates vertex[2]=ring[0]*cs;
    updates vertex[3]=ring[2]*sn;
    updates vertex[4]=ring[3];
    updates vertex[5]=ring[2]*cs;
    updates vertex[6]=u;
    updates vertex[7]=v;
    ensures result==0;
}
proc gpuRevolve implements GpuRevolve {
    [vertex,ring,sn] vertex[0]=ring[0]*sn;
    [vertex,ring] vertex[1]=ring[1];
    [vertex,ring,cs] vertex[2]=ring[0]*cs;
    [vertex,ring,sn] vertex[3]=ring[2]*sn;
    [vertex,ring] vertex[4]=ring[3];
    [vertex,ring,cs] vertex[5]=ring[2]*cs;
    [vertex,u] vertex[6]=u;
    [vertex,v] vertex[7]=v;
    [] return 0;
}
