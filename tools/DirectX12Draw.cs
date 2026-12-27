// Direct3D 12 offscreen graphics on the same DIRECT queue and fence as
// buffer copies. Only the Windows AMD64 ABI is supported by this driver.
using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;
using System.Text;
using Buffers = CodelangBuffers;

internal sealed partial class CodelangDirectX12 {
    static readonly Guid DescriptorHeapId=new Guid("8efb471d-616c-4f49-90f7-127bb763fa51");
    const uint Rgba8=28, Depth32=40, RenderTarget=4, DepthWrite=16, PixelRead=128;
    const uint Views=0, SamplerHeap=1, Rtv=2, Dsv=3;
    Buffers.Entry imagePlan,footprint;
    Descriptors samplers;
    readonly Buffers.Sampler[] handles=new Buffers.Sampler[18];

    [StructLayout(LayoutKind.Sequential)] struct HeapDesc {
        public uint type,count,flags,node;
    }
    [StructLayout(LayoutKind.Sequential)] struct SamplerDesc {
        public uint filter,u,v,w;
        public float bias;
        public uint anisotropy,comparison;
        public float r,g,b,a,minLod,maxLod;
    }
    delegate int CreateHeap(IntPtr self,in HeapDesc desc,in Guid iid,out IntPtr heap);
    delegate uint Increment(IntPtr self,uint type);
    // The Windows C++ ABI returns these handle structs via a result pointer.
    delegate IntPtr HeapStart(IntPtr self,out ulong handle);
    delegate void CreateView(IntPtr self,IntPtr resource,IntPtr desc,ulong handle);
    delegate void CreateSampler(IntPtr self,in SamplerDesc desc,ulong handle);

    sealed class Descriptors : IDisposable {
        internal IntPtr heap;
        internal readonly int count;
        readonly ulong cpu,gpu;
        readonly uint stride;
        internal Descriptors(IntPtr device,uint type,int count) {
            this.count=count;
            bool visible=type==Views || type==SamplerHeap;
            var desc=new HeapDesc{type=type,count=checked((uint)count),flags=visible ? 1u : 0u};
            Check(Slot<CreateHeap>(device,14)(device,desc,DescriptorHeapId,out heap),"CreateDescriptorHeap");
            try {
                stride=Slot<Increment>(device,15)(device,type);
                Slot<HeapStart>(heap,9)(heap,out cpu);
                if (visible) Slot<HeapStart>(heap,10)(heap,out gpu);
                if (stride==0 || cpu==0 || (visible && gpu==0))
                    throw new InvalidOperationException("Invalid DirectX12 descriptor heap");
            } catch { Dispose(); throw; }
        }
        ulong Handle(ulong start,int index) {
            if (start==0 || (uint)index>=(uint)count) throw new ArgumentOutOfRangeException(nameof(index));
            return checked(start+(ulong)index*stride);
        }
        internal ulong Cpu(int index=0) => Handle(cpu,index);
        internal ulong Gpu(int index) => Handle(gpu,index);
        public void Dispose() => Release(ref heap);
    }
    public bool Owns(Buffers.Sampler sampler) => handles[sampler.slot]==sampler;
    public Buffers.Sampler GetSampler(int slot,int filter,int u,int v) {
        if (handles[slot]!=null) return handles[slot];
        var desc=new SamplerDesc{filter=(uint)filter,u=(uint)u,v=(uint)v,w=1,anisotropy=1,comparison=8};
        Slot<CreateSampler>(device,22)(device,desc,samplers.Cpu(slot));
        return handles[slot]=new Buffers.Sampler(slot,0);
    }

    // Only the color surface is transferred. A placed footprint starts
    // at offset zero of a dedicated buffer. Subresource index is also zero.
    [StructLayout(LayoutKind.Sequential)] struct CopyLocation {
        public IntPtr resource;
        public uint type;
        public ulong offset;
        public uint format,width,height,depth,pitch;
    }
    [StructLayout(LayoutKind.Sequential)] struct Barrier {
        public uint type,flags;
        public IntPtr resource;
        public uint subresource,before,after;
    }
    delegate void CopyTexture(IntPtr self,in CopyLocation dst,uint x,uint y,uint z,
        in CopyLocation src,IntPtr box);
    delegate void Barriers(IntPtr self,uint count,in Barrier barrier);

    IntPtr Plane(int width,int height,bool target,bool depth) {
        var heap=new Heap{type=DefaultHeap,creation=1,visible=1};
        var desc=new Resource{dimension=3,width=(ulong)width,height=(uint)height,depth=1,mips=1,
            format=depth ? Depth32 : Rgba8,samples=1,flags=depth ? 2u : target ? 1u : 0u};
        uint state=depth ? DepthWrite : target ? RenderTarget : PixelRead;
        Check(Slot<CreateBuffer>(device,27)(device,heap,0,desc,state,default,ResourceId,out var result),
            "CreateCommittedResource(image)");
        return result;
    }
    sealed class Image : Buffers.Allocation {
        readonly CodelangDirectX12 owner;
        readonly int width,height;
        internal IntPtr color;
        IntPtr depth;
        internal readonly Descriptors rtv,dsv;
        internal Image(CodelangDirectX12 owner,int width,int height,bool target) {
            this.owner=owner; this.width=width; this.height=height;
            Size=checked(width*height*(target ? 8 : 4));
            color=owner.Plane(width,height,target,false);
            if (!target) return;
            try {
                depth=owner.Plane(width,height,true,true);
                rtv=new Descriptors(owner.device,Rtv,1);
                dsv=new Descriptors(owner.device,Dsv,1);
                Slot<CreateView>(owner.device,20)(owner.device,color,default,rtv.Cpu());
                Slot<CreateView>(owner.device,21)(owner.device,depth,default,dsv.Cpu());
            } catch { Dispose(); throw; }
        }
        internal override void Access(int offset,byte[] data,bool write) {
            if (offset!=0) throw new InvalidOperationException("Invalid image offset");
            TransferPixels(0,0,width,height,data,write,write);
        }
        internal void TransferPixels(int x,int y,int w,int h,byte[] data,bool write,bool initial) {
            if (x<0 || y<0 || w<1 || h<1 || w>width-x || h>height-y || data.Length!=w*h*4)
                throw new InvalidOperationException("Invalid image region");
            long[] states={0,0,depth!=0 ? 1 : 0,write ? 1 : 0,initial ? 1 : 0,w==width && h==height ? 1 : 0,0};
            long[] layout={0,w,h,0};
            if (owner.imagePlan(1,7,states)!=0 || states[6]!=1 || owner.footprint(1,4,layout)!=0)
                throw new InvalidOperationException("GPU contract rejected DirectX12 image transfer");
            int pitch=checked((int)layout[0]), size=checked((int)layout[3]);
            owner.CopyPixels(color,x,y,w,h,data,write,pitch,size,(uint)states[0],(uint)states[1]);
        }
        public override void Dispose() {
            dsv?.Dispose(); rtv?.Dispose();
            Release(ref depth); Release(ref color);
        }
    }
    public Buffers.Allocation NewImage(int width,int height,bool target) => new Image(this,width,height,target);
    public void Patch(Buffers.Allocation texture,int x,int y,int width,int height,byte[] rgba) =>
        ((Image)texture).TransferPixels(x,y,width,height,rgba,true,false);

    static void MapRows(IntPtr buffer,int pitch,int size,byte[] data,int width,int height,bool write) {
        var full=new Range{end=(nuint)size};
        Check(Slot<Map>(buffer,8)(buffer,0,write ? default : full,out var address),"Map(pixels)");
        try {
            int row=width*4;
            for (int y=0;y<height;y++) {
                if (write) Marshal.Copy(data,y*row,address+y*pitch,row);
                else Marshal.Copy(address+y*pitch,data,y*row,row);
            }
        } finally { Slot<Unmap>(buffer,9)(buffer,0,write ? full : default); }
    }
    void CopyPixels(IntPtr color,int x,int y,int width,int height,byte[] data,bool write,
                    int pitch,int size,uint resting,uint copying) {
        // Guard the unmanaged row offsets at the ABI boundary.
        if (pitch<width*4 || pitch%256!=0 || size!=checked(pitch*height))
            throw new InvalidOperationException("Invalid DirectX12 image footprint");
        // As with host buffer transfers, a failure keeps staging until Drain.
        staging=NewBuffer(size,write ? UploadHeap : ReadbackHeap,false);
        if (write) MapRows(staging,pitch,size,data,width,height,true);
        var commands=Begin(false);
        var list=commands.list;
        var barrier=Slot<Barriers>(list,26);
        var copy=Slot<CopyTexture>(list,16);
        var texture=new CopyLocation{resource=color};
        var buffer=new CopyLocation{resource=staging,type=1,format=Rgba8,width=(uint)width,
            height=(uint)height,depth=1,pitch=(uint)pitch};
        barrier(list,1,new Barrier{resource=color,before=resting,after=copying});
        if (write) copy(list,texture,(uint)x,(uint)y,0,buffer,default);
        else copy(list,buffer,0,0,0,texture,default);
        barrier(list,1,new Barrier{resource=color,before=copying,after=resting});
        Wait(Send(commands));
        if (!write) MapRows(staging,pitch,size,data,width,height,false);
        Release(ref staging);
    }

    // D3D12_GRAPHICS_PIPELINE_STATE_DESC. One RGBA8 attachment and no
    // independent blending. Fields for the other seven slots remain zero.
    [StructLayout(LayoutKind.Sequential)] struct Shader {
        public IntPtr code;
        public nuint bytes;
        internal Shader(IntPtr blob) {
            code=Slot<BlobData>(blob,3)(blob);
            bytes=Slot<BlobLength>(blob,4)(blob);
        }
    }
    [StructLayout(LayoutKind.Sequential)] struct StreamOutput {
        public IntPtr entries;
        public uint count;
        public IntPtr strides;
        public uint buffers,stream;
    }
    [StructLayout(LayoutKind.Sequential,Size=328)] struct Blend {
        public uint coverage,independent,enabled,logic,src,dst,op,srcAlpha,dstAlpha,opAlpha,logicOp,mask;
    }
    [StructLayout(LayoutKind.Sequential)] struct Raster {
        public uint fill,cull,front,depthBias;
        public float clamp,slope;
        public uint clip,multisample,line,count,conservative;
    }
    [StructLayout(LayoutKind.Sequential)] struct Depth {
        public uint test,write,compare,stencil,masks,failF,depthFailF,passF,funcF,failB,depthFailB,passB,funcB;
    }
    [StructLayout(LayoutKind.Sequential)] struct Input {
        public IntPtr semantic;
        public uint index,format,slot,offset,classification,step;
    }
    [StructLayout(LayoutKind.Sequential)] struct InputLayout {
        public IntPtr elements;
        public uint count;
    }
    [StructLayout(LayoutKind.Sequential)] struct GraphicsPipeline {
        public IntPtr signature;
        public Shader vertex,pixel,domain,hull,geometry;
        public StreamOutput stream;
        public Blend blend;
        public uint mask;
        public Raster raster;
        public Depth depth;
        public InputLayout input;
        public uint cut,topology,targets,format,f1,f2,f3,f4,f5,f6,f7,depthFormat,samples,quality,node;
        public IntPtr cache;
        public nuint length;
        public uint flags;
    }
    delegate int CreateGraphics(IntPtr self,in GraphicsPipeline desc,in Guid iid,out IntPtr state);
    sealed class Pin : IDisposable {
        GCHandle pin;
        internal IntPtr Address => pin.AddrOfPinnedObject();
        internal Pin(Array value) => pin=GCHandle.Alloc(value,GCHandleType.Pinned);
        public void Dispose() => pin.Free();
    }
    static IntPtr CompileStage(byte[] source,string entry,string target) {
        IntPtr shader=default,errors=default;
        try {
            Check(D3DCompile(source,(nuint)source.Length,default,default,default,entry,target,0,0,
                out shader,out errors),"D3DCompile("+entry+")",errors);
            return shader;
        } catch { Release(ref shader); throw; }
        finally { Release(ref errors); }
    }
    internal void EnableGraphics(string source,IntPtr image,IntPtr layout) {
        if (second!=0 || pipeline!=0 || root!=0)
            throw new InvalidOperationException("DirectX12 graphics requires one dedicated queue");
        imagePlan=Marshal.GetDelegateForFunctionPointer<Buffers.Entry>(image);
        footprint=Marshal.GetDelegateForFunctionPointer<Buffers.Entry>(layout);
        // b0: 24 words. One pixel-only descriptor table each for t0 and s0.
        using var texture=new Pin(new uint[]{0,1,0,0,0});
        using var sampler=new Pin(new uint[]{3,1,0,0,0});
        using var parameters=new Pin(new Parameter[]{
            new Parameter{type=1,words=24},
            new Parameter{count=1,ranges=texture.Address,visibility=5},
            new Parameter{count=1,ranges=sampler.Address,visibility=5}
        });
        IntPtr blob=0,errors=0;
        try {
            var desc=new Signature{count=3,parameters=parameters.Address,flags=1};
            Check(D3D12SerializeRootSignature(desc,1,out blob,out errors),"SerializeRootSignature(mesh)",errors);
            Check(Slot<CreateRoot>(device,16)(device,0,Slot<BlobData>(blob,3)(blob),
                Slot<BlobLength>(blob,4)(blob),RootId,out root),"CreateRootSignature(mesh)");
        } finally { Release(ref errors); Release(ref blob); }

        using var labels=new Pin(Encoding.ASCII.GetBytes("POSITION\0NORMAL\0TEXCOORD\0"));
        using var input=new Pin(new Input[]{
            new Input{semantic=labels.Address,format=6},
            new Input{semantic=labels.Address+9,format=6,offset=12},
            new Input{semantic=labels.Address+16,format=16,offset=24}
        });
        var code=Encoding.UTF8.GetBytes(source);
        IntPtr vs=0,ps=0;
        try {
            vs=CompileStage(code,"vertexMain","vs_5_1");
            ps=CompileStage(code,"pixelMain","ps_5_1");
            var desc=new GraphicsPipeline{
                signature=root,vertex=new Shader(vs),pixel=new Shader(ps),input=new InputLayout{elements=input.Address,count=3},
                mask=uint.MaxValue,topology=3,targets=1,format=Rgba8,depthFormat=Depth32,samples=1,
                blend=new Blend{src=2,dst=1,op=1,srcAlpha=2,dstAlpha=1,opAlpha=1,logicOp=4,mask=15},
                raster=new Raster{fill=3,cull=1,clip=1},
                depth=new Depth{test=1,write=1,compare=2,masks=65535,
                    failF=1,depthFailF=1,passF=1,funcF=8,failB=1,depthFailB=1,passB=1,funcB=8}
            };
            Check(Slot<CreateGraphics>(device,10)(device,desc,PipelineId,out pipeline),"CreateGraphicsPipelineState");
        } finally { Release(ref ps); Release(ref vs); }
        samplers=new Descriptors(device,SamplerHeap,handles.Length);
    }

    [StructLayout(LayoutKind.Sequential)] struct Viewport {
        public float x,y,width,height,min,max;
    }
    [StructLayout(LayoutKind.Sequential)] struct Rect { public int left,top,right,bottom; }
    [StructLayout(LayoutKind.Sequential)] struct StreamView {
        public ulong address;
        public uint bytes,strideOrFormat;
        internal StreamView(Buffers.Buffer data,uint kind) {
            var resource=((Data)data.Data).Resource;
            address=Slot<Address>(resource,11)(resource);
            bytes=(uint)data.Capacity;
            strideOrFormat=kind;
        }
    }
    delegate void SetViewport(IntPtr self,uint count,in Viewport area);
    delegate void SetScissor(IntPtr self,uint count,in Rect rect);
    delegate void SetTargets(IntPtr self,uint count,in ulong rtv,int contiguous,in ulong dsv);
    delegate void ClearColor(IntPtr self,ulong rtv,[In] float[] color,uint count,IntPtr rectangles);
    delegate void ClearDepth(IntPtr self,ulong dsv,uint flags,float depth,byte stencil,uint count,IntPtr rectangles);
    delegate void SetHeaps(IntPtr self,uint count,[In] IntPtr[] heaps);
    delegate void Topology(IntPtr self,uint topology);
    delegate void SetVertex(IntPtr self,uint slot,uint count,in StreamView vertices);
    delegate void SetIndex(IntPtr self,in StreamView indices);
    delegate void DrawIndexed(IntPtr self,uint count,uint instances,uint first,int offset,uint start);

    public void Draw(Buffers.Frame target,float[] matrix,Buffers.Model[] models) {
        var frame=(Image)target.image.Data;
        // One view per distinct texture, even for models with different samplers.
        var slots=new Dictionary<Buffers.Texture,int>();
        foreach (var model in models) slots.TryAdd(model.texture,slots.Count);
        var item=Begin(true);
        // Begin yields a new command list or one whose last fence has retired.
        // Keep its shader-visible descriptors alive and immutable until then.
        if (item.textures==null || item.textures.count<slots.Count) {
            item.textures?.Dispose();
            item.textures=new Descriptors(device,Views,slots.Count);
        }
        var view=Slot<CreateView>(device,18);
        foreach (var pair in slots)
            view(device,((Image)pair.Key.image.Data).color,default,item.textures.Cpu(pair.Value));
        var list=item.list;
        Slot<SetRoot>(list,30)(list,root);
        Slot<SetHeaps>(list,28)(list,2,new[]{item.textures.heap,samplers.heap});
        Slot<Topology>(list,20)(list,4); // triangle list
        Slot<SetViewport>(list,21)(list,1,new Viewport{width=target.Width,height=target.Height,max=1});
        Slot<SetScissor>(list,22)(list,1,new Rect{right=target.Width,bottom=target.Height});
        ulong color=frame.rtv.Cpu(),depth=frame.dsv.Cpu();
        Slot<SetTargets>(list,46)(list,1,color,0,depth);
        Slot<ClearColor>(list,48)(list,color,new[]{0.039f,0.067f,0.125f,1f},0,default);
        Slot<ClearDepth>(list,47)(list,depth,1,1,0,0,default);

        var table=Slot<SetAddress>(list,32);
        var constants=Slot<SetConstants>(list,36);
        var vertices=Slot<SetVertex>(list,44);
        var indices=Slot<SetIndex>(list,43);
        var draw=Slot<DrawIndexed>(list,13);
        var words=new uint[24];
        Buffer.BlockCopy(matrix,0,words,0,64);
        foreach (var model in models) {
            table(list,1,item.textures.Gpu(slots[model.texture]));
            table(list,2,samplers.Gpu(model.sampler.slot));
            vertices(list,0,1,new StreamView(model.mesh.vertex,32));
            indices(list,new StreamView(model.mesh.index,42)); // R32_UINT
            Buffer.BlockCopy(model.transform,0,words,64,16);
            Buffer.BlockCopy(model.tint,0,words,80,12);
            constants(list,0,24,words,0);
            draw(list,(uint)model.mesh.IndexCount,1,0,0,0);
        }
        tickets.Enqueue(Send(item));
    }
}
