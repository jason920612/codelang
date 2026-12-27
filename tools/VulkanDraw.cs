// Vulkan 1.0 offscreen rendering for the same mesh stream as OpenGL.
// One graphics queue. Native handles use the AMD64 vulkan_core.h layouts.
using System;
using System.Runtime.InteropServices;
using Buffers = CodelangBuffers;

internal sealed partial class CodelangVulkan {
    const uint Rgba8=37, D24S8=129, D32=126;
    const uint Color=2, Depth=3, Sampled=5, TransferSrc=6, TransferDst=7;
    const uint VertexStage=1, FragmentStage=16, CombinedSampler=1;
    const uint ConstantsBytes=96; // mat4, transform, tint
    IntPtr renderPass;
    uint depthFormat;
    Buffers.Entry imagePlan;
    readonly IntPtr[] samplers=new IntPtr[18];
    readonly Buffers.Sampler[] handles=new Buffers.Sampler[18];

    [StructLayout(LayoutKind.Sequential)] struct Formats { public uint linear, optimal, buffer; }
    [StructLayout(LayoutKind.Sequential)] struct ImageLimits {
        public uint width,height,depth,levels,layers,samples; public ulong size;
    }
    [StructLayout(LayoutKind.Sequential)] struct ImageInfo {
        public uint type; public IntPtr next; public uint flags, kind, format, width, height, depth,
            levels, layers, samples, tiling, usage, sharing, count;
        public IntPtr families; public uint initial;
    }
    [StructLayout(LayoutKind.Sequential)] struct Subresources {
        public uint aspect, mip, levels, layer, layers;
    }
    [StructLayout(LayoutKind.Sequential)] struct ViewInfo {
        public uint type; public IntPtr next; public uint flags; public IntPtr image;
        public uint kind, format, r,g,b,a; public Subresources range;
    }
    [StructLayout(LayoutKind.Sequential)] struct FrameInfo {
        public uint type; public IntPtr next; public uint flags; public IntPtr pass;
        public uint count; public IntPtr views; public uint width,height,layers;
    }
    [StructLayout(LayoutKind.Sequential)] struct ImageBarrier {
        public uint type; public IntPtr next; public uint source,destination,before,after,sourceFamily,destinationFamily;
        public IntPtr image; public Subresources range;
    }
    [StructLayout(LayoutKind.Sequential)] struct PixelRegion {
        public ulong offset; public uint rowLength, imageHeight, aspect, mip, layer, layers;
        public int x,y,z; public uint width,height,depth;
    }
    [StructLayout(LayoutKind.Sequential)] struct SamplerInfo {
        public uint type; public IntPtr next; public uint flags,mag,min,mipmap,u,v,w;
        public float bias; public uint anisotropy; public float maxAnisotropy;
        public uint compare,op; public float minLod,maxLod; public uint border,unnormalized;
    }
    [DllImport(Lib)] static extern void vkGetPhysicalDeviceFormatProperties(IntPtr physical,uint format,out Formats result);
    [DllImport(Lib)] static extern int vkGetPhysicalDeviceImageFormatProperties(IntPtr physical,uint format,
        uint kind,uint tiling,uint usage,uint flags,out ImageLimits result);
    [DllImport(Lib)] static extern int vkCreateImage(IntPtr device,in ImageInfo info,IntPtr alloc,out IntPtr image);
    [DllImport(Lib)] static extern void vkGetImageMemoryRequirements(IntPtr device,IntPtr image,out Requirements requirements);
    [DllImport(Lib)] static extern int vkBindImageMemory(IntPtr device,IntPtr image,IntPtr memory,ulong offset);
    [DllImport(Lib)] static extern int vkCreateImageView(IntPtr device,in ViewInfo info,IntPtr alloc,out IntPtr view);
    [DllImport(Lib)] static extern int vkCreateFramebuffer(IntPtr device,in FrameInfo info,IntPtr alloc,out IntPtr frame);
    [DllImport(Lib)] static extern void vkDestroyFramebuffer(IntPtr device,IntPtr frame,IntPtr alloc);
    [DllImport(Lib)] static extern void vkDestroyImageView(IntPtr device,IntPtr view,IntPtr alloc);
    [DllImport(Lib)] static extern void vkDestroyImage(IntPtr device,IntPtr image,IntPtr alloc);
    [DllImport(Lib)] static extern int vkCreateSampler(IntPtr device,in SamplerInfo info,IntPtr alloc,out IntPtr sampler);
    [DllImport(Lib)] static extern void vkDestroySampler(IntPtr device,IntPtr sampler,IntPtr alloc);
    [DllImport(Lib)] static extern void vkCmdPipelineBarrier(IntPtr cmd,uint src,uint dst,uint flags,
        uint memoryCount,IntPtr memory,uint buffers,IntPtr buffer,uint images,in ImageBarrier image);
    [DllImport(Lib)] static extern void vkCmdCopyBufferToImage(IntPtr cmd,IntPtr src,IntPtr dst,uint layout,uint count,in PixelRegion region);
    [DllImport(Lib)] static extern void vkCmdCopyImageToBuffer(IntPtr cmd,IntPtr src,uint layout,IntPtr dst,uint count,in PixelRegion region);

    sealed class Plane : IDisposable {
        readonly IntPtr device, memory;
        internal readonly IntPtr image, view;
        internal readonly long bytes;
        internal Plane(CodelangVulkan vk,int width,int height,uint format,uint usage) {
            device=vk.device;
            int status=vkGetPhysicalDeviceImageFormatProperties(vk.physical,format,1,0,usage,0,out var limits);
            if (status==-11) throw new NotSupportedException("Unsupported image format and usage");
            Check(status,"vkGetPhysicalDeviceImageFormatProperties");
            if ((uint)width>limits.width || (uint)height>limits.height || (limits.samples&1)==0)
                throw new NotSupportedException("Unsupported single-sample image extent");
            var info=new ImageInfo{type=14,kind=1,format=format,width=(uint)width,height=(uint)height,
                depth=1,levels=1,layers=1,samples=1,usage=usage};
            Check(vkCreateImage(device,info,0,out image),"vkCreateImage");
            try {
                vkGetImageMemoryRequirements(device,image,out var req);
                bytes=checked((long)req.size);
                uint allowed=req.types & vk.memoryTypes.images;
                if (allowed==0) throw new NotSupportedException("No local image memory");
                uint index=0;
                while ((allowed & (1u<<(int)index))==0) index++;
                Check(vkAllocateMemory(device,new MemoryInfo{type=5,size=req.size,index=index},0,out var mem),"vkAllocateMemory(image)");
                memory=mem;
                Check(vkBindImageMemory(device,image,memory,0),"vkBindImageMemory");
                var v=new ViewInfo{type=15,image=image,kind=1,format=format,
                    range=new Subresources{aspect=format==Rgba8 ? 1u : format==D24S8 ? 6u : 2u,levels=1,layers=1}};
                Check(vkCreateImageView(device,v,0,out var created),"vkCreateImageView");
                view=created;
            } catch { Dispose(); throw; }
        }
        public void Dispose() {
            if (view!=0) vkDestroyImageView(device,view,0);
            vkDestroyImage(device,image,0);
            if (memory!=0) vkFreeMemory(device,memory,0);
        }
    }
    sealed class Image : Buffers.Allocation {
        readonly CodelangVulkan vk;
        readonly Plane depth;
        readonly int width,height;
        internal readonly Plane color;
        internal readonly IntPtr frame;
        internal Image(CodelangVulkan vk,int width,int height,bool target) {
            this.vk=vk;
            this.width=width;
            this.height=height;
            // Color target + transfer source, or sampled + both transfers.
            color=new Plane(vk,width,height,Rgba8,target ? 0x11u : 7u);
            Size=color.bytes;
            if (!target) return;
            try {
                depth=new Plane(vk,width,height,vk.depthFormat,0x20);
                Size+=depth.bytes;
                using var views=new Pin(new[]{color.view,depth.view});
                var info=new FrameInfo{type=37,pass=vk.renderPass,count=2,views=views.Address,
                    width=(uint)width,height=(uint)height,layers=1};
                Check(vkCreateFramebuffer(vk.device,info,0,out var fb),"vkCreateFramebuffer");
                frame=fb;
            } catch { Dispose(); throw; }
        }
        internal override void Access(int offset,byte[] data,bool write) {
            if (offset!=0 || (frame!=0 && write)) throw new InvalidOperationException("Invalid image access");
            TransferPixels(0,0,width,height,data,write,write);
        }
        internal void TransferPixels(int x,int y,int w,int h,byte[] data,bool write,bool initial) {
            if (x<0 || y<0 || w<1 || h<1 || w>width-x || h>height-y || data.Length!=w*h*4 ||
                (frame!=0 && write)) throw new InvalidOperationException("Invalid image region");
            var region=new PixelRegion{aspect=1,layers=1,x=x,y=y,width=(uint)w,height=(uint)h,depth=1};
            vk.Execute(default,0,(cmd,_,stage) => {
                if (write) {
                    stage.Access(0,data,true);
                    vk.Transition(cmd,color.image,initial ? 0u : Sampled,TransferDst,w==width && h==height);
                    vkCmdCopyBufferToImage(cmd,stage.buffer,color.image,TransferDst,1,region);
                    vk.Transition(cmd,color.image,TransferDst,Sampled);
                } else {
                    // A completed frame already ended in TRANSFER_SRC_OPTIMAL.
                    if (frame==0) vk.Transition(cmd,color.image,Sampled,TransferSrc);
                    vkCmdCopyImageToBuffer(cmd,color.image,TransferSrc,stage.buffer,1,region);
                    if (frame==0) vk.Transition(cmd,color.image,TransferSrc,Sampled);
                    Sync(cmd,stage.buffer,Transfer,Write,Host,HostRead);
                }
            },data.Length,write ? null : stage => stage.Access(0,data,false));
        }
        public override void Dispose() {
            if (frame!=0) vkDestroyFramebuffer(vk.device,frame,0);
            depth?.Dispose();
            color.Dispose();
        }
    }
    void Transition(IntPtr cmd,IntPtr image,uint before,uint after,bool full=false) {
        long[] args={0,0,0,0,before,after,full ? 1 : 0,0};
        if (imagePlan(1,8,args)!=0 || args[7]!=1) throw new InvalidOperationException("Rejected Vulkan image transition");
        var barrier=new ImageBarrier{type=45,source=(uint)args[2],destination=(uint)args[3],before=before,
            after=after,sourceFamily=uint.MaxValue,destinationFamily=uint.MaxValue,image=image,
            range=new Subresources{aspect=1,levels=1,layers=1}};
        vkCmdPipelineBarrier(cmd,(uint)args[0],(uint)args[1],0,0,0,0,0,1,barrier);
    }
    public Buffers.Allocation NewImage(int width,int height,bool target) => new Image(this,width,height,target);
    public void Patch(Buffers.Allocation texture,int x,int y,int width,int height,byte[] rgba) =>
        ((Image)texture).TransferPixels(x,y,width,height,rgba,true,false);

    public bool Owns(Buffers.Sampler sampler) => handles[sampler.slot]==sampler;
    public Buffers.Sampler GetSampler(int slot,int filter,int u,int v) {
        if (handles[slot]!=null) return handles[slot];
        var info=new SamplerInfo{type=31,min=(uint)filter,mag=(uint)filter,u=(uint)u,v=(uint)v,maxAnisotropy=1};
        var handle=new Buffers.Sampler(slot,0);
        Check(vkCreateSampler(device,info,0,out var sampler),"vkCreateSampler");
        samplers[slot]=sampler;
        return handles[slot]=handle;
    }

    [StructLayout(LayoutKind.Sequential)] struct Attachment {
        public uint flags,format,samples,load,store,stencilLoad,stencilStore,initial,final;
    }
    [StructLayout(LayoutKind.Sequential)] struct Subpass {
        public uint flags,bindPoint,inputs; public IntPtr input;
        public uint colors; public IntPtr color,resolve,depth; public uint preserves; public IntPtr preserve;
    }
    [StructLayout(LayoutKind.Sequential)] struct PassInfo {
        public uint type; public IntPtr next; public uint flags,count; public IntPtr attachments;
        public uint subpasses; public IntPtr subpass; public uint dependencies; public IntPtr dependency;
    }
    [StructLayout(LayoutKind.Sequential)] struct VertexInfo {
        public uint type; public IntPtr next; public uint flags,count; public IntPtr bindings;
        public uint attributes; public IntPtr descriptions;
    }
    [StructLayout(LayoutKind.Sequential)] struct AssemblyInfo {
        public uint type; public IntPtr next; public uint flags,topology,restart;
    }
    [StructLayout(LayoutKind.Sequential)] struct Viewports {
        public uint type; public IntPtr next; public uint flags,count; public IntPtr viewports;
        public uint scissors; public IntPtr rectangles;
    }
    [StructLayout(LayoutKind.Sequential)] struct Raster {
        public uint type; public IntPtr next; public uint flags,clamp,discard,polygon,cull,front,bias;
        public float constant,limit,slope,lineWidth;
    }
    [StructLayout(LayoutKind.Sequential)] struct Sampling {
        public uint type; public IntPtr next; public uint flags,samples,shading; public float minimum;
        public IntPtr mask; public uint coverage,alpha;
    }
    [StructLayout(LayoutKind.Sequential)] struct Stencil {
        public uint fail,pass,depthFail,compare,mask,write,reference;
    }
    [StructLayout(LayoutKind.Sequential)] struct Testing {
        public uint type; public IntPtr next; public uint flags,test,write,compare,bounds,stencil;
        public Stencil front,back; public float min,max;
    }
    [StructLayout(LayoutKind.Sequential)] struct Blend {
        public uint type; public IntPtr next; public uint flags,logic,op,count; public IntPtr attachments;
        public float r,g,b,a;
    }
    [StructLayout(LayoutKind.Sequential)] struct Dynamic {
        public uint type; public IntPtr next; public uint flags,count; public IntPtr states;
    }
    [StructLayout(LayoutKind.Sequential)] struct GraphicsInfo {
        public uint type; public IntPtr next; public uint flags,count;
        public IntPtr stages,vertex,assembly,tessellation,viewport,raster,sampling,testing,blend,dynamicState,layout,pass;
        public uint subpass; public IntPtr parent; public int index;
    }
    [StructLayout(LayoutKind.Sequential)] struct Viewport {
        public float x,y,width,height,min,max;
    }
    [StructLayout(LayoutKind.Sequential)] struct Rect {
        public int x,y; public uint width,height;
    }
    [StructLayout(LayoutKind.Sequential)] struct BeginPass {
        public uint type; public IntPtr next,pass,frame; public Rect area;
        public uint count; public IntPtr clears;
    }
    [StructLayout(LayoutKind.Sequential)] struct TextureInfo {
        public IntPtr sampler,view; public uint layout;
    }
    [DllImport(Lib)] static extern int vkCreateRenderPass(IntPtr device,in PassInfo info,IntPtr alloc,out IntPtr pass);
    [DllImport(Lib)] static extern void vkDestroyRenderPass(IntPtr device,IntPtr pass,IntPtr alloc);
    [DllImport(Lib)] static extern int vkCreateGraphicsPipelines(IntPtr device,IntPtr cache,uint count,in GraphicsInfo info,IntPtr alloc,out IntPtr value);
    [DllImport(Lib)] static extern void vkCmdBeginRenderPass(IntPtr cmd,in BeginPass info,uint contents);
    [DllImport(Lib)] static extern void vkCmdEndRenderPass(IntPtr cmd);
    [DllImport(Lib)] static extern void vkCmdSetViewport(IntPtr cmd,uint first,uint count,in Viewport viewport);
    [DllImport(Lib)] static extern void vkCmdSetScissor(IntPtr cmd,uint first,uint count,in Rect rect);
    [DllImport(Lib)] static extern void vkCmdBindVertexBuffers(IntPtr cmd,uint first,uint count,in IntPtr buffer,in ulong offset);
    [DllImport(Lib)] static extern void vkCmdBindIndexBuffer(IntPtr cmd,IntPtr buffer,ulong offset,uint kind);
    [DllImport(Lib)] static extern void vkCmdPushConstants(IntPtr cmd,IntPtr layout,uint stages,uint start,uint bytes,[In] float[] values);
    [DllImport(Lib)] static extern void vkCmdDrawIndexed(IntPtr cmd,uint indices,uint instances,uint first,int offset,uint firstInstance);

    internal void EnableGraphics(IntPtr barrier,CodelangGpuBuild shaders) {
        if (!graphics || barrier==0 || imagePlan!=null) throw new InvalidOperationException("Need a dedicated Vulkan graphics queue");
        if (shaders==null) throw new ArgumentNullException(nameof(shaders));
        imagePlan=Marshal.GetDelegateForFunctionPointer<Buffers.Entry>(barrier);
        if (memoryTypes.images==0) throw new NotSupportedException("Need device-local image memory");
        vkGetPhysicalDeviceFormatProperties(physical,Rgba8,out var rgba);
        if ((rgba.optimal&0x1081)!=0x1081) throw new NotSupportedException("Need linear RGBA8 sampling and color attachments");
        foreach (uint format in new[]{D24S8,D32}) {
            vkGetPhysicalDeviceFormatProperties(physical,format,out var features);
            if ((features.optimal&0x200)!=0) { depthFormat=format; break; }
        }
        if (depthFormat==0) throw new NotSupportedException("Need D24S8 or D32 depth attachment");
        // Both attachments are cleared on each reuse. The public contract
        // permits reuse only after this frame's last fence was acknowledged.
        using var attachments=new Pin(new[]{
            new Attachment{format=Rgba8,samples=1,load=1,stencilLoad=2,stencilStore=1,final=Color},
            new Attachment{format=depthFormat,samples=1,load=1,store=1,stencilLoad=1,stencilStore=1,final=Depth}
        });
        using var refs=new Pin(new uint[]{0,Color,1,Depth});
        using var subpass=new Pin(new Subpass{colors=1,color=refs.Address,depth=refs.Address+8});
        var pass=new PassInfo{type=38,count=2,attachments=attachments.Address,subpasses=1,subpass=subpass.Address};
        Check(vkCreateRenderPass(device,pass,0,out var rp),"vkCreateRenderPass");
        renderPass=rp;

        using var binding=new Pin(new Binding{kind=CombinedSampler,count=1,stages=FragmentStage});
        var definition=new SetLayoutInfo{type=32,count=1,bindings=binding.Address};
        Check(vkCreateDescriptorSetLayout(device,definition,0,out var set),"vkCreateDescriptorSetLayout(mesh)");
        setLayout=set;
        using var sets=new Pin(set);
        using var constants=new Pin(new uint[]{VertexStage|FragmentStage,0,ConstantsBytes});
        var plan=new LayoutInfo{type=30,count=1,layouts=sets.Address,rangeCount=1,ranges=constants.Address};
        Check(vkCreatePipelineLayout(device,plan,0,out var created),"vkCreatePipelineLayout(mesh)");
        layout=created;
        IntPtr vertex=0,fragment=0;
        try {
            vertex=MeshModule(shaders.Bytes("vertex"));
            fragment=MeshModule(shaders.Bytes("fragment"));
            MeshPipeline(vertex,fragment);
        } finally {
            if (vertex!=0) vkDestroyShaderModule(device,vertex,0);
            if (fragment!=0) vkDestroyShaderModule(device,fragment,0);
        }
    }
    void DestroyGraphics() {
        foreach (var sampler in samplers)
            if (sampler!=0) vkDestroySampler(device,sampler,0);
        if (renderPass!=0) vkDestroyRenderPass(device,renderPass,0);
    }
    IntPtr MeshModule(byte[] bytes) {
        using var code=new Pin(bytes);
        var info=new ShaderInfo{type=16,code=code.Address,size=(ulong)bytes.Length};
        Check(vkCreateShaderModule(device,info,0,out var module),"vkCreateShaderModule(mesh)");
        return module;
    }
    void MeshPipeline(IntPtr vertex,IntPtr fragment) {
        using var name=new Pin(new byte[]{109,97,105,110,0});
        using var stages=new Pin(new[]{
            new StageInfo{type=18,stage=VertexStage,module=vertex,name=name.Address},
            new StageInfo{type=18,stage=FragmentStage,module=fragment,name=name.Address}
        });
        using var stream=new Pin(new uint[]{0,32,0});
        // location, binding, format, offset. vec3 position, vec3 normal, vec2 coordinates.
        using var attributes=new Pin(new uint[]{0,0,106,0, 1,0,106,12, 2,0,103,24});
        using var input=new Pin(new VertexInfo{type=19,count=1,bindings=stream.Address,attributes=3,descriptions=attributes.Address});
        using var assembly=new Pin(new AssemblyInfo{type=20,topology=3});
        using var viewport=new Pin(new Viewports{type=22,count=1,scissors=1});
        using var raster=new Pin(new Raster{type=23,lineWidth=1});
        using var samples=new Pin(new Sampling{type=24,samples=1});
        using var testing=new Pin(new Testing{type=25,test=1,write=1,compare=1,max=1});
        using var write=new Pin(new uint[]{0,0,0,0,0,0,0,15});
        using var blend=new Pin(new Blend{type=26,count=1,attachments=write.Address});
        using var states=new Pin(new uint[]{0,1}); // dynamic viewport and scissor
        using var dynamicState=new Pin(new Dynamic{type=27,count=2,states=states.Address});
        var info=new GraphicsInfo{type=28,count=2,stages=stages.Address,vertex=input.Address,assembly=assembly.Address,
            viewport=viewport.Address,raster=raster.Address,sampling=samples.Address,testing=testing.Address,
            blend=blend.Address,dynamicState=dynamicState.Address,layout=layout,pass=renderPass,index=-1};
        Check(vkCreateGraphicsPipelines(device,0,1,info,0,out var handle),"vkCreateGraphicsPipelines");
        pipeline=handle;
    }
    IntPtr DrawDescriptors(uint count) {
        using var size=new Pin(new DescriptorSize{kind=CombinedSampler,count=count});
        var info=new DescriptorPoolInfo{type=33,maxSets=count,count=1,sizes=size.Address};
        Check(vkCreateDescriptorPool(device,info,0,out var value),"vkCreateDescriptorPool(mesh)");
        return value;
    }
    public void Draw(Buffers.Frame target,float[] matrix,Buffers.Model[] models) {
        var frame=(Image)target.image.Data;
        var area=new Rect{width=(uint)target.Width,height=(uint)target.Height};
        var values=new float[ConstantsBytes/4];
        matrix.CopyTo(values,0);
        Execute(default,models.Length,(cmd,descriptors,_) => {
            using var clear=new Pin(new float[]{0.039f,0.067f,0.125f,1, 1,0,0,0});
            var begin=new BeginPass{type=43,pass=renderPass,frame=frame.frame,area=area,count=2,clears=clear.Address};
            vkCmdBeginRenderPass(cmd,begin,0);
            vkCmdBindPipeline(cmd,0,pipeline);
            vkCmdSetViewport(cmd,0,1,new Viewport{width=area.width,height=area.height,max=1});
            vkCmdSetScissor(cmd,0,1,area);
            using var sets=new Pin(setLayout);
            var info=new SetInfo{type=34,pool=descriptors,count=1,layouts=sets.Address};
            foreach (var model in models) {
                Check(vkAllocateDescriptorSets(device,info,out var set),"vkAllocateDescriptorSets(mesh)");
                var texture=(Image)model.texture.image.Data;
                using var image=new Pin(new TextureInfo{view=texture.color.view,layout=Sampled,sampler=samplers[model.sampler.slot]});
                var binding=new DescriptorWrite{type=35,set=set,kind=CombinedSampler,count=1,image=image.Address};
                vkUpdateDescriptorSets(device,1,binding,0,0);
                vkCmdBindDescriptorSets(cmd,0,layout,0,1,set,0,0);
                vkCmdBindVertexBuffers(cmd,0,1,((Mapped)model.mesh.vertex.Data).buffer,0);
                vkCmdBindIndexBuffer(cmd,((Mapped)model.mesh.index.Data).buffer,0,1);
                model.transform.CopyTo(values,16);
                model.tint.CopyTo(values,20);
                vkCmdPushConstants(cmd,layout,VertexStage|FragmentStage,0,ConstantsBytes,values);
                vkCmdDrawIndexed(cmd,(uint)model.mesh.IndexCount,1,0,0,0);
            }
            vkCmdEndRenderPass(cmd);
            Transition(cmd,frame.color.image,Color,TransferSrc);
        });
    }
}
