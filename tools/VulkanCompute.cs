// Optional Vulkan 1.0 AMD64 compute path. The shader comes from clself.
// One pipeline per queue, one private descriptor set per in-flight dispatch.
using System;
using System.Runtime.InteropServices;

internal sealed partial class CodelangVulkan {
    const uint StorageBuffer=7, ComputeStage=0x20, ComputeBindPoint=1;
    IntPtr setLayout, layout, pipeline;

    [StructLayout(LayoutKind.Sequential)] struct Binding {
        public uint index, kind, count, stages; public IntPtr samplers;
    }
    [StructLayout(LayoutKind.Sequential)] struct SetLayoutInfo {
        public uint type; public IntPtr next; public uint flags, count; public IntPtr bindings;
    }
    [StructLayout(LayoutKind.Sequential)] struct LayoutInfo {
        public uint type; public IntPtr next; public uint flags, count; public IntPtr layouts;
        public uint rangeCount; public IntPtr ranges;
    }
    [StructLayout(LayoutKind.Sequential)] struct ShaderInfo {
        public uint type; public IntPtr next; public uint flags; public ulong size; public IntPtr code;
    }
    [StructLayout(LayoutKind.Sequential)] struct StageInfo {
        public uint type; public IntPtr next; public uint flags, stage; public IntPtr module, name, specialization;
    }
    [StructLayout(LayoutKind.Sequential)] struct PipelineInfo {
        public uint type; public IntPtr next; public uint flags; public StageInfo stage;
        public IntPtr layout, parent; public int index;
    }
    [StructLayout(LayoutKind.Sequential)] struct DescriptorSize {
        public uint kind, count;
    }
    [StructLayout(LayoutKind.Sequential)] struct DescriptorPoolInfo {
        public uint type; public IntPtr next; public uint flags, maxSets, count; public IntPtr sizes;
    }
    [StructLayout(LayoutKind.Sequential)] struct SetInfo {
        public uint type; public IntPtr next, pool; public uint count; public IntPtr layouts;
    }
    [StructLayout(LayoutKind.Sequential)] struct Descriptor {
        public IntPtr buffer; public ulong offset, range;
    }
    [StructLayout(LayoutKind.Sequential)] struct DescriptorWrite {
        public uint type; public IntPtr next, set; public uint binding, element, count, kind;
        public IntPtr image, buffer, view;
    }
    [DllImport(Lib)] static extern int vkCreateDescriptorSetLayout(IntPtr device, in SetLayoutInfo info, IntPtr alloc, out IntPtr value);
    [DllImport(Lib)] static extern void vkDestroyDescriptorSetLayout(IntPtr device, IntPtr value, IntPtr alloc);
    [DllImport(Lib)] static extern int vkCreatePipelineLayout(IntPtr device, in LayoutInfo info, IntPtr alloc, out IntPtr value);
    [DllImport(Lib)] static extern void vkDestroyPipelineLayout(IntPtr device, IntPtr value, IntPtr alloc);
    [DllImport(Lib)] static extern int vkCreateShaderModule(IntPtr device, in ShaderInfo info, IntPtr alloc, out IntPtr module);
    [DllImport(Lib)] static extern void vkDestroyShaderModule(IntPtr device, IntPtr module, IntPtr alloc);
    [DllImport(Lib)] static extern int vkCreateComputePipelines(IntPtr device, IntPtr cache, uint count, in PipelineInfo info, IntPtr alloc, out IntPtr value);
    [DllImport(Lib)] static extern void vkDestroyPipeline(IntPtr device, IntPtr value, IntPtr alloc);
    [DllImport(Lib)] static extern int vkCreateDescriptorPool(IntPtr device, in DescriptorPoolInfo info, IntPtr alloc, out IntPtr value);
    [DllImport(Lib)] static extern void vkDestroyDescriptorPool(IntPtr device, IntPtr value, IntPtr alloc);
    [DllImport(Lib)] static extern int vkAllocateDescriptorSets(IntPtr device, in SetInfo info, out IntPtr value);
    [DllImport(Lib)] static extern void vkUpdateDescriptorSets(IntPtr device, uint count, in DescriptorWrite write, uint copies, IntPtr copy);
    [DllImport(Lib)] static extern void vkCmdBindPipeline(IntPtr cmd, uint bindPoint, IntPtr value);
    [DllImport(Lib)] static extern void vkCmdBindDescriptorSets(IntPtr cmd, uint bindPoint, IntPtr layout, uint first,
        uint count, in IntPtr set, uint offsets, IntPtr dynamicOffsets);
    [DllImport(Lib)] static extern void vkCmdDispatch(IntPtr cmd, uint x, uint y, uint z);

    sealed class Pin : IDisposable {
        GCHandle handle;
        internal Pin(object value) { handle=GCHandle.Alloc(value,GCHandleType.Pinned); }
        internal IntPtr Address => handle.AddrOfPinnedObject();
        public void Dispose() { handle.Free(); }
    }
    void CreatePipeline(byte[] shader) {
        using var bindings=new Pin(new[]{
            new Binding{index=0,kind=StorageBuffer,count=1,stages=ComputeStage},
            new Binding{index=1,kind=StorageBuffer,count=1,stages=ComputeStage}
        });
        var setInfo=new SetLayoutInfo{type=32,count=2,bindings=bindings.Address};
        Check(vkCreateDescriptorSetLayout(device,setInfo,0,out var set),"vkCreateDescriptorSetLayout");
        setLayout=set;
        using var sets=new Pin(set);
        var layoutInfo=new LayoutInfo{type=30,count=1,layouts=sets.Address};
        Check(vkCreatePipelineLayout(device,layoutInfo,0,out var created),"vkCreatePipelineLayout");
        layout=created;
        using var code=new Pin(shader);
        var moduleInfo=new ShaderInfo{type=16,size=(ulong)shader.Length,code=code.Address};
        Check(vkCreateShaderModule(device,moduleInfo,0,out var module),"vkCreateShaderModule");
        try {
            using var name=new Pin(new byte[]{109,97,105,110,0}); // main
            var stage=new StageInfo{type=18,stage=ComputeStage,module=module,name=name.Address};
            var info=new PipelineInfo{type=29,stage=stage,layout=layout,index=-1};
            Check(vkCreateComputePipelines(device,0,1,info,0,out var value),"vkCreateComputePipelines");
            pipeline=value;
        } finally { vkDestroyShaderModule(device,module,0); }
    }
    void DestroyPipeline() {
        if (pipeline!=0) vkDestroyPipeline(device,pipeline,0);
        if (layout!=0) vkDestroyPipelineLayout(device,layout,0);
        if (setLayout!=0) vkDestroyDescriptorSetLayout(device,setLayout,0);
    }
    IntPtr CreateDescriptors() {
        using var size=new Pin(new DescriptorSize{kind=StorageBuffer,count=2});
        var info=new DescriptorPoolInfo{type=33,maxSets=1,count=1,sizes=size.Address};
        Check(vkCreateDescriptorPool(device,info,0,out var value),"vkCreateDescriptorPool");
        return value;
    }
    void Bind(IntPtr set, uint binding, IntPtr buffer, int bytes) {
        using var data=new Pin(new Descriptor{buffer=buffer,range=(ulong)bytes});
        var write=new DescriptorWrite{type=35,set=set,binding=binding,count=1,kind=StorageBuffer,buffer=data.Address};
        vkUpdateDescriptorSets(device,1,write,0,0);
    }
    void Dispatch(IntPtr cmd, IntPtr descriptors, IntPtr src, IntPtr dst, int bytes, int groups) {
        using var layouts=new Pin(setLayout);
        var info=new SetInfo{type=34,pool=descriptors,count=1,layouts=layouts.Address};
        Check(vkAllocateDescriptorSets(device,info,out var set),"vkAllocateDescriptorSets");
        Bind(set,0,src,bytes);
        Bind(set,1,dst,bytes);
        vkCmdBindPipeline(cmd,ComputeBindPoint,pipeline);
        vkCmdBindDescriptorSets(cmd,ComputeBindPoint,layout,0,1,set,0,0);
        vkCmdDispatch(cmd,(uint)groups,1,1);
    }
}
