// Vulkan 1.0 by default, 1.2 with timeline semaphores for two queues.
// ABI definitions follow vulkan_core.h. Use one queue family and one
// persistently mapped HOST_VISIBLE | HOST_COHERENT allocation per buffer.
using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;
using System.Text;
using Buffers = CodelangBuffers;

internal sealed partial class CodelangVulkan : Buffers.Device, Buffers.Renderer {
    const string Lib="codelang-vulkan";
    static CodelangVulkan() {
        if (RuntimeInformation.ProcessArchitecture!=Architecture.X64)
            throw new PlatformNotSupportedException("Vulkan bridge requires AMD64");
        var module=typeof(CodelangVulkan).Assembly;
        var lib=OperatingSystem.IsWindows() ?
            NativeLibrary.Load("vulkan-1.dll",module,DllImportSearchPath.System32) :
            NativeLibrary.Load("libvulkan.so.1");
        NativeLibrary.SetDllImportResolver(module,(name,assembly,path) => name==Lib ? lib : IntPtr.Zero);
    }
    const int FeatureNotPresent=-8, IncompatibleDriver=-9;
    const uint Version12=(1u<<22)|(2u<<12);
    [StructLayout(LayoutKind.Sequential)] struct Application {
        public uint type; public IntPtr next,name; public uint version; public IntPtr engine;
        public uint engineVersion,apiVersion;
    }
    [StructLayout(LayoutKind.Sequential)] struct InstanceInfo {
        public uint type; public IntPtr next; public uint flags; public IntPtr application;
        public uint layers; public IntPtr layerNames; public uint extensions; public IntPtr extensionNames;
    }
    [StructLayout(LayoutKind.Sequential)] struct TimelineFeature {
        public uint type; public IntPtr next; public uint enabled;
    }
    [StructLayout(LayoutKind.Sequential)] struct SemaphoreType {
        public uint type; public IntPtr next; public uint kind; public ulong initial;
    }
    [StructLayout(LayoutKind.Sequential)] struct TimelineSubmit {
        public uint type; public IntPtr next; public uint waits; public IntPtr waitValues;
        public uint signals; public IntPtr signalValues;
    }
    // Only sType is set for command begin and unsignaled fence.
    [StructLayout(LayoutKind.Sequential,Size=64)]
    struct EmptyInfo { public uint type; }
    [StructLayout(LayoutKind.Sequential)] struct QueueInfo {
        public uint type; public IntPtr next; public uint flags, family, count; public IntPtr priority;
    }
    [StructLayout(LayoutKind.Sequential)] struct DeviceInfo {
        public uint type; public IntPtr next; public uint flags, count; public IntPtr queues;
        public uint layers; public IntPtr layerNames; public uint extensions; public IntPtr extensionNames, features;
    }
    [StructLayout(LayoutKind.Sequential)] struct QueueFamily {
        public uint flags, count, timestamp, x, y, z;
    }
    [StructLayout(LayoutKind.Sequential)] struct PoolInfo {
        public uint type; public IntPtr next; public uint flags, family;
    }
    [StructLayout(LayoutKind.Sequential)] struct BufferInfo {
        public uint type; public IntPtr next; public uint flags; public ulong size;
        public uint usage, sharing, count; public IntPtr families;
    }
    [StructLayout(LayoutKind.Sequential)] struct Requirements {
        public ulong size, alignment; public uint types;
    }
    [StructLayout(LayoutKind.Sequential)] struct MemoryInfo {
        public uint type; public IntPtr next; public ulong size; public uint index;
    }
    [StructLayout(LayoutKind.Sequential)] struct CommandInfo {
        public uint type; public IntPtr next, pool; public uint level, count;
    }
    [StructLayout(LayoutKind.Sequential)] struct CopyRegion {
        public ulong source, destination, size;
    }
    [StructLayout(LayoutKind.Sequential)] struct Barrier {
        public uint type; public IntPtr next; public uint from, to, sourceFamily, destinationFamily;
        public IntPtr buffer; public ulong offset, size;
    }
    [StructLayout(LayoutKind.Sequential)] struct SubmitInfo {
        public uint type; public IntPtr next; public uint waits; public IntPtr semaphores, stages;
        public uint count; public IntPtr commands; public uint signals; public IntPtr signalSemaphores;
    }
    [DllImport(Lib)] static extern int vkCreateInstance(in InstanceInfo info, IntPtr alloc, out IntPtr instance);
    [DllImport(Lib)] static extern void vkDestroyInstance(IntPtr instance, IntPtr alloc);
    [DllImport(Lib)] static extern int vkEnumeratePhysicalDevices(IntPtr instance, ref uint count, [Out] IntPtr[] devices);
    [DllImport(Lib)] static extern void vkGetPhysicalDeviceProperties(IntPtr device, [Out] byte[] properties);
    [DllImport(Lib)] static extern void vkGetPhysicalDeviceFeatures(IntPtr device, [Out] uint[] features);
    [DllImport(Lib)] static extern void vkGetPhysicalDeviceMemoryProperties(IntPtr device, [Out] uint[] properties);
    [DllImport(Lib)] static extern void vkGetPhysicalDeviceQueueFamilyProperties(IntPtr device, ref uint count, [Out] QueueFamily[] families);
    [DllImport(Lib)] static extern int vkCreateDevice(IntPtr physical, in DeviceInfo info, IntPtr alloc, out IntPtr device);
    [DllImport(Lib)] static extern int vkCreateSemaphore(IntPtr device,in SemaphoreInfo info,IntPtr alloc,out IntPtr semaphore);
    [DllImport(Lib)] static extern void vkDestroySemaphore(IntPtr device,IntPtr semaphore,IntPtr alloc);
    [StructLayout(LayoutKind.Sequential)] struct SemaphoreInfo {
        public uint type; public IntPtr next; public uint flags;
    }
    [DllImport(Lib)] static extern void vkDestroyDevice(IntPtr device, IntPtr alloc);
    [DllImport(Lib)] static extern void vkGetDeviceQueue(IntPtr device, uint family, uint index, out IntPtr queue);
    [DllImport(Lib)] static extern int vkCreateCommandPool(IntPtr device, in PoolInfo info, IntPtr alloc, out IntPtr pool);
    [DllImport(Lib)] static extern void vkDestroyCommandPool(IntPtr device, IntPtr pool, IntPtr alloc);
    [DllImport(Lib)] static extern int vkCreateBuffer(IntPtr device, in BufferInfo info, IntPtr alloc, out IntPtr buffer);
    [DllImport(Lib)] static extern void vkDestroyBuffer(IntPtr device, IntPtr buffer, IntPtr alloc);
    [DllImport(Lib)] static extern void vkGetBufferMemoryRequirements(IntPtr device, IntPtr buffer, out Requirements requirements);
    [DllImport(Lib)] static extern int vkAllocateMemory(IntPtr device, in MemoryInfo info, IntPtr alloc, out IntPtr memory);
    [DllImport(Lib)] static extern void vkFreeMemory(IntPtr device, IntPtr memory, IntPtr alloc);
    [DllImport(Lib)] static extern int vkBindBufferMemory(IntPtr device, IntPtr buffer, IntPtr memory, ulong offset);
    [DllImport(Lib)] static extern int vkMapMemory(IntPtr device, IntPtr memory, ulong offset, ulong size, uint flags, out IntPtr data);
    [DllImport(Lib)] static extern void vkUnmapMemory(IntPtr device, IntPtr memory);
    [DllImport(Lib)] static extern int vkAllocateCommandBuffers(IntPtr device, in CommandInfo info, out IntPtr command);
    [DllImport(Lib)] static extern void vkFreeCommandBuffers(IntPtr device, IntPtr pool, uint count, in IntPtr command);
    [DllImport(Lib)] static extern int vkBeginCommandBuffer(IntPtr command, in EmptyInfo info);
    [DllImport(Lib)] static extern void vkCmdPipelineBarrier(IntPtr command, uint from, uint to, uint flags,
        uint memoryCount, IntPtr memory, uint bufferCount, in Barrier buffer, uint imageCount, IntPtr images);
    [DllImport(Lib)] static extern void vkCmdCopyBuffer(IntPtr command, IntPtr src, IntPtr dst, uint count, in CopyRegion region);
    [DllImport(Lib)] static extern int vkEndCommandBuffer(IntPtr command);
    [DllImport(Lib)] static extern int vkCreateFence(IntPtr device, in EmptyInfo info, IntPtr alloc, out IntPtr fence);
    [DllImport(Lib)] static extern void vkDestroyFence(IntPtr device, IntPtr fence, IntPtr alloc);
    [DllImport(Lib)] static extern int vkQueueSubmit(IntPtr queue, uint count, in SubmitInfo info, IntPtr fence);
    [DllImport(Lib)] static extern int vkWaitForFences(IntPtr device, uint count, in IntPtr fence, uint all, ulong timeout);
    [DllImport(Lib)] static extern int vkDeviceWaitIdle(IntPtr device);

    static void Check(int result, string op) {
        if (result!=0) throw new InvalidOperationException(op+" returned VkResult "+result);
    }
    sealed class Instance : IDisposable {
        readonly IntPtr handle;
        internal readonly IntPtr[] devices;
        internal readonly bool requested12;
        static int Create(uint version,out IntPtr result) {
            var application=new Application{apiVersion=version};
            var pin=GCHandle.Alloc(application,GCHandleType.Pinned);
            try {
                var info=new InstanceInfo{type=1,application=pin.AddrOfPinnedObject()};
                return vkCreateInstance(info,0,out result);
            } finally { pin.Free(); }
        }
        internal Instance(Buffers.QueueChoice choice=null) {
            requested12=choice?.Requested==true;
            int status=Create(requested12 ? Version12 : 1u<<22,out handle);
            if (status==IncompatibleDriver && requested12 && choice.Flexible) {
                requested12=false;
                status=Create(1u<<22,out handle);
            }
            Check(status,"vkCreateInstance");
            try {
                uint count=0;
                Check(vkEnumeratePhysicalDevices(handle,ref count,null),"vkEnumeratePhysicalDevices");
                devices=new IntPtr[count];
                if (count>0) {
                    Check(vkEnumeratePhysicalDevices(handle,ref count,devices),"vkEnumeratePhysicalDevices");
                    if (count!=devices.Length) throw new InvalidOperationException("Device list changed");
                }
            } catch { Dispose(); throw; }
        }
        public void Dispose() { vkDestroyInstance(handle,0); }
    }
    static string Describe(IntPtr physical) {
        // First five uint32 fields, followed by deviceName[256]. Reserve
        // space for the complete VkPhysicalDeviceProperties, including limits.
        byte[] info=new byte[4096];
        vkGetPhysicalDeviceProperties(physical,info);
        uint api=BitConverter.ToUInt32(info,0);
        int end=Array.IndexOf(info,(byte)0,20,256);
        string name=Encoding.UTF8.GetString(info,20,end<0 ? 256 : end-20);
        return $"{name} vendor=0x{BitConverter.ToUInt32(info,8):X4} device=0x{BitConverter.ToUInt32(info,12):X4} "+
            $"type={BitConverter.ToUInt32(info,16)} Vulkan={(api>>22)&127}.{(api>>12)&1023}.{api&4095} "+
            $"driver={BitConverter.ToUInt32(info,4)}";
    }
    static uint Family(IntPtr physical, bool compute=false, uint queues=1, bool graphics=false) {
        uint count=0;
        vkGetPhysicalDeviceQueueFamilyProperties(physical,ref count,null);
        var families=new QueueFamily[count];
        vkGetPhysicalDeviceQueueFamilyProperties(physical,ref count,families);
        for (uint i=0;i<count;i++)
            if (families[i].count>=queues && (families[i].flags & (graphics ? 1u : compute ? 2u : 7u))!=0) return i;
        return uint.MaxValue;
    }
    static (uint coherent,uint cached,uint local,uint images) MemoryTypes(IntPtr physical) {
        // memoryTypeCount, 32 pairs of flags and heap index, memoryHeapCount,
        // 16 aligned heaps. Only the memory types are used.
        uint[] properties=new uint[130];
        vkGetPhysicalDeviceMemoryProperties(physical,properties);
        uint coherent=0, cached=0, local=0, images=0;
        for (int i=0;i<properties[0];i++) {
            uint flags=properties[1+i*2];
            // Images need DEVICE_LOCAL, excluding lazy and protected allocations.
            if ((flags&0x31)==1) images|=1u<<i;
            if ((flags&6)!=6) continue;
            coherent|=1u<<i;
            if ((flags&8)!=0) cached|=1u<<i;
            if ((flags&1)!=0) local|=1u<<i;
        }
        return (coherent,cached,local,images);
    }
    internal static string[] ListDevices() {
        using var instance=new Instance();
        return Array.ConvertAll(instance.devices,p =>
            $"{Describe(p)} transferQueue={Family(p)!=uint.MaxValue} computeQueue={Family(p,true)!=uint.MaxValue} "+
            $"graphicsQueue={Family(p,graphics:true)!=uint.MaxValue} fullDrawIndexUint32={FullIndices(p)} "+
            $"transferPair={Family(p,false,2)!=uint.MaxValue} computePair={Family(p,true,2)!=uint.MaxValue} coherent={MemoryTypes(p).coherent!=0}");
    }

    readonly Instance instance;
    readonly IntPtr device, queue, second, pool;
    readonly IntPtr[] timelines=new IntPtr[2];
    readonly (uint coherent,uint cached,uint local,uint images) memoryTypes;
    public string Name { get; }
    static bool FullIndices(IntPtr physical) {
        var features=new uint[64];
        vkGetPhysicalDeviceFeatures(physical,features);
        return features[1]!=0;
    }
    static int OpenDevice(IntPtr physical,uint family,bool parallel,bool fullIndices,out IntPtr handle) {
        var priority=GCHandle.Alloc(new float[]{1,1},GCHandleType.Pinned);
        GCHandle queues=default,feature=default,enabled=default;
        try {
            var info=new QueueInfo{type=2,family=family,count=parallel ? 2u : 1u,priority=priority.AddrOfPinnedObject()};
            queues=GCHandle.Alloc(info,GCHandleType.Pinned);
            var create=new DeviceInfo{type=3,count=1,queues=queues.AddrOfPinnedObject()};
            if (fullIndices) {
                var fields=new uint[64];
                fields[1]=1;
                enabled=GCHandle.Alloc(fields,GCHandleType.Pinned);
                create.features=enabled.AddrOfPinnedObject();
            }
            if (parallel) {
                feature=GCHandle.Alloc(new TimelineFeature{type=1000207000,enabled=1},GCHandleType.Pinned);
                create.next=feature.AddrOfPinnedObject();
            }
            return vkCreateDevice(physical,create,0,out handle);
        } finally {
            if (enabled.IsAllocated) enabled.Free();
            if (feature.IsAllocated) feature.Free();
            if (queues.IsAllocated) queues.Free();
            priority.Free();
        }
    }

    readonly bool graphics;
    internal readonly bool fullIndices;
    readonly IntPtr physical;
    internal CodelangVulkan(int index,byte[] shader,Buffers.QueueChoice choice,bool graphics) {
        this.graphics=graphics;
        if (graphics && shader!=null) throw new ArgumentException("Use a dedicated graphics queue");
        if (graphics) choice.Select(1,false,"Graphics requires one queue");
        instance=new Instance(graphics ? null : choice);
        try {
            if ((uint)index>=instance.devices.Length) throw new ArgumentOutOfRangeException(nameof(index));
            physical=instance.devices[index];
            Name=Describe(physical);
            memoryTypes=MemoryTypes(physical);
            uint family=Family(physical,shader!=null,graphics:graphics);
            if (family==uint.MaxValue) throw new NotSupportedException(graphics ? "Need graphics queue" :
                shader==null ? "Need transfer queue" : "Need compute queue");
            if (memoryTypes.coherent==0) throw new NotSupportedException("Need host coherent memory");
            bool parallel=false;
            if (!graphics && choice.Requested) {
                uint pair=Family(physical,shader!=null,2);
                var info=new byte[4096];
                vkGetPhysicalDeviceProperties(physical,info);
                bool api=instance.requested12 && BitConverter.ToUInt32(info,0)>=Version12;
                string reason=!instance.requested12 ? "vkCreateInstance returned VkResult "+IncompatibleDriver :
                    !api ? "Need Vulkan 1.2 for timeline semaphores" :
                    "Need two suitable queues in one Vulkan queue family";
                parallel=choice.Select(pair==uint.MaxValue ? 1 : 2,api,reason);
                if (parallel) family=pair;
            }
            fullIndices=graphics && FullIndices(physical);
            int result=OpenDevice(physical,family,parallel,fullIndices,out var opened);
            if (parallel && result==FeatureNotPresent) {
                // The timeline semaphore is the only requested optional feature.
                parallel=choice.Select(2,false,"Need Vulkan timeline semaphores");
                result=OpenDevice(physical,family,parallel,fullIndices,out opened);
            }
            Check(result,"vkCreateDevice");
            device=opened;
            vkGetDeviceQueue(device,family,0,out queue);
            if (parallel) {
                vkGetDeviceQueue(device,family,1,out second);
                var type=GCHandle.Alloc(new SemaphoreType{type=1000207002,kind=1},GCHandleType.Pinned);
                try {
                    var sem=new SemaphoreInfo{type=9,next=type.AddrOfPinnedObject()};
                    for (int i=0;i<2;i++) {
                        Check(vkCreateSemaphore(device,sem,0,out var handle),"vkCreateSemaphore");
                        timelines[i]=handle;
                    }
                } finally { type.Free(); }
            }
            Check(vkCreateCommandPool(device,new PoolInfo{type=39,family=family},0,out var p),"vkCreateCommandPool");
            pool=p;
            if (shader!=null) CreatePipeline(shader);
        } catch { Dispose(); throw; }
    }

    sealed class Mapped : Buffers.Allocation {
        readonly IntPtr device, memory, data;
        internal readonly IntPtr buffer;
        internal Mapped(IntPtr device, uint coherent, uint preferred, int bytes, Buffers.Usage role) {
            this.device=device;
            var info=new BufferInfo{type=12,size=(ulong)bytes,usage=3|(uint)role};
            Check(vkCreateBuffer(device,info,0,out buffer),"vkCreateBuffer");
            try {
                vkGetBufferMemoryRequirements(device,buffer,out var req);
                Size=checked((long)req.size);
                uint allowed=coherent & req.types;
                if (allowed==0) throw new NotSupportedException("No coherent memory for this buffer");
                if ((allowed & preferred)!=0) allowed &= preferred;
                uint index=0;
                while ((allowed & (1u<<(int)index))==0) index++;
                var alloc=new MemoryInfo{type=5,size=req.size,index=index};
                Check(vkAllocateMemory(device,alloc,0,out var mem),"vkAllocateMemory");
                memory=mem;
                Check(vkBindBufferMemory(device,buffer,memory,0),"vkBindBufferMemory");
                Check(vkMapMemory(device,memory,0,req.size,0,out var address),"vkMapMemory");
                data=address;
            } catch { Dispose(); throw; }
        }
        internal override void Access(int offset, byte[] value, bool write) {
            if (write) Marshal.Copy(value,0,data+offset,value.Length);
            else Marshal.Copy(data+offset,value,0,value.Length);
        }
        public override void Dispose() {
            if (data!=0) vkUnmapMemory(device,memory);
            vkDestroyBuffer(device,buffer,0);
            if (memory!=0) vkFreeMemory(device,memory,0);
        }
    }
    public Buffers.Allocation Allocate(int size, Buffers.Usage role) =>
        new Mapped(device,memoryTypes.coherent,role==Buffers.Usage.Staging ? memoryTypes.cached : memoryTypes.local,size,role);

    const uint Transfer=0x1000, Host=0x4000, Read=0x800, Write=0x1000, HostRead=0x2000;
    const uint Compute=0x800, ShaderRead=0x20, ShaderWrite=0x40;
    static void Sync(IntPtr command, IntPtr buffer, uint sourceStage, uint from, uint targetStage, uint to) {
        var barrier=new Barrier{type=44,from=from,to=to,buffer=buffer,size=ulong.MaxValue,
            sourceFamily=uint.MaxValue,destinationFamily=uint.MaxValue};
        vkCmdPipelineBarrier(command,sourceStage,targetStage,0,0,0,1,barrier,0,0);
    }
    const int DeviceLost=-4;
    sealed class Work {
        internal IntPtr cmd, fence, descriptors;
        internal Mapped staging;
    }
    readonly Queue<Work> pending=new Queue<Work>();
    public void Submit(Buffers.Allocation src, int start, Buffers.Allocation dst, int offset, int bytes, int hazards, int groups, Buffers.Order order) {
        var source=((Mapped)src).buffer;
        var destination=((Mapped)dst).buffer;
        bool compute=pipeline!=0 && !graphics;
        Execute(order,groups==0 ? 0 : -1,(cmd,descriptors,_) => {
            // A partial write can leave earlier data from either stage.
            uint stages=!compute ? Transfer : Transfer|Compute;
            uint reads=!compute ? Read : Read|ShaderRead;
            uint writes=!compute ? Write : Write|ShaderWrite;
            uint stage=groups==0 ? Transfer : Compute;
            uint write=groups==0 ? Write : ShaderWrite;
            if ((hazards&1)!=0) Sync(cmd,source,stages,writes,stage,groups==0 ? Read : ShaderRead);
            uint prior=((hazards&2)!=0 ? reads : 0u) | ((hazards&4)!=0 ? writes : 0u);
            if (prior!=0) Sync(cmd,destination,stages,prior,stage,write);
            if (groups==0) {
                var region=new CopyRegion{source=(ulong)start,destination=(ulong)offset,size=(ulong)bytes};
                vkCmdCopyBuffer(cmd,source,destination,1,region);
            } else {
                Dispatch(cmd,descriptors,source,destination,bytes,groups);
            }
            // Make the result available for a host read after its fence.
            Sync(cmd,destination,stage,write,Host,HostRead);
        });
    }

    // Negative sets means a compute dispatch. A draw uses one set per
    // object. Synchronous image transfers wait on their own fence and
    // never advance the public completion cursor.
    void Execute(Buffers.Order order,int sets,Action<IntPtr,IntPtr,Mapped> record,
            int bytes=0,Action<Mapped> receive=null) {
        pending.EnsureCapacity(pending.Count+1);
        var job=new Work();
        bool submitted=false;
        try {
            var alloc=new CommandInfo{type=40,pool=pool,count=1};
            Check(vkAllocateCommandBuffers(device,alloc,out var cmd),"vkAllocateCommandBuffers");
            job.cmd=cmd;
            if (sets!=0) job.descriptors=sets<0 ? CreateDescriptors() : DrawDescriptors((uint)sets);
            if (bytes!=0) job.staging=(Mapped)Allocate(bytes,Buffers.Usage.Staging);
            Check(vkBeginCommandBuffer(cmd,new EmptyInfo{type=42}),"vkBeginCommandBuffer");
            record(cmd,job.descriptors,job.staging);
            Check(vkEndCommandBuffer(cmd),"vkEndCommandBuffer");
            Check(vkCreateFence(device,new EmptyInfo{type=8},0,out var fence),"vkCreateFence");
            job.fence=fence;
            using var pin=new Pin(cmd);
            var submit=new SubmitInfo{type=4,count=1,commands=pin.Address};
            int result=order.Ticket==0 ? vkQueueSubmit(queue,1,submit,fence) : SubmitParallel(submit,fence,order);
            // Device loss also retains every referenced resource until Drain.
            submitted=result==0 || result==DeviceLost;
            Check(result,"vkQueueSubmit");
            if (bytes!=0) {
                Check(vkWaitForFences(device,1,fence,1,ulong.MaxValue),"vkWaitForFences(image)");
                submitted=false;
                receive?.Invoke(job.staging);
            }
        } finally {
            if (submitted) pending.Enqueue(job);
            else Release(job);
        }
    }
    int SubmitParallel(SubmitInfo submit,IntPtr fence,Buffers.Order order) {
        // AMD64 non-dispatchable handles and timeline values are 64 bits.
        // A timeline signal covers all earlier commands on the same queue.
        const ulong AllCommands=0x10000;
        int lane=order.Lane;
        var fields=new ulong[]{(ulong)timelines[1-lane],(ulong)timelines[lane],
            (ulong)order.Wait,(ulong)order.Ticket,AllCommands};
        var data=GCHandle.Alloc(fields,GCHandleType.Pinned);
        try {
            IntPtr start=data.AddrOfPinnedObject();
            submit.signals=1;
            submit.signalSemaphores=start+8;
            if (order.Wait!=0) {
                submit.waits=1;
                submit.semaphores=start;
                submit.stages=start+32;
            }
            var timeline=new TimelineSubmit{type=1000207003,waits=submit.waits,waitValues=start+16,
                signals=1,signalValues=start+24};
            var pin=GCHandle.Alloc(timeline,GCHandleType.Pinned);
            try {
                submit.next=pin.AddrOfPinnedObject();
                return vkQueueSubmit(lane==0 ? queue : second,1,submit,fence);
            } finally { pin.Free(); }
        } finally { data.Free(); }
    }
    void Release(Work job) {
        if (job.fence!=0) vkDestroyFence(device,job.fence,0);
        if (job.cmd!=0) vkFreeCommandBuffers(device,pool,1,job.cmd);
        if (job.descriptors!=0) vkDestroyDescriptorPool(device,job.descriptors,0);
        job.staging?.Dispose();
    }
    public bool FinishFirst(bool wait) {
        var job=pending.Peek();
        int result=vkWaitForFences(device,1,job.fence,1,wait ? ulong.MaxValue : 0);
        if (!wait && result==2) return false;
        Check(result,"vkWaitForFences");
        Release(pending.Dequeue());
        return true;
    }
    public bool Drain() {
        int result=vkDeviceWaitIdle(device);
        if (result!=DeviceLost) Check(result,"vkDeviceWaitIdle");
        while (pending.Count>0) Release(pending.Dequeue());
        return result==0;
    }
    public void Dispose() {
        foreach (var semaphore in timelines)
            if (semaphore!=0) vkDestroySemaphore(device,semaphore,0);
        if (pool!=0) vkDestroyCommandPool(device,pool,0);
        DestroyPipeline();
        DestroyGraphics();
        if (device!=0) vkDestroyDevice(device,0);
        instance.Dispose();
    }
}
