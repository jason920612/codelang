// Optional Windows AMD64 Direct3D 12 driver. No SDK or external command.
// Interface slots and layouts follow dxgi.h, d3d12.h and d3dcompiler.h.
using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;
using Buffers = CodelangBuffers;

internal sealed partial class CodelangDirectX12 : Buffers.Device, Buffers.Renderer {
    static readonly Guid FactoryId=new Guid("770aae78-f26f-4dba-a829-253c83d1b387"),
        DeviceId=new Guid("189819f1-1db6-4b57-be54-1821339b85f7"),
        QueueId=new Guid("0ec870a6-5d7e-4c22-8cfc-5baae07616ed"),
        FenceId=new Guid("0a753dcf-c4d8-4b91-adf6-be5a60d95a76"),
        ResourceId=new Guid("696442be-a72e-4059-bc79-5b5c98040fad"),
        AllocatorId=new Guid("6102dee4-af59-4b09-b999-b44d73f09b24"),
        ListId=new Guid("5b160d0f-ac1b-4185-8ba8-b3ae42a5a455"),
        RootId=new Guid("c54a6b66-72df-4ee8-8be5-a946a1429214"),
        PipelineId=new Guid("765a30f3-f624-4c6f-a828-ace948622445");
    [StructLayout(LayoutKind.Sequential,CharSet=CharSet.Unicode)] struct Adapter {
        [MarshalAs(UnmanagedType.ByValTStr,SizeConst=128)] public string description;
        public uint vendor,device,subsystem,revision;
        public ulong video,system,shared,luid;
        public uint flags;
    }
    [StructLayout(LayoutKind.Sequential)] struct QueueDesc {
        public uint type,priority,flags,mask;
    }
    [StructLayout(LayoutKind.Sequential)] struct Heap {
        public uint type,page,pool,creation,visible;
    }
    [StructLayout(LayoutKind.Sequential)] struct Resource {
        public uint dimension;
        public ulong alignment,width;
        public uint height;
        public ushort depth,mips;
        public uint format,samples,quality,layout,flags;
    }
    [StructLayout(LayoutKind.Sequential)] struct Range { public nuint begin,end; }
    [StructLayout(LayoutKind.Explicit,Size=32)] struct Parameter {
        // D3D12_ROOT_PARAMETER. Descriptor tables and constants share a union.
        [FieldOffset(0)] public uint type;
        [FieldOffset(8)] public uint count;
        [FieldOffset(16)] public IntPtr ranges;
        [FieldOffset(16)] public uint words;
        [FieldOffset(24)] public uint visibility;
    }
    [StructLayout(LayoutKind.Sequential)] struct Signature {
        public uint count; public IntPtr parameters;
        public uint samplers; public IntPtr staticSamplers;
        public uint flags;
    }
    [StructLayout(LayoutKind.Sequential)] struct Pipeline {
        public IntPtr root,bytecode; public nuint length;
        public uint node; public IntPtr cache; public nuint cacheLength;
        public uint flags;
    }
    [DllImport("dxgi.dll",ExactSpelling=true)]
    [DefaultDllImportSearchPaths(DllImportSearchPath.System32)]
    static extern int CreateDXGIFactory1(in Guid iid,out IntPtr result);
    [DllImport("d3d12.dll",ExactSpelling=true)]
    [DefaultDllImportSearchPaths(DllImportSearchPath.System32)]
    static extern int D3D12CreateDevice(IntPtr adapter,uint level,in Guid iid,out IntPtr result);
    [DllImport("d3d12.dll",ExactSpelling=true)]
    [DefaultDllImportSearchPaths(DllImportSearchPath.System32)]
    static extern int D3D12SerializeRootSignature(in Signature desc,uint version,out IntPtr code,out IntPtr errors);
    [DllImport("d3dcompiler_47.dll",ExactSpelling=true,CharSet=CharSet.Ansi)]
    [DefaultDllImportSearchPaths(DllImportSearchPath.System32)]
    static extern int D3DCompile(byte[] source,nuint size,IntPtr name,IntPtr defines,IntPtr include,
        string entry,string target,uint flags,uint effects,out IntPtr code,out IntPtr errors);

    delegate int EnumAdapters(IntPtr self,uint index,out IntPtr adapter);
    delegate int GetDesc(IntPtr self,out Adapter desc);
    delegate int CreateQueue(IntPtr self,in QueueDesc desc,in Guid iid,out IntPtr result);
    delegate int CreateFence(IntPtr self,ulong value,uint flags,in Guid iid,out IntPtr result);
    delegate int CreateBuffer(IntPtr self,in Heap heap,uint flags,in Resource desc,uint state,
        IntPtr clear,in Guid iid,out IntPtr result);
    delegate int CreateAllocator(IntPtr self,uint type,in Guid iid,out IntPtr result);
    delegate int CreateCommands(IntPtr self,uint node,uint type,IntPtr allocator,IntPtr pipeline,
        in Guid iid,out IntPtr result);
    delegate int CreateRoot(IntPtr self,uint node,IntPtr blob,nuint length,in Guid iid,out IntPtr result);
    delegate int CreatePipeline(IntPtr self,in Pipeline desc,in Guid iid,out IntPtr result);
    delegate IntPtr BlobData(IntPtr self);
    delegate nuint BlobLength(IntPtr self);
    delegate int Map(IntPtr self,uint subresource,in Range read,out IntPtr data);
    delegate void Unmap(IntPtr self,uint subresource,in Range written);
    delegate ulong Address(IntPtr self);
    delegate int Status(IntPtr self);
    delegate int ResetList(IntPtr self,IntPtr allocator,IntPtr pipeline);
    delegate void CopyRegion(IntPtr self,IntPtr dst,ulong offset,IntPtr src,ulong start,ulong bytes);
    delegate void SetRoot(IntPtr self,IntPtr root);
    delegate void SetAddress(IntPtr self,uint index,ulong address);
    delegate void SetConstants(IntPtr self,uint index,uint count,[In] uint[] words,uint offset);
    delegate void Dispatch(IntPtr self,uint x,uint y,uint z);
    delegate void Execute(IntPtr self,uint count,in IntPtr list);
    delegate int Signal(IntPtr self,IntPtr fence,ulong value);
    delegate ulong Completed(IntPtr self);
    delegate int WaitFor(IntPtr self,ulong value,IntPtr handle);

    static T Slot<T>(IntPtr instance,int index) where T : Delegate =>
        Marshal.GetDelegateForFunctionPointer<T>(Marshal.ReadIntPtr(Marshal.ReadIntPtr(instance),8*index));
    static void Release(ref IntPtr value) {
        if (value!=IntPtr.Zero) { Marshal.Release(value); value=IntPtr.Zero; }
    }
    static void Check(int hr,string operation,IntPtr errors=default) {
        if (hr>=0) return;
        string reason="";
        if (errors!=IntPtr.Zero) {
            IntPtr ptr=Slot<BlobData>(errors,3)(errors);
            int count=checked((int)Slot<BlobLength>(errors,4)(errors));
            reason=" "+Marshal.PtrToStringAnsi(ptr,count).TrimEnd('\0');
        }
        throw new InvalidOperationException($"DirectX12 {operation} failed (0x{hr:X8}){reason}");
    }
    static IntPtr Factory() {
        if (!OperatingSystem.IsWindows() || RuntimeInformation.ProcessArchitecture!=Architecture.X64)
            throw new PlatformNotSupportedException("DirectX12 requires Windows AMD64");
        Check(CreateDXGIFactory1(FactoryId,out var result),"CreateDXGIFactory1");
        return result;
    }
    static string Describe(IntPtr adapter) {
        Check(Slot<GetDesc>(adapter,10)(adapter,out var info),"GetDesc1");
        return $"DirectX12 {info.description} vendor=0x{info.vendor:X4} device=0x{info.device:X4} "+
            $"software={(info.flags&2)!=0} dedicatedBytes={info.video} sharedBytes={info.shared}";
    }
    internal static string[] ListDevices() {
        var result=new List<string>();
        var factory=Factory();
        try {
            var next=Slot<EnumAdapters>(factory,12);
            for (uint i=0;;i++) {
                int hr=next(factory,i,out var adapter);
                if (hr==unchecked((int)0x887a0002)) break; // DXGI_ERROR_NOT_FOUND
                Check(hr,"EnumAdapters1");
                try {
                    string desc=Describe(adapter);
                    bool ok=D3D12CreateDevice(adapter,0xb000,DeviceId,out var test)>=0;
                    Release(ref test);
                    result.Add(desc+" featureLevel11="+ok);
                } finally { Release(ref adapter); }
            }
            return result.ToArray();
        } finally { Release(ref factory); }
    }
    readonly Buffers.Entry plan;
    IntPtr device,queue,fence,root,pipeline,second;
    readonly IntPtr[] timelines=new IntPtr[2];
    public string Name { get; }
    internal CodelangDirectX12(int index,byte[] shader,Buffers.Entry plan,bool parallel) {
        if (index<0) throw new ArgumentOutOfRangeException(nameof(index));
        this.plan=plan;
        var factory=Factory();
        IntPtr adapter=default;
        try {
            int hr=Slot<EnumAdapters>(factory,12)(factory,(uint)index,out adapter);
            if (hr==unchecked((int)0x887a0002)) throw new ArgumentOutOfRangeException(nameof(index));
            Check(hr,"EnumAdapters1");
            Name=Describe(adapter);
            Check(D3D12CreateDevice(adapter,0xb000,DeviceId,out device),"CreateDevice");
            Check(Slot<CreateQueue>(device,8)(device,new QueueDesc(),QueueId,out queue),"CreateCommandQueue");
            Check(Slot<CreateFence>(device,36)(device,0,0,FenceId,out fence),"CreateFence");
            if (parallel) {
                Check(Slot<CreateQueue>(device,8)(device,new QueueDesc(),QueueId,out second),"CreateCommandQueue");
                for (int i=0;i<2;i++)
                    Check(Slot<CreateFence>(device,36)(device,0,0,FenceId,out timelines[i]),"CreateFence");
            }
            if (shader!=null) Compute(shader);
        } catch { Dispose(); throw; }
        finally { Release(ref adapter); Release(ref factory); }
    }
    void Compute(byte[] shader) {
        // One root SRV, one root UAV, four b0 constants. No descriptor heap.
        var args=new Parameter[] { new Parameter{type=3},new Parameter{type=4},new Parameter{type=1,words=4} };
        IntPtr blob=default,errors=default;
        var pin=GCHandle.Alloc(args,GCHandleType.Pinned);
        try {
            var signature=new Signature{ count=3,parameters=pin.AddrOfPinnedObject() };
            Check(D3D12SerializeRootSignature(signature,1,out blob,out errors),"SerializeRootSignature",errors);
            Check(Slot<CreateRoot>(device,16)(device,0,Slot<BlobData>(blob,3)(blob),
                Slot<BlobLength>(blob,4)(blob),RootId,out root),"CreateRootSignature");
        } finally { pin.Free(); Release(ref errors); Release(ref blob); }
        try {
            Check(D3DCompile(shader,(nuint)shader.Length,default,default,default,
                "codelang_compute","cs_5_1",0,0,out blob,out errors),"D3DCompile",errors);
            var desc=new Pipeline {root=root,bytecode=Slot<BlobData>(blob,3)(blob),
                length=Slot<BlobLength>(blob,4)(blob)};
            Check(Slot<CreatePipeline>(device,11)(device,desc,PipelineId,out pipeline),"CreateComputePipelineState");
        } finally { Release(ref errors); Release(ref blob); }
    }

    const uint DefaultHeap=1,UploadHeap=2,ReadbackHeap=3;
    IntPtr NewBuffer(int bytes,uint type,bool storage) {
        var heap=new Heap {type=type,creation=1,visible=1};
        var desc=new Resource {dimension=1,width=(ulong)bytes,height=1,depth=1,mips=1,samples=1,
            layout=1,flags=storage ? 4u : 0u};
        // UPLOAD stays GENERIC_READ and READBACK stays COPY_DEST. Default
        // buffers are promoted from COMMON for each independent execution.
        uint state=type==UploadHeap ? 0xac3u : type==ReadbackHeap ? 0x400u : 0u;
        Check(Slot<CreateBuffer>(device,27)(device,heap,0,desc,state,default,ResourceId,out var result),
            "CreateCommittedResource");
        return result;
    }
    sealed class Data : Buffers.Allocation {
        readonly CodelangDirectX12 owner;
        internal IntPtr Resource;
        readonly uint heap;
        internal Data(CodelangDirectX12 owner,int size,bool storage,uint heap=DefaultHeap) {
            this.heap=heap;
            this.owner=owner;
            Size=size;
            Resource=owner.NewBuffer(size,heap,storage);
        }
        internal override void Access(int offset,byte[] data,bool write) {
            if (heap==DefaultHeap) { owner.Transfer(Resource,offset,data,write); return; }
            if (offset!=0 || data.Length!=Size || write!=(heap==UploadHeap))
                throw new InvalidOperationException("Invalid DirectX12 staging access");
            MapStaging(Resource,data,write);
        }
        public override void Dispose() => Release(ref Resource);
    }
    public Buffers.Allocation Allocate(int size,Buffers.Usage role) =>
        new Data(this,size,(role&Buffers.Usage.Storage)!=0);

    // Dedicated async staging resources map directly. Do not insert a
    // second synchronous copy on the private host fence.
    internal Buffers.Allocation AllocateStage(int bytes,bool upload) =>
        new Data(this,bytes,false,upload ? UploadHeap : ReadbackHeap);

    // Keep completed allocator/list pairs for reuse. A driver fence includes
    // synchronous host copies, so public submission numbers have their own FIFO.
    sealed class Commands {
        internal IntPtr allocator,list;
        internal Descriptors textures;
        internal (IntPtr fence,ulong tick) signal;
        internal bool Ready => Progress(signal.fence)>=signal.tick;
        internal void Free() { Release(ref list); Release(ref allocator); textures?.Dispose(); }
    }
    readonly Queue<Commands> commands=new Queue<Commands>();
    readonly Queue<(IntPtr fence,ulong tick)> tickets=new();
    IntPtr staging;
    ulong serial;
    static ulong Progress(IntPtr fence) {
        ulong done=Slot<Completed>(fence,8)(fence);
        if (done==ulong.MaxValue) throw new InvalidOperationException("DirectX12 device removed");
        return done;
    }
    static void Wait((IntPtr fence,ulong tick) signal) {
        var (fence,value)=signal;
        if (Progress(fence)>=value) return;
        Check(Slot<WaitFor>(fence,9)(fence,value,default),"SetEventOnCompletion");
        if (Progress(fence)<value) throw new InvalidOperationException("DirectX12 incomplete fence");
    }
    Commands Begin(bool usePipeline) {
        IntPtr state=usePipeline ? pipeline : default;
        if (commands.Count!=0 && commands.Peek().Ready) {
            var prior=commands.Dequeue();
            commands.Enqueue(prior);
            Check(Slot<Status>(prior.allocator,8)(prior.allocator),"Reset allocator");
            Check(Slot<ResetList>(prior.list,10)(prior.list,prior.allocator,state),"Reset command list");
            return prior;
        }
        var item=new Commands();
        commands.Enqueue(item);
        Check(Slot<CreateAllocator>(device,9)(device,0,AllocatorId,out item.allocator),"CreateCommandAllocator");
        Check(Slot<CreateCommands>(device,12)(device,0,0,item.allocator,state,ListId,out item.list),
            "CreateCommandList");
        return item;
    }
    (IntPtr,ulong) Send(Commands item,Buffers.Order order=default) {
        Check(Slot<Status>(item.list,9)(item.list),"Close command list");
        // Keep one Execute per operation for promotion and decay. A GPU
        // wait joins the other queue without blocking the submitting thread.
        var selected=order.Lane==0 ? queue : second;
        if (order.Wait!=0)
            Check(Slot<Signal>(selected,15)(selected,timelines[1-order.Lane],(ulong)order.Wait),"Queue Wait");
        item.signal=order.Ticket==0 ? (fence,checked(++serial)) : (timelines[order.Lane],(ulong)order.Ticket);
        Slot<Execute>(selected,10)(selected,1,item.list);
        Check(Slot<Signal>(selected,14)(selected,item.signal.fence,item.signal.tick),"Signal");
        return item.signal;
    }
    static void MapStaging(IntPtr staging,byte[] data,bool write) {
        var full=new Range{end=(nuint)data.Length};
        Check(Slot<Map>(staging,8)(staging,0,write ? default : full,out var address),"Map");
        try {
            if (write) Marshal.Copy(data,0,address,data.Length);
            else Marshal.Copy(address,data,0,data.Length);
        } finally { Slot<Unmap>(staging,9)(staging,0,write ? full : default); }
    }
    void Transfer(IntPtr buffer,int offset,byte[] data,bool write) {
        // On failure the sealed queue retains the staging resource until Drain.
        staging=NewBuffer(data.Length,write ? UploadHeap : ReadbackHeap,false);
        if (write) MapStaging(staging,data,true);
        var item=Begin(false);
        var copy=Slot<CopyRegion>(item.list,15);
        if (write) copy(item.list,buffer,(ulong)offset,staging,0,(ulong)data.Length);
        else copy(item.list,staging,0,buffer,(ulong)offset,(ulong)data.Length);
        Wait(Send(item));
        if (!write) MapStaging(staging,data,false);
        Release(ref staging);
    }
    public void Submit(Buffers.Allocation src,int start,Buffers.Allocation dst,int offset,
                       int bytes,int hazards,int groups,Buffers.Order order) {
        var frame=new long[] {0,0,0,0,src.Size,dst.Size,start,offset,bytes,groups,0};
        int status=plan(1,(ulong)frame.Length,frame);
        if (status!=0) throw new ArgumentException("GPU contract rejected DirectX12 command, ABI status "+status);
        var source=((Data)src).Resource;
        var target=((Data)dst).Resource;
        var item=Begin(groups!=0);
        var list=item.list;
        if (groups==0) {
            Slot<CopyRegion>(list,15)(list,target,(ulong)offset,source,(ulong)start,(ulong)bytes);
        } else {
            var bounds=new uint[] {(uint)frame[0],(uint)frame[1],(uint)frame[2],(uint)frame[3]};
            Slot<SetRoot>(list,29)(list,root);
            Slot<SetAddress>(list,39)(list,0,Slot<Address>(source,11)(source));
            Slot<SetAddress>(list,41)(list,1,Slot<Address>(target,11)(target));
            Slot<SetConstants>(list,35)(list,2,4,bounds,0);
            Slot<Dispatch>(list,14)(list,(uint)frame[10],1,1);
        }
        tickets.Enqueue(Send(item,order));
    }
    public bool FinishFirst(bool wait) {
        var wanted=tickets.Peek();
        if (wait) Wait(wanted);
        else if (Progress(wanted.fence)<wanted.tick) return false;
        tickets.Dequeue();
        // Keep two pairs ready for ordinary ping-pong use. A temporary burst
        // must not pin every allocator until the queue is destroyed.
        while (commands.Count>2 && commands.Peek().Ready)
            commands.Dequeue().Free();
        return true;
    }
    public bool Drain() {
        try {
            // Signal again even if an earlier Signal failed after execution.
            ulong last=checked(++serial);
            Check(Slot<Signal>(queue,14)(queue,fence,last),"Drain");
            Wait((fence,last));
            // Reuse the private host fence only after the first signal retired.
            if (second!=0) {
                last=checked(++serial);
                Check(Slot<Signal>(second,14)(second,fence,last),"Drain second queue");
                Wait((fence,last));
            }
            return true;
        } catch (InvalidOperationException) {
            if (Slot<Status>(device,37)(device)<0) return false;
            throw;
        }
    }
    public void Dispose() {
        foreach (var item in commands) item.Free();
        commands.Clear();
        tickets.Clear();
        Release(ref staging);
        samplers?.Dispose();
        Release(ref pipeline);
        Release(ref root);
        Release(ref timelines[0]);
        Release(ref timelines[1]);
        Release(ref second);
        Release(ref fence);
        Release(ref queue);
        Release(ref device);
    }
}
