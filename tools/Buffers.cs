// Optional ABI host for stdlib/gpu_access.cl. One ordered public ticket stream.
// Only the verified entries may authorize access or update a buffer's state.
using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;

public sealed partial class CodelangBuffers : IDisposable {
    [Flags] public enum Usage : uint { Staging=0, Uniform=16, Storage=32, Index=64, Vertex=128 }
    public sealed class Buffer {
        internal long[] State = new long[4];
        internal long Odd,Even;
        internal Allocation Data;
        internal bool Retired;
        public Usage Role { get; }
        public int Capacity => (int)State[0];
        public int Initialized => (int)State[1];
        public int LastUse => (int)State[2];
        public int LastWrite => (int)State[3];
        internal Buffer(Usage role) { Role=role; }
    }
    public sealed class Readback {
        internal readonly Buffer Storage;
        public int Ticket { get; }
        internal Readback(Buffer storage,int ticket) { Storage=storage; Ticket=ticket; }
    }
    internal abstract class Allocation : IDisposable {
        internal long Size;
        internal abstract void Access(int offset, byte[] data, bool write);
        public abstract void Dispose();
    }
    // A zero ticket preserves the original single-queue path.
    internal readonly struct Order {
        internal readonly int Ticket, Wait;
        internal int Lane => Ticket==0 ? 0 : (Ticket-1)%2;
        internal Order(int ticket,int wait) {
            if (wait<0 || wait>=ticket || (wait!=0 && wait%2==ticket%2))
                throw new InvalidOperationException("Invalid cross-queue dependency");
            Ticket=ticket;
            Wait=wait;
        }
    }
    internal interface Device : IDisposable {
        string Name { get; }
        Allocation Allocate(int size, Usage role);
        void Submit(Allocation src, int start, Allocation dst, int offset, int bytes, int hazards, int groups, Order order);
        bool FinishFirst(bool wait);
        bool Drain();
    }
    sealed class Ram : Allocation {
        byte[] data;
        internal Ram(int bytes) { data=new byte[bytes]; Size=bytes; }
        internal override void Access(int offset, byte[] value, bool write) {
            if (write) value.CopyTo(data,offset);
            else Array.Copy(data,offset,value,0,value.Length);
        }
        internal Span<byte> Slice(int offset, int bytes) => data.AsSpan(offset,bytes);
        public override void Dispose() { data=null; }
    }
    sealed class Replay : Device {
        public string Name => "CPU replay";
        public Allocation Allocate(int size, Usage role) => new Ram(size);
        // Execute ready work on queue 1 first, even if queue 0 was submitted
        // earlier. This exercises joins without threads or concurrent ABI calls.
        readonly Queue<(Order order,Action run)>[] lanes={new(),new()};
        readonly int[] done=new int[2];
        int retired,issued;
        readonly CpuKernel kernel;
        internal Replay(CpuKernel kernel) { this.kernel=kernel; }
        public void Submit(Allocation src, int start, Allocation dst, int offset, int bytes, int hazards, int groups, Order order) {
            if (order.Ticket==0) { Run(src,start,dst,offset,bytes,groups); return; }
            lanes[order.Lane].Enqueue((order,()=>Run(src,start,dst,offset,bytes,groups)));
            issued=order.Ticket;
        }
        void Run(Allocation src,int start,Allocation dst,int offset,int bytes,int groups) {
            var input=((Ram)src).Slice(start,bytes);
            var output=((Ram)dst).Slice(offset,bytes);
            if (groups==0) input.CopyTo(output);
            else kernel.Apply(MemoryMarshal.Cast<byte,uint>(input),MemoryMarshal.Cast<byte,uint>(output));
        }
        bool Step(int lane) {
            if (!lanes[lane].TryPeek(out var job) || job.order.Wait>done[1-lane]) return false;
            job.run();
            lanes[lane].Dequeue();
            done[lane]=job.order.Ticket;
            return true;
        }
        public bool FinishFirst(bool wait) {
            if (issued==0) return true;
            while (done[retired%2]<=retired)
                if (!Step(1) && !Step(0)) throw new InvalidOperationException("Replay dependency cycle");
            retired++;
            return true;
        }
        public bool Drain() {
            while (retired<issued) FinishFirst(true);
            return true;
        }
        public void Dispose() {}
    }

    internal delegate int Entry(ulong version, ulong slots, [In, Out] long[] frame);
    readonly Entry allocate, host, transfer, dispatch, schedule, budget;
    readonly CpuKernel kernel;
    long capacity,peak;
    readonly Device driver;
    readonly HashSet<Buffer> live = new HashSet<Buffer>();
    readonly List<Buffer> deferred = new List<Buffer>();
    readonly int owner=Environment.CurrentManagedThreadId;
    bool closed, failed;
    public string Name => driver.Name;
    public int Submitted { get; private set; }
    public int Completed { get; private set; }
    public int QueueCount => schedule==null ? 1 : 2;
    public string QueueFallback { get; }
    public int LastQueue { get; private set; }
    public int LastWait { get; private set; }
    public int LastHazards { get; private set; }
    public long AllocatedBytes { get; private set; }
    // Optional requested-capacity budget. Driver padding and unrelated
    // graphics resources are outside the buffer contract.
    public long? BufferBudgetBytes { get; }
    public long? CapacityBytes => budget==null ? null : capacity;
    public long? PeakCapacityBytes => budget==null ? null : peak;
    public long? RemainingBufferBytes => BufferBudgetBytes-capacity;
    public int PendingReleases => deferred.Count;
    public enum Backend { Vulkan, OpenGL, Replay, DirectX12, Metal }
    public static string[] ListDevices() => ListDevices(Backend.Vulkan);
    public static string[] ListDevices(Backend backend) => ListDevices(backend,null);
    public static string[] ListDevices(Backend backend,string[] metalCommand) => backend switch {
        Backend.Vulkan => CodelangVulkan.ListDevices(),
        Backend.OpenGL => CodelangOpenGL.ListDevices(),
        Backend.DirectX12 => CodelangDirectX12.ListDevices(),
        Backend.Metal => CodelangMetal.ListDevices(metalCommand),
        Backend.Replay => new[]{"CPU replay"},
        _ => throw new ArgumentOutOfRangeException(nameof(backend))
    };

    // A choice is made once during device initialization, before any user
    // resources or submissions. A driver error is never a capability report.
    internal sealed class QueueChoice {
        readonly Entry policy;
        internal readonly bool Requested, Flexible;
        internal bool Dual { get; private set; }
        internal string Reason { get; private set; }

        internal QueueChoice(bool requested,IntPtr planner,bool flexible) {
            if (flexible && (!requested || planner==0)) throw new ArgumentException("Missing queue planner");
            Requested=requested;
            Flexible=flexible;
            if (planner!=0) policy=Marshal.GetDelegateForFunctionPointer<Entry>(planner);
        }
        internal bool Select(int available,bool sync,string reason=null) {
            if (!Requested) return false;
            // Legacy direct callers supply only the mandatory scheduler.
            if (policy==null) {
                if (available<2 || !sync) throw new NotSupportedException(reason);
                Dual=true;
                return true;
            }
            long[] frame={available,sync ? 1 : 0,Flexible ? 1 : 2,0};
            if (policy(1,4,frame)!=0) throw new InvalidOperationException("Queue contract rejected capabilities");
            if (frame[3]==0) throw new NotSupportedException(reason);
            if (frame[3]<frame[2] || frame[3]>available || (frame[3]==2 && !sync))
                throw new InvalidOperationException("Invalid queue plan");
            Dual=frame[3]==2;
            Reason=Dual ? null : reason;
            return Dual;
        }
    }

    // The host owns the compiled libraries until Dispose returns.
    public CodelangBuffers(IntPtr allocation, IntPtr cpu, IntPtr gpu, bool replay, int device)
        : this(allocation,cpu,gpu,replay,device,0,0,null) {}
    public CodelangBuffers(IntPtr allocation, IntPtr cpu, IntPtr gpu, bool replay, int device,
            IntPtr geometry, IntPtr reference, byte[] shader)
        : this(allocation,cpu,gpu,replay ? Backend.Replay : Backend.Vulkan,device,geometry,reference,shader,0) {}
    public CodelangBuffers(IntPtr allocation, IntPtr cpu, IntPtr gpu, Backend backend, int device,
            IntPtr geometry, IntPtr reference, byte[] shader, IntPtr glPlan)
        : this(allocation,cpu,gpu,backend,device,geometry,reference,shader,glPlan,0) {}
    public CodelangBuffers(IntPtr allocation, IntPtr cpu, IntPtr gpu, Backend backend, int device,
            IntPtr geometry, IntPtr reference, byte[] shader, IntPtr glPlan, IntPtr dxPlan)
        : this(allocation,cpu,gpu,backend,device,geometry,reference,shader,glPlan,dxPlan,0,null) {}
    public CodelangBuffers(IntPtr allocation, IntPtr cpu, IntPtr gpu, Backend backend, int device,
            IntPtr geometry, IntPtr reference, byte[] shader, IntPtr glPlan, IntPtr dxPlan,
            IntPtr metalPlan, string[] metalCommand)
        : this(allocation,cpu,gpu,backend,device,geometry,reference,shader,glPlan,dxPlan,metalPlan,metalCommand,0) {}
    public CodelangBuffers(IntPtr allocation, IntPtr cpu, IntPtr gpu, Backend backend, int device,
            IntPtr geometry, IntPtr reference, byte[] shader, IntPtr glPlan, IntPtr dxPlan,
            IntPtr metalPlan, string[] metalCommand, IntPtr scheduling)
        : this(allocation,cpu,gpu,backend,device,geometry,reference,shader,glPlan,dxPlan,metalPlan,metalCommand,scheduling,0,false) {}
    public CodelangBuffers(IntPtr allocation, IntPtr cpu, IntPtr gpu, Backend backend, int device,
            IntPtr geometry, IntPtr reference, byte[] shader, IntPtr glPlan, IntPtr dxPlan,
            IntPtr metalPlan, string[] metalCommand, IntPtr scheduling, IntPtr planner, bool preferParallel)
        : this(allocation,cpu,gpu,backend,device,geometry,reference,shader,glPlan,dxPlan,metalPlan,metalCommand,
            scheduling,planner,preferParallel,0,0) {}
    public CodelangBuffers(IntPtr allocation, IntPtr cpu, IntPtr gpu, Backend backend, int device,
            IntPtr geometry, IntPtr reference, byte[] shader, IntPtr glPlan, IntPtr dxPlan,
            IntPtr metalPlan, string[] metalCommand, IntPtr scheduling, IntPtr planner, bool preferParallel,
            IntPtr budgetPlan,long bufferBudgetBytes,bool graphics=false) {
        if (bufferBudgetBytes<0 || (budgetPlan==0 && bufferBudgetBytes!=0))
            throw new ArgumentOutOfRangeException(nameof(bufferBudgetBytes));
        if (budgetPlan!=0) {
            budget=Marshal.GetDelegateForFunctionPointer<Entry>(budgetPlan);
            BufferBudgetBytes=bufferBudgetBytes;
        }
        var choice=new QueueChoice(scheduling!=0,planner,preferParallel);
        var scheduler=scheduling==0 ? null : Marshal.GetDelegateForFunctionPointer<Entry>(scheduling);
        allocate=Marshal.GetDelegateForFunctionPointer<Entry>(allocation);
        host=Marshal.GetDelegateForFunctionPointer<Entry>(cpu);
        transfer=Marshal.GetDelegateForFunctionPointer<Entry>(gpu);
        if (backend==Backend.Replay && device!=0) throw new ArgumentOutOfRangeException(nameof(device));
        if (shader!=null) {
            dispatch=Marshal.GetDelegateForFunctionPointer<Entry>(geometry);
            kernel=new CpuKernel(reference);
        }
        if (backend==Backend.OpenGL) choice.Select(1,false,"OpenGL requires one queue");
        if (backend==Backend.Replay) choice.Select(2,true);
        driver=backend switch {
            Backend.Vulkan => new CodelangVulkan(device,shader,choice,graphics),
            Backend.OpenGL => new CodelangOpenGL(device,shader,Marshal.GetDelegateForFunctionPointer<Entry>(glPlan)),
            Backend.DirectX12 => new CodelangDirectX12(device,shader,Marshal.GetDelegateForFunctionPointer<Entry>(dxPlan),
                graphics ? choice.Select(1,false,"DirectX12 graphics requires one queue") : choice.Select(2,true)),
            Backend.Metal => new CodelangMetal(device,shader,Marshal.GetDelegateForFunctionPointer<Entry>(metalPlan),metalCommand,choice,graphics),
            Backend.Replay => new Replay(kernel),
            _ => throw new ArgumentOutOfRangeException(nameof(backend))
        };
        schedule=choice.Dual ? scheduler : null;
        QueueFallback=choice.Reason;
    }
    void Check(Buffer b=null) {
        if (owner!=Environment.CurrentManagedThreadId) throw new InvalidOperationException("Wrong queue thread");
        if (closed || failed) throw new ObjectDisposedException("queue");
        if (b!=null && (!live.Contains(b) || b.Retired)) throw new ObjectDisposedException("buffer");
    }
    // Both sides of a submission are planned privately. No state is published
    // until both calls and the single driver submission have succeeded.
    long[] Plan(Buffer b, Entry entry, params long[] args) {
        if (b==null) throw new ArgumentNullException(nameof(b));
        Check(b);
        var frame=new long[5+args.Length];
        Array.Copy(b.State,frame,4);
        args.CopyTo(frame,4);
        int status=entry(1,(ulong)frame.Length,frame);
        if (status!=0) throw new ArgumentException("GPU contract rejected access, ABI status "+status);
        return frame;
    }
    public Buffer Create(int bytes, Usage role) => CreateBuffer(bytes,role,null);
    Buffer CreateBuffer(int bytes, Usage role, Func<Allocation> factory) {
        Check();
        if (((uint)role & ~240u)!=0) throw new ArgumentOutOfRangeException(nameof(role));
        var b=new Buffer(role);
        live.Add(b);
        try { Replace(b,bytes,0,factory); }
        catch { live.Remove(b); throw; }
        return b;
    }
    void Replace(Buffer b, int bytes, int op, Func<Allocation> factory=null) {
        var next=Plan(b,allocate,op,bytes,Completed);
        // A resize must fit before freeing the old buffer. Keep the proposed
        // counters private until the driver has completed the replacement.
        long[] proposed=null;
        if (budget!=null) {
            proposed=new long[]{capacity,peak,BufferBudgetBytes.Value,b.Capacity,bytes,0};
            int status=budget(1,(ulong)proposed.Length,proposed);
            if (status!=0) throw new InvalidOperationException("GPU budget contract rejected state, ABI status "+status);
            if (proposed[5]!=1)
                throw new InvalidOperationException($"Buffer capacity budget exceeded: requested {bytes}, remaining {RemainingBufferBytes}");
        }
        Allocation fresh;
        try { fresh=op==2 ? null : factory!=null ? factory() : driver.Allocate(bytes,b.Role); }
        catch (InvalidOperationException) { failed=true; throw; }
        var old=b.Data;
        b.Data=fresh;
        b.Odd=b.Even=0;
        b.State=next;
        AllocatedBytes+=(fresh?.Size ?? 0)-(old?.Size ?? 0);
        try { old?.Dispose(); }
        catch { failed=true; throw; }
        if (proposed!=null) { capacity=proposed[0]; peak=proposed[1]; }
        if (op==2) live.Remove(b);
    }
    public void Resize(Buffer b, int bytes) => Replace(b,bytes,1);
    public void Release(Buffer b) => Replace(b,0,2);
    public void Retire(Buffer b) {
        if (b==null) throw new ArgumentNullException(nameof(b));
        Check(b);
        if (b.LastUse<=Completed) { Release(b); return; }
        deferred.Add(b);
        b.Retired=true;
    }
    public void Upload(Buffer b, int offset, byte[] data) {
        if (data==null) throw new ArgumentNullException(nameof(data));
        var next=Plan(b,host,1,offset,data.Length,Completed);
        try { b.Data.Access(offset,data,true); }
        catch { failed=true; throw; }
        b.State=next;
    }
    public byte[] Read(Buffer b, int offset, int bytes) {
        var next=Plan(b,host,0,offset,bytes,Completed);
        var data=new byte[bytes];
        try { b.Data.Access(offset,data,false); }
        catch { failed=true; throw; }
        b.State=next;
        return data;
    }
    // Check the public side before allocating memory or moving host bytes.
    // Each hidden staging buffer is used by exactly one GPU command.
    Buffer Stage(int bytes,bool upload) => driver is CodelangDirectX12 dx
        ? CreateBuffer(bytes,Usage.Staging,()=>dx.AllocateStage(bytes,upload))
        : Create(bytes,Usage.Staging);
    public int UploadAsync(Buffer dst,int offset,int writeAfter,byte[] data) {
        if (data==null) throw new ArgumentNullException(nameof(data));
        var write=Plan(dst,transfer,1,offset,data.Length,writeAfter,Submitted);
        deferred.EnsureCapacity(deferred.Count+1);
        var stage=Stage(data.Length,true);
        try {
            Upload(stage,0,data);
            var read=Plan(stage,transfer,0,0,data.Length,0,Submitted);
            int ticket=Commit(stage,0,read,dst,offset,write,data.Length,0);
            Retire(stage);
            return ticket;
        } catch {
            // A driver failure may have left the buffer in flight. Drain owns it.
            if (!failed && stage.LastUse==0) Release(stage);
            throw;
        }
    }
    public Readback ReadAsync(Buffer src,int offset,int readAfter,int bytes) {
        var read=Plan(src,transfer,0,offset,bytes,readAfter,Submitted);
        var stage=Stage(bytes,false);
        try {
            var write=Plan(stage,transfer,1,0,bytes,0,Submitted);
            var snapshot=new Readback(stage,Submitted+1);
            Commit(src,offset,read,stage,0,write,bytes,0);
            return snapshot;
        } catch {
            if (!failed && stage.LastUse==0) Release(stage);
            throw;
        }
    }
    public byte[] Receive(Readback snapshot) {
        if (snapshot==null) throw new ArgumentNullException(nameof(snapshot));
        var stage=snapshot.Storage;
        var value=Read(stage,0,stage.Capacity);
        Release(stage);
        return value;
    }
    public void Discard(Readback snapshot) {
        if (snapshot==null) throw new ArgumentNullException(nameof(snapshot));
        Retire(snapshot.Storage);
    }
    sealed class CpuKernel {
        readonly Entry run;
        readonly int slots;
        internal CpuKernel(IntPtr reference) {
            run=Marshal.GetDelegateForFunctionPointer<Entry>(reference);
            // Use the first word of a one-element dispatch for the probe.
            // Only CL_LENGTH permits trying a different frame shape.
            const int CL_LENGTH=2;
            for (slots=2;slots<=4;slots++) {
                var probe=new long[slots];
                if (slots==4) probe[2]=1;
                int status=run(1,(ulong)slots,probe);
                if (status==0) return;
                if (status!=CL_LENGTH) throw new InvalidOperationException("CPU kernel ABI status "+status);
            }
            throw new InvalidOperationException("Unsupported CPU kernel frame length");
        }
        internal void Apply(ReadOnlySpan<uint> input, Span<uint> output) {
            var frame=new long[slots];
            if (slots==4) frame[2]=input.Length;
            for (int i=0;i<input.Length;i++) {
                frame[0]=input[i];
                if (slots>=3) frame[1]=i;
                if (run(1,(ulong)slots,frame)!=0) throw new InvalidOperationException("CPU kernel rejected input");
                output[i]=checked((uint)frame[slots-1]);
            }
        }
    }
    public uint[] Reference(uint[] input) {
        Check();
        if (kernel==null) throw new InvalidOperationException("No kernel");
        if (input==null) throw new ArgumentNullException(nameof(input));
        var output=new uint[input.Length];
        kernel.Apply(input,output);
        return output;
    }
    public int Dispatch(Buffer src, int readAfter, Buffer dst, int writeAfter, int lanes) {
        Check();
        if (dispatch==null) throw new InvalidOperationException("No kernel");
        if (src==null || dst==null) throw new ArgumentNullException(src==null ? nameof(src) : nameof(dst));
        var frame=new long[]{0,lanes,(src.Role & Usage.Storage)!=0 ? 1 : 0,
            (dst.Role & Usage.Storage)!=0 ? 1 : 0,0};
        int status=dispatch(1,5,frame);
        if (status!=0) throw new ArgumentException("GPU contract rejected dispatch, ABI status "+status);
        return Submit(src,0,readAfter,dst,0,writeAfter,(int)frame[0],(int)frame[4]);
    }
    public int Copy(Buffer src, int start, int readAfter, Buffer dst, int offset, int writeAfter, int bytes) =>
        Submit(src,start,readAfter,dst,offset,writeAfter,bytes,0);
    int Submit(Buffer src, int start, int readAfter, Buffer dst, int offset, int writeAfter, int bytes, int groups) {
        if (src==dst) throw new ArgumentException("Submission requires distinct allocations");
        var read=Plan(src,transfer,0,start,bytes,readAfter,Submitted);
        var write=Plan(dst,transfer,1,offset,bytes,writeAfter,Submitted);
        return Commit(src,start,read,dst,offset,write,bytes,groups);
    }
    int Commit(Buffer src,int start,long[] read,Buffer dst,int offset,long[] write,int bytes,int groups) {
        int hazards=(int)(read[9]|write[9]);
        long[] uses=null;
        Order order=default;
        if (schedule!=null) {
            uses=new long[]{src.Odd,src.Even,dst.Odd,dst.Even,src.LastWrite,Submitted,0};
            int status=schedule(1,(ulong)uses.Length,uses);
            if (status!=0) throw new ArgumentException("GPU contract rejected schedule, ABI status "+status);
            order=new Order(Submitted+1,checked((int)uses[6]));
        }
        try { driver.Submit(src.Data,start,dst.Data,offset,bytes,hazards,groups,order); }
        catch { failed=true; throw; }
        if (uses!=null) {
            src.Odd=uses[0]; src.Even=uses[1];
            dst.Odd=uses[2]; dst.Even=uses[3];
            LastQueue=order.Lane;
            LastWait=order.Wait;
        }
        src.State=read;
        dst.State=write;
        LastHazards=hazards;
        return ++Submitted;
    }
    int Finish(int serial, bool wait) {
        Check();
        if (serial<0 || serial>Submitted) throw new ArgumentOutOfRangeException(nameof(serial));
        while (Completed<serial) {
            try { if (!driver.FinishFirst(wait)) break; }
            catch { failed=true; throw; }
            Completed++;
        }
        for (int i=deferred.Count-1;i>=0;i--) {
            var b=deferred[i];
            if (b.LastUse>Completed) continue;
            b.Retired=false;
            Release(b);
            deferred.RemoveAt(i);
        }
        return Completed;
    }
    public int Poll() => Finish(Submitted,false);
    public int Wait(int serial) => Finish(serial,true);
    public void Dispose() {
        if (closed) return;
        if (owner!=Environment.CurrentManagedThreadId) throw new InvalidOperationException("Wrong queue thread");
        // A failed wait without a device-loss notification gives no right
        // to destroy in-use resources. Keep the queue sealed and retryable.
        failed=true;
        bool healthy=driver.Drain();
        closed=true;
        foreach (var b in live) { b.Data.Dispose(); b.Data=null; }
        live.Clear();
        deferred.Clear();
        capacity=0;
        AllocatedBytes=0;
        driver.Dispose();
        if (!healthy) throw new InvalidOperationException("Device lost during queue shutdown");
    }
}
