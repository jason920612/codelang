// Optional .NET host for the two AMD64 Codelang entries.
// Keep both libraries loaded through the last call. Each Run owns one group.
using System;
using System.Diagnostics;
using System.Runtime.InteropServices;
using System.Threading;

public sealed class CodelangJobs {
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    delegate int Entry(ulong version,ulong slots,IntPtr frame);
    enum Op { Start, Stop, Arrive, Join, Read, Drop }
    readonly Entry gate, vertex;
    readonly int count;
    readonly int[] begin, end;

    public CodelangJobs(IntPtr jobGate,IntPtr jobVertex,int vertices,int[] starts,int[] ends) {
        if (starts.Length!=4 || ends.Length!=4) throw new ArgumentException("Expected four ranges");
        gate=Marshal.GetDelegateForFunctionPointer<Entry>(jobGate);
        vertex=Marshal.GetDelegateForFunctionPointer<Entry>(jobVertex);
        count=vertices;
        begin=(int[])starts.Clone();
        end=(int[])ends.Clone();
        // Check the immutable layout before returning a plan or allocating output.
        Start();
    }
    public static CodelangJobs Partition(IntPtr gate,IntPtr vertex,int n,int workers) {
        if (workers<1 || workers>4 || n<1 || n>1048576) throw new ArgumentOutOfRangeException();
        int[] a=new int[4], b=new int[4];
        for (int i=0;i<4;i++) {
            a[i]=i>=workers ? n : n*i/workers;
            b[i]=i>=workers ? n : n*(i+1)/workers;
        }
        return new CodelangJobs(gate,vertex,n,a,b);
    }
    // Query exactly the plan used below, including zero-length lanes.
    public string[] Describe() {
        var lines=new string[7];
        lines[0]="jobGate.Start -> ticket | private staging | readonly matrix and source snapshot";
        for (int i=0;i<4;i++) {
            string span="["+begin[i]+","+end[i]+")";
            lines[i+1]="worker "+i+" <- ticket, matrix, source"+span+
                " -> staging"+span+" -> jobGate.Arrive("+i+") after thread exit";
        }
        lines[5]="jobGate.Join <- done[0..3], cancellation, failures";
        lines[6]="success -> Read -> publish | cancelled or failed -> discard | both -> Drop";
        return lines;
    }
    int Gate(long[] cells,Op op,int lane=0,bool success=true) {
        cells[5]=(int)op;
        cells[6]=lane;
        cells[7]=success ? 1 : 0;
        var pin=GCHandle.Alloc(cells,GCHandleType.Pinned);
        try {
            int code=gate(1,(ulong)cells.Length,pin.AddrOfPinnedObject());
            if (code!=0) throw new InvalidOperationException("Rejected "+op+" (status "+code+")");
            return (int)cells[17];
        } finally { pin.Free(); }
    }
    long[] Start() {
        var cells=new long[18];
        for (int i=0;i<4;i++) { cells[8+i]=begin[i]; cells[12+i]=end[i]; }
        cells[16]=count;
        Gate(cells,Op.Start);
        return cells;
    }
    // Even an interrupted caller must not unload a library still being used.
    static ThreadInterruptedException Drain(Thread[] threads,ref int abort) {
        ThreadInterruptedException interrupted=null;
        foreach (var thread in threads) {
            if (thread==null) continue;
            for (;;) {
                try { thread.Join(); break; }
                catch (ThreadInterruptedException ex) {
                    interrupted=ex;
                    Interlocked.Exchange(ref abort,1);
                }
            }
        }
        return interrupted;
    }
    // Return a new scene only after the checked join. Callers retain the
    // previous reference on cancellation, failed work or a rejected call.
    public double[] Transform(double[] input,double[] matrix,CancellationToken token) {
        return Run(input,matrix,token,null);
    }
    double[] Run(double[] input,double[] matrix,CancellationToken token,Action firstVertex) {
        if (input.Length!=count*3 || matrix.Length!=12) throw new ArgumentException("Invalid input size");
        token.ThrowIfCancellationRequested();
        long[] group=Start();
        long ticket=group[0];
        var source=(double[])input.Clone();
        var affine=(double[])matrix.Clone();
        var staging=new double[source.Length];
        var threads=new Thread[4];
        var completed=new bool[4];
        var errors=new Exception[4];
        int abort=0;
        ThreadInterruptedException interrupted=null;
        void Work(int lane) {
            try {
                int lo=begin[lane], hi=end[lane];
                var cells=new long[23];
                cells[0]=ticket; cells[1]=lo; cells[2]=hi;
                Buffer.BlockCopy(affine,0,cells,32,96);
                var pin=GCHandle.Alloc(cells,GCHandleType.Pinned);
                try {
                    var ptr=pin.AddrOfPinnedObject();
                    for (int j=lo;j<hi;j++) {
                        if (token.IsCancellationRequested || Volatile.Read(ref abort)!=0) return;
                        cells[3]=j;
                        Buffer.BlockCopy(source,j*24,cells,128,24);
                        int code=vertex(1,23,ptr);
                        if (code!=0) throw new InvalidOperationException("jobVertex rejected index "+j+" (status "+code+")");
                        Buffer.BlockCopy(cells,152,staging,j*24,24);
                        if (j==0) firstVertex?.Invoke();
                    }
                    completed[lane]=true;
                } finally { pin.Free(); }
            } catch (Exception ex) {
                errors[lane]=ex;
                Interlocked.Exchange(ref abort,1);
            }
        }
        try {
            for (int i=0;i<4;i++) {
                if (begin[i]==end[i]) { completed[i]=true; continue; }
                int lane=i;
                try {
                    var thread=new Thread(()=>Work(lane));
                    thread.Start();
                    threads[i]=thread;
                } catch (Exception ex) {
                    errors[i]=ex;
                    Interlocked.Exchange(ref abort,1);
                    break;
                }
            }
        } finally {
            interrupted=Drain(threads,ref abort);
        }
        for (int i=0;i<4;i++) Gate(group,Op.Arrive,i,completed[i]);
        // A cancellation observed through this point wins over publication.
        if (token.IsCancellationRequested || interrupted!=null) Gate(group,Op.Stop);
        int phase=Gate(group,Op.Join);
        try {
            if (phase==3) {
                Gate(group,Op.Read);
                return staging;
            }
            if (interrupted!=null) throw interrupted;
            foreach (var error in errors) if (error!=null) throw error;
            token.ThrowIfCancellationRequested();
            throw new InvalidOperationException("Incomplete group");
        } finally { Gate(group,Op.Drop); }
    }

    public static string Verify(IntPtr gate, IntPtr vertex,int n) {
        if (n<8 || n>1048576) throw new ArgumentOutOfRangeException("n");
        var serial=Partition(gate,vertex,n,1);
        var parallel=Partition(gate,vertex,n,4);
        double[] m={0,-1,0,3, 1,0,0,4, 0,0,1,5};
        double[] input=new double[n*3];
        for (int i=0;i<n;i++) {
            input[3*i]=i; input[3*i+1]=i%257; input[3*i+2]= -i;
        }
        var token=CancellationToken.None;
        // Warm the interop path, excluding the warm-up from both measurements.
        Partition(gate,vertex,16,4).Transform(new double[48],m,token);
        var clock=Stopwatch.StartNew();
        var expected=serial.Transform(input,m,token);
        double single=clock.Elapsed.TotalMilliseconds;
        clock.Restart();
        var scene=parallel.Transform(input,m,token);
        double multi=clock.Elapsed.TotalMilliseconds;
        for (int i=0;i<n;i++) {
            if (scene[i*3]!=3-i%257 || scene[i*3+1]!=4+i || scene[i*3+2]!=5-i)
                throw new Exception("Unexpected point "+i);
        }
        for (int i=0;i<scene.Length;i++)
            if (BitConverter.DoubleToInt64Bits(scene[i])!=BitConverter.DoubleToInt64Bits(expected[i]))
                throw new Exception("Worker result mismatch");
        var old=scene;
        using (var cancel=new CancellationTokenSource())
        using (var first=new ManualResetEventSlim()) {
            Exception caught=null;
            var coordinator=new Thread(()=>{
                try {
                    scene=parallel.Run(input,m,cancel.Token,()=>{
                        first.Set();
                        if (!cancel.Token.WaitHandle.WaitOne(10000)) throw new TimeoutException("cancel");
                    });
                } catch (Exception e) { caught=e; }
            });
            coordinator.Start();
            bool started=first.Wait(10000);
            cancel.Cancel();
            int ignored=0;
            var interrupted=Drain(new[]{coordinator},ref ignored);
            if (interrupted!=null) throw interrupted;
            if (!started || !(caught is OperationCanceledException) || scene!=old)
                throw new Exception("Cancellation changed the published scene",caught);
        }
        input[n/2*3]=double.NaN;
        try { scene=parallel.Transform(input,m,token); throw new Exception("Nonfinite input accepted"); }
        catch (InvalidOperationException ex) when (ex.Message.StartsWith("jobVertex rejected")) {}
        if (scene!=old) throw new Exception("Failed batch replaced the scene");
        return $"{n} vertices, 1 worker {single:F2} ms, 4 workers {multi:F2} ms. Equal bits, cancellation and failed batch passed";
    }
}
