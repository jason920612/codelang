// Optional single-owner, nonblocking IPv4 TCP adapter for the AMD64 ABI.
// Read/write results are byte counts. Negative results are distinct events.
using System;
using System.Net;
using System.Net.Sockets;
using System.Runtime.InteropServices;
using System.Threading;

public sealed class CodelangTcp : IDisposable {
    public const int Again=-1, Ended=-2, Timeout=-3, Cancelled=-4, Failed=-5;
    enum Op { Idle, Listen, Connect, Accept, Adopt, Receive, Send, Cancel, Close }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    delegate int Entry(ulong version,ulong count,IntPtr frame,IntPtr provider);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    delegate long Provider(IntPtr request,ulong count,IntPtr reply,ulong capacity);
    readonly int owner=Environment.CurrentManagedThreadId;
    readonly IntPtr address;
    readonly Entry step;
    readonly Provider poll;
    readonly long[] cells=new long[6];
    readonly Socket socket;
    IntPtr provider;
    Func<int> action;
    IPEndPoint destination;
    int calls;
    public int Phase => (int)cells[0];
    public long Received => cells[1];
    public long Sent => cells[2];
    public IPEndPoint Local => (IPEndPoint)socket.LocalEndPoint;
    public SocketError? LastError { get; private set; }
    public static long After(int ms) => ms<0 ? throw new ArgumentOutOfRangeException("ms") : Environment.TickCount64+ms;

    public CodelangTcp(IntPtr entry) : this(entry,null) {}
    CodelangTcp(IntPtr entry,Socket accepted) {
        address=entry;
        step=Marshal.GetDelegateForFunctionPointer<Entry>(entry);
        poll=Poll;
        socket=accepted ?? new Socket(AddressFamily.InterNetwork,SocketType.Stream,ProtocolType.Tcp);
        try {
            socket.Blocking=false;
            socket.NoDelay=true;
            provider=Marshal.AllocHGlobal(88);
            Marshal.Copy(new byte[88],0,provider,88);
            Marshal.WriteInt64(provider,0,2);
            Marshal.WriteInt64(provider,8,1);
            byte[] name=System.Text.Encoding.ASCII.GetBytes("tcpStream");
            Marshal.Copy(name,0,provider+16,name.Length);
            Marshal.WriteIntPtr(provider,80,Marshal.GetFunctionPointerForDelegate(poll));
            if (accepted!=null && Invoke(Op.Adopt,0,()=>0)!=0)
                throw new InvalidOperationException("Cannot adopt accepted socket");
        } catch { Release(); throw; }
    }
    static bool Pending(SocketError error) => error==SocketError.WouldBlock ||
        error==SocketError.IOPending || error==SocketError.InProgress || error==SocketError.AlreadyInProgress;
    long Poll(IntPtr request,ulong count,IntPtr reply,ulong capacity) {
        if (count!=5 || capacity!=1 || action==null ||
            Marshal.ReadInt64(request,24)!=cells[3] || Marshal.ReadInt64(request,32)!=cells[4]) return -1;
        calls++;
        int result;
        try { result=action(); }
        catch (SocketException ex) {
            LastError=ex.SocketErrorCode;
            result=Pending(ex.SocketErrorCode) ? Again : Failed;
        } catch (Exception) { result=Failed; }
        Marshal.WriteInt64(reply,result);
        return 1;
    }
    void Owned() {
        if (owner!=Environment.CurrentManagedThreadId || action!=null)
            throw new InvalidOperationException("Socket calls must be serialized on the owner thread");
    }
    int Invoke(Op op,int size,Func<int> transfer,CancellationToken cancel=default,long deadline=long.MaxValue) {
        Owned();
        if (provider==IntPtr.Zero) throw new ObjectDisposedException("tcpStream");
        cells[3]=(int)op;
        cells[4]=size;
        LastError=null;
        var pin=GCHandle.Alloc(cells,GCHandleType.Pinned);
        try {
            action=()=>cancel.IsCancellationRequested ? Cancelled :
                Environment.TickCount64>=deadline ? Timeout : transfer();
            int code=step(2,6,pin.AddrOfPinnedObject(),provider);
            GC.KeepAlive(poll);
            if (code!=0) {
                if (code!=4 && code!=5) Release();
                throw new InvalidOperationException("Rejected "+op+" (status "+code+")");
            }
            if (Phase>=5) socket.Dispose();
            return (int)cells[5];
        } finally { action=null; pin.Free(); }
    }
    public int Listen(IPEndPoint local,int backlog=16) {
        if (local==null || local.AddressFamily!=AddressFamily.InterNetwork || backlog<1)
            throw new ArgumentException("Expected an IPv4 endpoint and positive backlog");
        return Invoke(Op.Listen,0,()=>{ socket.Bind(local); socket.Listen(backlog); return 0; });
    }
    public int Connect(IPEndPoint remote,CancellationToken cancel=default,long deadline=long.MaxValue) {
        if (remote==null || remote.AddressFamily!=AddressFamily.InterNetwork)
            throw new ArgumentException("Expected an IPv4 endpoint");
        if (Phase==2 && !remote.Equals(destination)) throw new ArgumentException("Pending destination changed");
        return Invoke(Op.Connect,0,()=>{
            if (Phase==0) {
                destination=new IPEndPoint(remote.Address,remote.Port);
                socket.Connect(destination);
                return 0;
            }
            if (!socket.Poll(0,SelectMode.SelectWrite) && !socket.Poll(0,SelectMode.SelectError)) return Again;
            int error=(int)socket.GetSocketOption(SocketOptionLevel.Socket,SocketOptionName.Error);
            if (error==0) return 0;
            LastError=(SocketError)error;
            return Failed;
        },cancel,deadline);
    }
    public int Accept(out CodelangTcp child,CancellationToken cancel=default,long deadline=long.MaxValue) {
        child=null;
        Socket next=null;
        try {
            int result=Invoke(Op.Accept,0,()=>{ next=socket.Accept(); return 0; },cancel,deadline);
            if (result==0) {
                child=new CodelangTcp(address,next);
                next=null;
            }
            return result;
        } finally { next?.Dispose(); }
    }
    static void Check(byte[] buffer,int offset,int length) {
        if (buffer==null || offset<0 || length<1 || length>1048576 || offset>buffer.Length-length)
            throw new ArgumentOutOfRangeException("transfer");
    }
    public int Receive(byte[] buffer,int offset,int length,CancellationToken cancel=default,long deadline=long.MaxValue) {
        Check(buffer,offset,length);
        return Invoke(Op.Receive,length,()=>{
            int got=socket.Receive(buffer,offset,length,SocketFlags.None);
            return got==0 ? Ended : got;
        },cancel,deadline);
    }
    public int Send(byte[] buffer,int offset,int length,CancellationToken cancel=default,long deadline=long.MaxValue) {
        return SendBudget(buffer,offset,length,length,cancel,deadline);
    }
    // A smaller budget lets the loopback check force short writes and
    // backpressure without depending on the size of an OS send buffer.
    internal int SendBudget(byte[] buffer,int offset,int length,int budget,
            CancellationToken cancel=default,long deadline=long.MaxValue) {
        Check(buffer,offset,length);
        return Invoke(Op.Send,length,()=>budget<=0 ? Again :
            socket.Send(buffer,offset,Math.Min(budget,length),SocketFlags.None),cancel,deadline);
    }
    public int Cancel() => Invoke(Op.Cancel,0,()=>Cancelled);
    public int Close() => Invoke(Op.Close,0,()=>{ socket.Dispose(); return 0; });
    void Release() {
        try { socket.Dispose(); }
        finally {
            if (provider!=IntPtr.Zero) {
                Marshal.WriteInt64(provider,8,0);
                Marshal.FreeHGlobal(provider);
                provider=IntPtr.Zero;
            }
        }
    }
    public void Dispose() {
        Owned();
        if (provider==IntPtr.Zero) return;
        try { if (Phase!=7) Close(); }
        finally { Release(); }
    }
    internal int CallbackCount => calls;
}
