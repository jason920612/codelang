using System;
using System.Runtime.InteropServices;

public sealed class CodelangDesktopEvents : IDisposable {
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    delegate int Entry(ulong version, ulong count, IntPtr frame, IntPtr source);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    delegate long Next(IntPtr inputs, ulong count, IntPtr reply, ulong capacity);
    readonly Next read;
    readonly Entry step;
    readonly long[] message = new long[3];
    public readonly long[] State;
    IntPtr source, frame;
    public CodelangDesktopEvents(IntPtr address, string provider, long[] initial) {
        if (provider != "nextWindowEvent" && provider != "nextEditorEvent")
            throw new ArgumentException("Unrecognized event provider");
        if (initial.Length != 7) throw new ArgumentException("Expected six state cells and a result");
        State = (long[])initial.Clone();
        step = Marshal.GetDelegateForFunctionPointer<Entry>(address);
        read = Read;
        try {
            source = Marshal.AllocHGlobal(88);
            frame = Marshal.AllocHGlobal(56);
            Marshal.Copy(new byte[88], 0, source, 88);
            Marshal.WriteInt64(source, 0, 2);
            Marshal.WriteInt64(source, 8, 1);
            var name = System.Text.Encoding.ASCII.GetBytes(provider);
            Marshal.Copy(name, 0, source+16, name.Length);
            Marshal.WriteIntPtr(source, 80, Marshal.GetFunctionPointerForDelegate(read));
            Marshal.Copy(State, 0, frame, State.Length);
        } catch { Dispose(); throw; }
    }
    long Read(IntPtr inputs, ulong count, IntPtr reply, ulong capacity) {
        if (count != 6 || capacity != 3) return -1;
        Marshal.Copy(message, 0, reply, 3);
        return 3;
    }
    public long Post(int kind, int a, int b) {
        if (frame == IntPtr.Zero) throw new ObjectDisposedException("desktop events");
        message[0] = kind;
        message[1] = Math.Clamp(a, -65535, 65535);
        message[2] = Math.Clamp(b, -65535, 65535);
        int status = step(2, 7, frame, source);
        GC.KeepAlive(read);
        if (status != 0) throw new InvalidOperationException("Desktop event status " + status);
        Marshal.Copy(frame, State, 0, State.Length);
        return State[6];
    }
    public void Dispose() {
        if (source != IntPtr.Zero) {
            Marshal.WriteInt64(source, 8, 0);
            Marshal.FreeHGlobal(source);
            source = IntPtr.Zero;
        }
        if (frame != IntPtr.Zero) { Marshal.FreeHGlobal(frame); frame = IntPtr.Zero; }
    }
}
