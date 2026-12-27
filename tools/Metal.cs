// Optional bridge to one trusted MetalHost.swift --queue child. The caller
// chooses the program and argument vector. No shell or implicit network target.
using System;
using System.Diagnostics;
using System.IO;
using System.Text;
using System.Threading;
using Buffers = CodelangBuffers;

internal sealed class CodelangMetal : Buffers.Device {
    sealed class Link : IDisposable {
        const int Magic=0x31474c43; // CLG1
        readonly Process process;
        readonly Stream input,output;
        int sequence;
        bool closed;

        internal Link(string[] command) {
            if (command==null || command.Length==0 || string.IsNullOrWhiteSpace(command[0]))
                throw new ArgumentException("Metal requires a -MetalCommand for MetalHost.swift --queue");
            var start=new ProcessStartInfo(command[0]) {
                UseShellExecute=false, RedirectStandardInput=true, RedirectStandardOutput=true,
                CreateNoWindow=true
            };
            for (int i=1;i<command.Length;i++) start.ArgumentList.Add(command[i]);
            process=Process.Start(start) ?? throw new InvalidOperationException("Cannot start Metal host");
            input=process.StandardInput.BaseStream;
            output=process.StandardOutput.BaseStream;
        }
        void Stop() {
            try { if (!process.HasExited) process.Kill(); }
            catch (InvalidOperationException) {}
            catch (System.ComponentModel.Win32Exception) {}
        }
        // The request and reply are 12 and 4 little-endian 32-bit words.
        // When operation 12 or 13 enables a pair, submits append a wait ticket.
        // Only open/upload carry input. Readback goes directly into the array
        // already checked by gpuHost. Never use an unchecked peer length.
        internal byte[] Request(int op,byte[] payload,byte[] data,params int[] args) {
            if (closed) throw new InvalidOperationException("Metal link closed");
            if (args.Length>9) throw new ArgumentException("Metal header");
            sequence=sequence==int.MaxValue ? 1 : sequence+1;
            var header=new int[args.Length==9 ? 13 : 12];
            header[0]=Magic; header[1]=sequence; header[2]=op; header[3]=payload?.Length ?? 0;
            Array.Copy(args,0,header,4,args.Length);
            try {
                using var timer=new CancellationTokenSource(TimeSpan.FromMinutes(2));
                using var timeout=timer.Token.Register(Stop);
                var buffer=new byte[header.Length*4];
                Buffer.BlockCopy(header,0,buffer,0,buffer.Length);
                input.Write(buffer);
                if (payload!=null) input.Write(payload);
                input.Flush();
                output.ReadExactly(buffer,0,16);
                int status=BitConverter.ToInt32(buffer,8), count=BitConverter.ToInt32(buffer,12);
                if (BitConverter.ToInt32(buffer,0)!=Magic || BitConverter.ToInt32(buffer,4)!=sequence ||
                    status<0 || status>1 || count<0) throw new IOException("Invalid Metal reply");
                if (status!=0) {
                    if (count>4096) throw new IOException("Invalid Metal error length");
                    var message=new byte[count];
                    output.ReadExactly(message);
                    throw new IOException(Encoding.UTF8.GetString(message));
                }
                if (op==1 || op==2) {
                    if (count>65536 || (op==2 && count==0)) throw new IOException("Invalid Metal description");
                    data=new byte[count];
                }
                if (count!=(data?.Length ?? 0)) throw new IOException("Metal reply length mismatch");
                if (count!=0) output.ReadExactly(data);
                return data;
            } catch (Exception error) {
                Dispose();
                throw new InvalidOperationException("Metal operation "+op+" failed: "+error.Message,error);
            }
        }
        public void Dispose() {
            if (closed) return;
            closed=true;
            try {
                input.Dispose();
                if (!process.WaitForExit(5000)) Stop();
            } finally {
                output.Dispose();
                process.Dispose();
            }
        }
    }

    internal static string[] ListDevices(string[] command) {
        using var pipe=new Link(command);
        return Encoding.UTF8.GetString(pipe.Request(1,null,null)).Split('\n',StringSplitOptions.RemoveEmptyEntries);
    }
    readonly Buffers.Entry plan;
    readonly Link link;
    int id,submitted,finished,reported;
    bool drained;
    public string Name { get; }
    internal CodelangMetal(int device,byte[] shader,Buffers.Entry plan,string[] command,Buffers.QueueChoice choice) {
        if (device<0) throw new ArgumentOutOfRangeException(nameof(device));
        this.plan=plan;
        link=new Link(command);
        try {
            Name=Encoding.UTF8.GetString(link.Request(2,shader,null,device));
            if (choice.Requested) {
                int available=2;
                if (choice.Flexible) {
                    var reply=new byte[4];
                    link.Request(13,null,reply);
                    available=BitConverter.ToInt32(reply);
                    if (available!=1 && available!=2) throw new IOException("Invalid Metal queue count");
                } else link.Request(12,null,null);
                if (choice.Select(available,available==2,"Metal parallel queues unavailable")!=(available==2))
                    throw new InvalidOperationException("Metal queue plan mismatch");
            }
        }
        catch { link.Dispose(); throw; }
    }

    sealed class Data : Buffers.Allocation {
        readonly CodelangMetal owner;
        internal readonly int Id;
        internal Data(CodelangMetal owner,int id,int bytes) {
            this.owner=owner;
            Id=id;
            Size=bytes;
        }
        internal override void Access(int offset,byte[] data,bool write) {
            if (write) owner.link.Request(5,data,null,Id,offset,data.Length);
            else owner.link.Request(6,null,data,Id,offset,data.Length);
        }
        public override void Dispose() {
            if (!owner.drained) owner.link.Request(4,null,null,Id);
        }
    }
    public Buffers.Allocation Allocate(int size,Buffers.Usage role) {
        var buffer=new Data(this,checked(++id),size);
        link.Request(3,null,null,id,size,(int)role);
        return buffer;
    }
    public void Submit(Buffers.Allocation src,int start,Buffers.Allocation dst,int offset,
                       int bytes,int hazards,int groups,Buffers.Order order) {
        var frame=new long[] {0,0,0,0,src.Size,dst.Size,start,offset,bytes,groups,0};
        int status=plan(1,(ulong)frame.Length,frame);
        if (status!=0) throw new ArgumentException("GPU contract rejected Metal command, ABI status "+status);
        int next=checked(submitted+1);
        var args=new int[]{((Data)src).Id,((Data)dst).Id,
            (int)frame[0],(int)frame[1],(int)frame[2],(int)frame[3],hazards,next};
        if (order.Ticket!=0) {
            if (order.Ticket!=next) throw new InvalidOperationException("Metal schedule mismatch");
            Array.Resize(ref args,9);
            args[8]=order.Wait;
        }
        link.Request((int)frame[10],null,null,args);
        submitted=next;
    }
    public bool FinishFirst(bool wait) {
        if (reported==finished) {
            var value=new byte[4];
            link.Request(10,null,value,wait ? reported+1 : 0);
            int through=BitConverter.ToInt32(value);
            if (through<finished || through>submitted || (wait && through==reported))
                throw new InvalidOperationException("Invalid Metal completion serial");
            finished=through;
        }
        if (reported==finished) return false;
        reported++;
        return true;
    }
    public bool Drain() {
        // All actual allocations belong to the child. Even a disconnected
        // host must finish its pending command buffers before dropping them.
        try { link.Request(11,null,null); return true; }
        catch (InvalidOperationException) { return false; }
        finally { drained=true; }
    }
    public void Dispose() => link.Dispose();
}
