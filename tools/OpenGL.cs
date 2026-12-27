// Optional desktop OpenGL driver. Kernel bytes are exactly the SPIR-V
// emitted by clself for Vulkan. There is no GLSL or CPU fallback here.
using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;
using System.Text;
using Buffers = CodelangBuffers;

internal sealed partial class CodelangOpenGL : Buffers.Device {
    const uint CopyRead=0x8F36, CopyWrite=0x8F37, Storage=0x90D2;
    readonly CodelangGlContext context;
    readonly Queue<IntPtr> pending=new Queue<IntPtr>();
    readonly Buffers.Entry plan;
    readonly int blockBytes, groupLimit;
    uint program;
    public string Name { get; }

    delegate IntPtr GetString(uint key);
    delegate IntPtr GetStringi(uint key, uint index);
    delegate void GetIntegerv(uint key, out int value);
    delegate void GetIntegeri_v(uint key, uint index, out int value);
    delegate uint GetError();
    delegate void GenBuffers(int count, out uint buffer);
    delegate void BindBuffer(uint target, uint buffer);
    delegate void BufferData(uint target, IntPtr bytes, IntPtr data, uint usage);
    delegate void BufferSubData(uint target, IntPtr start, IntPtr bytes, [In] byte[] data);
    delegate void GetBufferSubData(uint target, IntPtr start, IntPtr bytes, [Out] byte[] data);
    delegate void DeleteBuffers(int count, in uint buffer);
    delegate void CopyBufferSubData(uint from, uint to, IntPtr start, IntPtr offset, IntPtr bytes);
    delegate void BindBufferRange(uint target, uint index, uint buffer, IntPtr offset, IntPtr bytes);
    delegate void MemoryBarrier(uint mask);
    delegate void DispatchCompute(uint x, uint y, uint z);
    delegate IntPtr FenceSync(uint condition, uint flags);
    delegate uint ClientWaitSync(IntPtr fence, uint flags, ulong timeout);
    delegate void DeleteSync(IntPtr fence);
    delegate void Flush();
    delegate void Finish();
    delegate uint CreateShader(uint type);
    delegate void ShaderBinary(int count, in uint shader, uint format, [In] byte[] binary, int length);
    delegate void SpecializeShader(uint shader, string name, uint count, IntPtr ids, IntPtr values);
    delegate void GetShaderiv(uint shader, uint key, out int value);
    delegate void GetShaderInfoLog(uint shader, int length, out int used, StringBuilder log);
    delegate void DeleteShader(uint shader);
    delegate uint CreateProgram();
    delegate void AttachShader(uint program, uint shader);
    delegate void LinkProgram(uint program);
    delegate void GetProgramiv(uint program, uint key, out int value);
    delegate void GetProgramInfoLog(uint program, int length, out int used, StringBuilder log);
    delegate void UseProgram(uint program);
    delegate void DeleteProgram(uint program);

    readonly GetError glGetError;
    readonly GenBuffers glGenBuffers;
    readonly BindBuffer glBindBuffer;
    readonly BufferData glBufferData;
    readonly BufferSubData glBufferSubData;
    readonly GetBufferSubData glGetBufferSubData;
    readonly DeleteBuffers glDeleteBuffers;
    readonly CopyBufferSubData glCopyBufferSubData;
    readonly BindBufferRange glBindBufferRange;
    readonly MemoryBarrier glMemoryBarrier;
    readonly DispatchCompute glDispatchCompute;
    readonly FenceSync glFenceSync;
    readonly ClientWaitSync glClientWaitSync;
    readonly DeleteSync glDeleteSync;
    readonly Flush glFlush;
    readonly Finish glFinish;
    readonly UseProgram glUseProgram;
    readonly DeleteProgram glDeleteProgram;

    internal static string[] ListDevices() {
        using var gl=new CodelangOpenGL(0,null,null);
        return new[]{gl.Name};
    }
    internal CodelangOpenGL(int index, byte[] shader, Buffers.Entry plan) {
        if (index!=0) throw new ArgumentOutOfRangeException(nameof(index),"OpenGL exposes only the default device");
        this.plan=plan;
        context=new CodelangGlContext();
        try {
            glGetError=context.Load<GetError>("glGetError");
            var text=context.Load<GetString>("glGetString");
            var integer=context.Load<GetIntegerv>("glGetIntegerv");
            string version=Marshal.PtrToStringAnsi(text(0x1F02));
            string renderer=Marshal.PtrToStringAnsi(text(0x1F01));
            integer(0x821B,out int major);
            integer(0x821C,out int minor);
            int level=10*major+minor;
            if (level<43) throw new NotSupportedException("Need desktop OpenGL 4.3 or newer, found "+version);
            bool core=level>=46, spirv=core;
            if (!core) {
                var extension=context.Load<GetStringi>("glGetStringi");
                integer(0x821D,out int count);
                for (uint i=0;i<count;i++) {
                    if (Marshal.PtrToStringAnsi(extension(0x1F03,i))=="GL_ARB_gl_spirv") { spirv=true; break; }
                }
            }
            integer(0x90DE,out blockBytes);
            integer(0x90DB,out int blocks);
            integer(0x90EB,out int invocations);
            var indexed=context.Load<GetIntegeri_v>("glGetIntegeri_v");
            indexed(0x91BE,0,out groupLimit);
            indexed(0x91BF,0,out int width);
            Check("query compute capabilities");
            bool supported=spirv && blocks>=2 && width>=64 && invocations>=64 && blockBytes>=16776960 && groupLimit>=65535;
            Name=$"{renderer} OpenGL {version} spirv={spirv} compute={supported} blockBytes={blockBytes} groupsX={groupLimit}";
            if (shader!=null && !supported) throw new NotSupportedException("Need SPIR-V compute support on "+Name);
            glGenBuffers=context.Load<GenBuffers>("glGenBuffers");
            glBindBuffer=context.Load<BindBuffer>("glBindBuffer");
            glBufferData=context.Load<BufferData>("glBufferData");
            glBufferSubData=context.Load<BufferSubData>("glBufferSubData");
            glGetBufferSubData=context.Load<GetBufferSubData>("glGetBufferSubData");
            glDeleteBuffers=context.Load<DeleteBuffers>("glDeleteBuffers");
            glCopyBufferSubData=context.Load<CopyBufferSubData>("glCopyBufferSubData");
            glBindBufferRange=context.Load<BindBufferRange>("glBindBufferRange");
            glMemoryBarrier=context.Load<MemoryBarrier>("glMemoryBarrier");
            glDispatchCompute=context.Load<DispatchCompute>("glDispatchCompute");
            glFenceSync=context.Load<FenceSync>("glFenceSync");
            glClientWaitSync=context.Load<ClientWaitSync>("glClientWaitSync");
            glDeleteSync=context.Load<DeleteSync>("glDeleteSync");
            glFlush=context.Load<Flush>("glFlush");
            glFinish=context.Load<Finish>("glFinish");
            glUseProgram=context.Load<UseProgram>("glUseProgram");
            glDeleteProgram=context.Load<DeleteProgram>("glDeleteProgram");
            if (shader!=null) Link(shader,core);
        } catch { Dispose(); throw; }
    }
    void Check(string action) {
        uint code=glGetError();
        if (code!=0) throw new InvalidOperationException($"OpenGL {action} failed with 0x{code:X}");
    }
    void Link(byte[] shader, bool core) {
        var delete=context.Load<DeleteShader>("glDeleteShader");
        uint id=context.Load<CreateShader>("glCreateShader")(0x91B9);
        Check("create compute shader");
        try {
            context.Load<ShaderBinary>("glShaderBinary")(1,id,0x9551,shader,shader.Length);
            Check("load SPIR-V");
            context.Load<SpecializeShader>(core ? "glSpecializeShader" : "glSpecializeShaderARB")(id,"main",0,0,0);
            Check("specialize main");
            context.Load<GetShaderiv>("glGetShaderiv")(id,0x8B81,out int compiled);
            if (compiled==0) {
                var log=new StringBuilder(4096);
                context.Load<GetShaderInfoLog>("glGetShaderInfoLog")(id,log.Capacity,out _,log);
                throw new InvalidOperationException("OpenGL shader specialization failed "+log);
            }
            program=context.Load<CreateProgram>("glCreateProgram")();
            context.Load<AttachShader>("glAttachShader")(program,id);
            context.Load<LinkProgram>("glLinkProgram")(program);
            Check("link compute program");
            context.Load<GetProgramiv>("glGetProgramiv")(program,0x8B82,out int linked);
            if (linked==0) {
                var log=new StringBuilder(4096);
                context.Load<GetProgramInfoLog>("glGetProgramInfoLog")(program,log.Capacity,out _,log);
                throw new InvalidOperationException("OpenGL program link failed "+log);
            }
            glUseProgram(program);
            Check("use compute program");
        } finally { delete(id); }
    }
    sealed class ObjectBuffer : Buffers.Allocation {
        readonly CodelangOpenGL gl;
        internal readonly uint id;
        internal bool shaderAccess;
        internal ObjectBuffer(CodelangOpenGL gl, int bytes) {
            this.gl=gl;
            Size=bytes;
            gl.context.Check();
            gl.glGenBuffers(1,out id);
            try {
                gl.glBindBuffer(CopyWrite,id);
                gl.Check("bind new buffer");
                gl.glBufferData(CopyWrite,bytes,0,0x88EA); // DYNAMIC_COPY
                gl.Check("allocate buffer");
            } catch { Dispose(); throw; }
        }
        internal override void Access(int offset, byte[] value, bool write) {
            gl.context.Check();
            // gpuHost already checked ownership and completion. Any past
            // shader use still needs visibility to the buffer update API.
            if (shaderAccess) gl.Barrier(write ? 6 : 1,value.Length,0);
            gl.glBindBuffer(write ? CopyWrite : CopyRead,id);
            gl.Check("bind host buffer");
            if (write) gl.glBufferSubData(CopyWrite,offset,value.Length,value);
            else gl.glGetBufferSubData(CopyRead,offset,value.Length,value);
            gl.Check(write ? "upload" : "readback");
            shaderAccess=false;
        }
        public override void Dispose() {
            gl.context.Check();
            gl.glDeleteBuffers(1,id);
        }
    }
    public Buffers.Allocation Allocate(int bytes, Buffers.Usage role) => new ObjectBuffer(this,bytes);

    // A single queue owns this frame. No per-command native allocation.
    readonly long[] frame=new long[6];
    void Barrier(int hazards, int bytes, int groups) {
        frame[0]=hazards;
        frame[1]=bytes;
        frame[2]=groups;
        frame[3]=blockBytes;
        frame[4]=groupLimit;
        if (plan(1,6,frame)!=0) throw new InvalidOperationException("GPU contract rejected OpenGL command");
        if (frame[5]!=0) glMemoryBarrier(checked((uint)frame[5]));
    }
    public void Submit(Buffers.Allocation src, int start, Buffers.Allocation dst, int offset, int bytes, int hazards, int groups, Buffers.Order order) {
        context.Check();
        var a=(ObjectBuffer)src;
        var b=(ObjectBuffer)dst;
        pending.EnsureCapacity(pending.Count+1);
        Barrier(hazards,bytes,groups);
        if (groups==0) {
            glBindBuffer(CopyRead,a.id);
            glBindBuffer(CopyWrite,b.id);
            Check("bind copy buffers");
            glCopyBufferSubData(CopyRead,CopyWrite,start,offset,bytes);
        } else {
            // Restrict both runtime array lengths even when the allocation
            // is larger. Remaining invocations branch around the load/store.
            glBindBufferRange(Storage,0,a.id,0,bytes);
            glBindBufferRange(Storage,1,b.id,0,bytes);
            Check("bind storage ranges");
            glDispatchCompute((uint)groups,1,1);
            a.shaderAccess=b.shaderAccess=true;
        }
        Signal();
    }
    // Both graphics and compute advance the same queue serial.
    void Signal() {
        Check("submit");
        var fence=glFenceSync(0x9117,0);
        if (fence==0) throw new InvalidOperationException("OpenGL fence creation failed");
        pending.Enqueue(fence);
        glFlush();
        Check("flush");
    }
    public bool FinishFirst(bool wait) {
        context.Check();
        var fence=pending.Peek();
        while (true) {
            uint result=glClientWaitSync(fence,0,wait ? 1000000000UL : 0);
            if (result==0x911B) {
                if (!wait) return false;
                continue;
            }
            if (result!=0x911A && result!=0x911C) throw new InvalidOperationException("OpenGL wait failed");
            glDeleteSync(pending.Dequeue());
            Check("retire fence");
            return true;
        }
    }
    public bool Drain() {
        context.Check();
        // A submit might have issued work but failed to create its fence.
        // Reserve a full finish for shutdown, never for an ordinary submit.
        glFinish();
        bool healthy=glGetError()==0;
        while (pending.Count>0) glDeleteSync(pending.Dequeue());
        return healthy;
    }
    public void Dispose() {
        graphics?.Dispose();
        if (program!=0) {
            glUseProgram(0);
            glDeleteProgram(program);
            program=0;
        }
        context.Dispose();
    }
}
