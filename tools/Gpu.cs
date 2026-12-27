// Optional Windows AMD64 bridge. All GL objects belong to one private
// unshared context. Destroying it also retires partially built resources.
using System;
using System.Text;
using System.Runtime.InteropServices;

public sealed class CodelangGpu : IDisposable {
    [DllImport("user32")] static extern IntPtr GetDC(IntPtr window);
    [DllImport("user32")] static extern int ReleaseDC(IntPtr window, IntPtr dc);
    [DllImport("gdi32")] static extern int GetPixelFormat(IntPtr dc);
    [DllImport("gdi32")] static extern int ChoosePixelFormat(IntPtr dc, byte[] format);
    [DllImport("gdi32")] static extern bool SetPixelFormat(IntPtr dc, int index, byte[] format);
    [DllImport("gdi32")] static extern bool SwapBuffers(IntPtr dc);
    [DllImport("opengl32")] static extern IntPtr wglCreateContext(IntPtr dc);
    [DllImport("opengl32")] static extern bool wglMakeCurrent(IntPtr dc, IntPtr context);
    [DllImport("opengl32")] static extern bool wglDeleteContext(IntPtr context);
    [DllImport("opengl32")] static extern IntPtr wglGetCurrentContext();
    [DllImport("opengl32", ExactSpelling=true)] static extern IntPtr wglGetProcAddress(string name);
    [DllImport("opengl32")] static extern IntPtr glGetString(uint name);
    [DllImport("opengl32")] static extern uint glGetError();
    [DllImport("opengl32")] static extern void glFinish();
    [DllImport("opengl32")] static extern void glClearColor(float r, float g, float b, float a);
    [DllImport("opengl32")] static extern void glClear(uint mask);
    [DllImport("opengl32")] static extern void glEnable(uint capability);
    [DllImport("opengl32")] static extern void glViewport(int x, int y, int width, int height);
    [DllImport("opengl32")] static extern void glDrawElements(uint mode, int count, uint type, nint offset);
    [DllImport("opengl32")] static extern void glReadPixels(int x, int y, int width, int height, uint format, uint type, [Out] byte[] data);

    // Context-specific extension pointers. Never share these across devices.
    sealed class Api {
        static T Load<T>(string name, bool optional=false) where T:Delegate {
            IntPtr p = wglGetProcAddress(name);
            if (p.ToInt64() >= -1 && p.ToInt64() <= 3) {
                if (optional) return null;
                throw new NotSupportedException("Missing GL entry " + name);
            }
            return Marshal.GetDelegateForFunctionPointer<T>(p);
        }
        public delegate void glGenBuffersFn(int n, out uint handle);
        public delegate void glBindBufferFn(uint target, uint handle);
        public delegate void glBufferDataFn(uint target, nint bytes, IntPtr data, uint usage);
        public delegate void glGenVertexArraysFn(int n, out uint handle);
        public delegate void glBindVertexArrayFn(uint handle);
        public delegate void glEnableVertexAttribArrayFn(uint index);
        public delegate void glVertexAttribPointerFn(uint index, int size, uint type, byte normalize, int stride, nint offset);
        public delegate uint glCreateShaderFn(uint type);
        public delegate void glShaderSourceFn(uint shader, int count, ref IntPtr text, IntPtr lengths);
        public delegate void glCompileShaderFn(uint shader);
        public delegate void glGetShaderivFn(uint shader, uint key, out int value);
        public delegate void glGetShaderInfoLogFn(uint shader, int max, out int used, StringBuilder log);
        public delegate void glDeleteShaderFn(uint shader);
        public delegate uint glCreateProgramFn();
        public delegate void glAttachShaderFn(uint program, uint shader);
        public delegate void glLinkProgramFn(uint program);
        public delegate void glGetProgramivFn(uint program, uint key, out int value);
        public delegate void glGetProgramInfoLogFn(uint program, int max, out int used, StringBuilder log);
        public delegate void glUseProgramFn(uint program);
        public delegate int glGetUniformLocationFn(uint program, string name);
        public delegate void glUniformMatrix4fvFn(int location, int count, byte transpose, float[] matrix);
        public delegate void glUniform3fvFn(int location, int count, float[] tint);
        public delegate void glGenFramebuffersFn(int n, out uint framebuffer);
        public delegate void glBindFramebufferFn(uint target, uint framebuffer);
        public delegate void glGenRenderbuffersFn(int n, out uint attachment);
        public delegate void glBindRenderbufferFn(uint target, uint attachment);
        public delegate void glRenderbufferStorageFn(uint target, uint format, int width, int height);
        public delegate void glFramebufferRenderbufferFn(uint target, uint point, uint kind, uint attachment);
        public delegate uint glCheckFramebufferStatusFn(uint target);
        public delegate void glBlitFramebufferFn(int x0,int y0,int x1,int y1,int a0,int b0,int a1,int b1,uint mask,uint filter);
        public delegate uint ResetStatus();
        public readonly glGenBuffersFn glGenBuffers = Load<glGenBuffersFn>("glGenBuffers");
        public readonly glBindBufferFn glBindBuffer = Load<glBindBufferFn>("glBindBuffer");
        public readonly glBufferDataFn glBufferData = Load<glBufferDataFn>("glBufferData");
        public readonly glGenVertexArraysFn glGenVertexArrays = Load<glGenVertexArraysFn>("glGenVertexArrays");
        public readonly glBindVertexArrayFn glBindVertexArray = Load<glBindVertexArrayFn>("glBindVertexArray");
        public readonly glEnableVertexAttribArrayFn glEnableVertexAttribArray = Load<glEnableVertexAttribArrayFn>("glEnableVertexAttribArray");
        public readonly glVertexAttribPointerFn glVertexAttribPointer = Load<glVertexAttribPointerFn>("glVertexAttribPointer");
        public readonly glCreateShaderFn glCreateShader = Load<glCreateShaderFn>("glCreateShader");
        public readonly glShaderSourceFn glShaderSource = Load<glShaderSourceFn>("glShaderSource");
        public readonly glCompileShaderFn glCompileShader = Load<glCompileShaderFn>("glCompileShader");
        public readonly glGetShaderivFn glGetShaderiv = Load<glGetShaderivFn>("glGetShaderiv");
        public readonly glGetShaderInfoLogFn glGetShaderInfoLog = Load<glGetShaderInfoLogFn>("glGetShaderInfoLog");
        public readonly glDeleteShaderFn glDeleteShader = Load<glDeleteShaderFn>("glDeleteShader");
        public readonly glCreateProgramFn glCreateProgram = Load<glCreateProgramFn>("glCreateProgram");
        public readonly glAttachShaderFn glAttachShader = Load<glAttachShaderFn>("glAttachShader");
        public readonly glLinkProgramFn glLinkProgram = Load<glLinkProgramFn>("glLinkProgram");
        public readonly glGetProgramivFn glGetProgramiv = Load<glGetProgramivFn>("glGetProgramiv");
        public readonly glGetProgramInfoLogFn glGetProgramInfoLog = Load<glGetProgramInfoLogFn>("glGetProgramInfoLog");
        public readonly glUseProgramFn glUseProgram = Load<glUseProgramFn>("glUseProgram");
        public readonly glGetUniformLocationFn glGetUniformLocation = Load<glGetUniformLocationFn>("glGetUniformLocation");
        public readonly glUniformMatrix4fvFn glUniformMatrix4fv = Load<glUniformMatrix4fvFn>("glUniformMatrix4fv");
        public readonly glUniform3fvFn glUniform3fv = Load<glUniform3fvFn>("glUniform3fv");
        public readonly glGenFramebuffersFn glGenFramebuffers = Load<glGenFramebuffersFn>("glGenFramebuffers");
        public readonly glBindFramebufferFn glBindFramebuffer = Load<glBindFramebufferFn>("glBindFramebuffer");
        public readonly glGenRenderbuffersFn glGenRenderbuffers = Load<glGenRenderbuffersFn>("glGenRenderbuffers");
        public readonly glBindRenderbufferFn glBindRenderbuffer = Load<glBindRenderbufferFn>("glBindRenderbuffer");
        public readonly glRenderbufferStorageFn glRenderbufferStorage = Load<glRenderbufferStorageFn>("glRenderbufferStorage");
        public readonly glFramebufferRenderbufferFn glFramebufferRenderbuffer = Load<glFramebufferRenderbufferFn>("glFramebufferRenderbuffer");
        public readonly glCheckFramebufferStatusFn glCheckFramebufferStatus = Load<glCheckFramebufferStatusFn>("glCheckFramebufferStatus");
        public readonly glBlitFramebufferFn glBlitFramebuffer = Load<glBlitFramebufferFn>("glBlitFramebuffer");
        public readonly ResetStatus reset = Load<ResetStatus>("glGetGraphicsResetStatus", true)
            ?? Load<ResetStatus>("glGetGraphicsResetStatusARB", true);
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    delegate int Entry(ulong version, ulong count, IntPtr frame);
    enum Op { Upload, Resize, Draw, Finish, Lose, Close }
    readonly Entry step, camera;
    readonly int thread = Environment.CurrentManagedThreadId;
    readonly IntPtr window;
    IntPtr dc, context;
    Api api;
    readonly long[] state = new long[14];
    readonly double[] projection = new double[23];
    readonly float[] matrix = new float[16];
    readonly float[] material = { 1, 1, 1 };
    int matrixSlot, tintSlot;
    uint fbo, color, depth;
    bool disposed, failed;
    public string Renderer { get; private set; }
    public long Phase => state[0];

    static void Invoke(Entry entry, Array cells) {
        var pin = GCHandle.Alloc(cells, GCHandleType.Pinned);
        try {
            int code = entry(1, (ulong)cells.Length, pin.AddrOfPinnedObject());
            if (code != 0) throw new InvalidOperationException("Codelang rejected call, status " + code);
        } finally { pin.Free(); }
    }
    void Step(Op op, int w=0, int h=0) {
        state[3]=(int)op;
        state[11]=w;
        state[12]=h;
        Invoke(step, state);
        if (state[0] != state[13]) throw new InvalidOperationException("Phase writeback failed");
    }
    void CheckThread() {
        if (thread != Environment.CurrentManagedThreadId)
            throw new InvalidOperationException("GPU context belongs to its creating thread");
    }
    void CheckDevice() {
        if (wglGetCurrentContext() != context || (api.reset != null && api.reset() != 0))
            throw new InvalidOperationException("Rendering context lost");
        uint e = glGetError();
        if (e != 0) throw new InvalidOperationException("GL error " + e.ToString("X"));
    }
    void Lose() {
        failed = true;
        Step(Op.Lose);
    }

    public CodelangGpu(IntPtr hwnd, IntPtr stepAddress, IntPtr cameraAddress, bool badShader) {
        if (hwnd == IntPtr.Zero || wglGetCurrentContext()!=IntPtr.Zero)
            throw new InvalidOperationException("Use a dedicated window thread without another GL context");
        window = hwnd;
        step = Marshal.GetDelegateForFunctionPointer<Entry>(stepAddress);
        camera = Marshal.GetDelegateForFunctionPointer<Entry>(cameraAddress);
        try {
            dc = GetDC(window);
            if (dc == IntPtr.Zero) throw new InvalidOperationException("Window DC unavailable");
            if (GetPixelFormat(dc)==0) {
                // PIXELFORMATDESCRIPTOR, RGBA, double buffering, draw to window.
                var format = new byte[40];
                format[0]=40; format[2]=1; format[4]=0x25; format[9]=32; format[23]=24;
                int index=ChoosePixelFormat(dc,format);
                if (index==0 || !SetPixelFormat(dc,index,format))
                    throw new InvalidOperationException("OpenGL pixel format unavailable");
            }
            context=wglCreateContext(dc);
            if (context==IntPtr.Zero || !wglMakeCurrent(dc,context))
                throw new InvalidOperationException("Cannot activate WGL context");
            api=new Api();
            Renderer=Marshal.PtrToStringAnsi(glGetString(0x1F01));
            Compile(badShader);
            Cube();
            api.glGenFramebuffers(1,out fbo);
            api.glGenRenderbuffers(1,out color);
            api.glGenRenderbuffers(1,out depth);
            glEnable(0x0B71); // DEPTH_TEST, default LESS
            glClearColor(0.032f,0.062f,0.113f,1);
            CheckDevice();
        } catch { Dispose(); throw; }
    }

    void Shader(uint program, uint kind, string code) {
        uint id = api.glCreateShader(kind);
        IntPtr source = Marshal.StringToHGlobalAnsi(code);
        try {
            api.glShaderSource(id,1,ref source,IntPtr.Zero);
            api.glCompileShader(id);
            api.glGetShaderiv(id,0x8B81,out int ok);
            if (ok==0) {
                var log=new StringBuilder(2048);
                api.glGetShaderInfoLog(id,log.Capacity,out _,log);
                throw new InvalidOperationException("Shader compile failed: "+log);
            }
            api.glAttachShader(program,id);
        } finally {
            Marshal.FreeHGlobal(source);
            api.glDeleteShader(id);
        }
    }
    void Compile(bool badShader) {
        uint program=api.glCreateProgram();
        Shader(program,0x8B31,@"#version 330 core
layout(location=0) in vec3 position;
layout(location=1) in vec3 albedo;
uniform mat4 camera;
out vec3 color;
void main() {
    gl_Position = camera * vec4(position,1.0);
    color = albedo * (0.90 + 0.10*position.y);
}");
        Shader(program,0x8B30,badShader ? "invalid shader" : @"#version 330 core
in vec3 color;
uniform vec3 material;
out vec4 pixel;
void main() { pixel = vec4(color*material,1.0); }");
        api.glLinkProgram(program);
        api.glGetProgramiv(program,0x8B82,out int linked);
        if (linked==0) {
            var log=new StringBuilder(2048);
            api.glGetProgramInfoLog(program,log.Capacity,out _,log);
            throw new InvalidOperationException("Shader link failed: "+log);
        }
        api.glUseProgram(program);
        matrixSlot=api.glGetUniformLocation(program,"camera");
        tintSlot=api.glGetUniformLocation(program,"material");
        if (matrixSlot<0 || tintSlot<0) throw new InvalidOperationException("Missing shader uniform");
    }
    void Upload(uint target, Array values) {
        api.glGenBuffers(1,out uint buffer);
        api.glBindBuffer(target,buffer);
        var pin=GCHandle.Alloc(values,GCHandleType.Pinned);
        try { api.glBufferData(target,Buffer.ByteLength(values),pin.AddrOfPinnedObject(),0x88E4); }
        finally { pin.Free(); }
    }
    void Cube() {
        // Emit the near face before the far one. At zero rotation depth
        // must preserve the near teal face over the final red face.
        int[] corners = {4,5,7,6, 5,1,3,7, 6,7,3,2, 0,4,6,2, 0,1,5,4, 1,0,2,3};
        float[] colors = {.13f,.86f,.76f, .18f,.39f,.93f, .98f,.76f,.29f,
                          .49f,.34f,.90f, .11f,.59f,.84f, .95f,.24f,.19f};
        float[] vertices=new float[corners.Length*6];
        uint[] indices=new uint[36];
        int[] order={0,1,2,0,2,3};
        for (int i=0;i<corners.Length;i++) {
            for (int j=0;j<3;j++) {
                vertices[6*i+j]=(corners[i] & (1<<j))==0 ? -1 : 1;
                vertices[6*i+j+3]=colors[(i/4)*3+j];
            }
        }
        for (int i=0;i<indices.Length;i++) {
            indices[i]=(uint)(i/6*4+order[i%6]);
            state[8]=Math.Max(state[8],indices[i]);
        }
        const int stride=6*sizeof(float);
        state[4]=Buffer.ByteLength(vertices);
        state[5]=stride;
        state[6]=Buffer.ByteLength(indices);
        state[7]=indices.Length;
        state[9]=Buffer.ByteLength(matrix);
        state[10]=Buffer.ByteLength(material);
        Step(Op.Upload);
        api.glGenVertexArrays(1,out uint vao);
        api.glBindVertexArray(vao);
        Upload(0x8892,vertices);
        Upload(0x8893,indices);
        for (uint i=0;i<2;i++) {
            api.glEnableVertexAttribArray(i);
            api.glVertexAttribPointer(i,3,0x1406,0,stride,(int)i*3*sizeof(float));
        }
    }

    const uint Framebuffer=0x8D40, Renderbuffer=0x8D41;
    void Attach(uint buffer, uint kind, uint point, int w, int h) {
        api.glBindRenderbuffer(Renderbuffer,buffer);
        api.glRenderbufferStorage(Renderbuffer,kind,w,h);
        api.glFramebufferRenderbuffer(Framebuffer,point,Renderbuffer,buffer);
    }
    void Resize(int w,int h) {
        Step(Op.Resize,w,h);
        if (w==0 || h==0) return;
        api.glBindFramebuffer(Framebuffer,fbo);
        Attach(color,0x8058,0x8CE0,w,h); // RGBA8
        Attach(depth,0x88F0,0x821A,w,h); // DEPTH24_STENCIL8
        if (api.glCheckFramebufferStatus(Framebuffer)!=0x8CD5)
            throw new InvalidOperationException("Incomplete color/depth target");
        glViewport(0,0,w,h);
        CheckDevice();
    }
    public byte[] Render(int w,int h,double yaw,double pitch,bool readback) {
        CheckThread();
        if (disposed || failed) throw new ObjectDisposedException("GPU context");
        if (w<0 || h<0 || w>4096 || h>4096) throw new ArgumentOutOfRangeException("extent");
        if (!double.IsFinite(yaw) || !double.IsFinite(pitch)) throw new ArgumentException("Nonfinite angle");
        try {
            CheckDevice();
            if (w!=state[1] || h!=state[2]) Resize(w,h);
            if (w==0 || h==0) return Array.Empty<byte>();
            projection[0]=2.35*Math.Min(w,h)/w;
            projection[1]=2.35*Math.Min(w,h)/h;
            projection[2]=Math.Cos(yaw); projection[3]=Math.Sin(yaw);
            projection[4]=Math.Cos(pitch); projection[5]=Math.Sin(pitch);
            Invoke(camera,projection);
            for (int i=0;i<16;i++) matrix[i]=(float)projection[6+i];
            Step(Op.Draw,w,h);
            api.glBindFramebuffer(Framebuffer,fbo);
            api.glUniformMatrix4fv(matrixSlot,1,0,matrix);
            api.glUniform3fv(tintSlot,1,material);
            glClear(0x4100);
            glDrawElements(4,(int)state[7],0x1405,0);
            byte[] pixels=Array.Empty<byte>();
            if (readback) {
                pixels=new byte[checked(w*h*4)];
                glReadPixels(0,0,w,h,0x80E1,0x1401,pixels); // bottom-up BGRA8
            } else {
                api.glBindFramebuffer(0x8CA9,0); // DRAW_FRAMEBUFFER
                api.glBlitFramebuffer(0,0,w,h,0,0,w,h,0x4000,0x2600);
                if (!SwapBuffers(dc)) throw new InvalidOperationException("Present failed");
            }
            glFinish();
            CheckDevice();
            Step(Op.Finish);
            return pixels;
        } catch { Lose(); throw; }
    }
    public void SimulateLoss() {
        CheckThread();
        if (disposed || failed) throw new ObjectDisposedException("GPU context");
        Lose();
    }
    public void Dispose() {
        CheckThread();
        if (disposed) return;
        try {
            if (state[0]==2) Lose();
            Step(Op.Close);
        } finally {
            if (context!=IntPtr.Zero) {
                if (wglGetCurrentContext()==context && !wglMakeCurrent(IntPtr.Zero,IntPtr.Zero))
                    throw new InvalidOperationException("Failed to detach WGL context");
                if (!wglDeleteContext(context)) throw new InvalidOperationException("Failed to delete WGL context");
                context=IntPtr.Zero;
            }
            if (dc!=IntPtr.Zero) { ReleaseDC(window,dc); dc=IntPtr.Zero; }
            disposed=true;
        }
    }
}
