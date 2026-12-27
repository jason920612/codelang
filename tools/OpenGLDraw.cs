// The graphics queue uses the same GL context, buffer names, fences and
// retirement list as copies. ReadFrame and ReadTexture explicitly download pixels.
using System;
using System.Runtime.InteropServices;
using System.Text;
using Buffers = CodelangBuffers;

internal sealed partial class CodelangOpenGL : Buffers.Renderer {
    const uint Fbo=0x8D40, Rbo=0x8D41, Texture2D=0x0DE1, Rgba=0x1908, UByte=0x1401;
    Graphics graphics;

    sealed class Graphics : IDisposable {
        readonly CodelangOpenGL gl;
        readonly uint program, vao;
        internal readonly Buffers.Sampler[] samplers=new Buffers.Sampler[18];
        delegate void ShaderSource(uint shader, int count, in IntPtr source, IntPtr length);
        delegate void CompileShader(uint shader);
        internal delegate void GenVertexArrays(int count, out uint id);
        internal delegate void BindVertexArray(uint id);
        internal delegate void DeleteVertexArrays(int count, in uint id);
        internal delegate void EnableVertexAttribArray(uint index);
        internal delegate void VertexAttribPointer(uint index, int count, uint type, byte normalized, int stride, IntPtr offset);
        internal delegate void GenTextures(int count, out uint id);
        internal delegate void BindTexture(uint target, uint id);
        internal delegate void TexParameteri(uint target, uint key, int value);
        internal delegate void TexImage2D(uint target, int level, int format, int width, int height, int border, uint source, uint type, [In] byte[] data);
        internal delegate void TexSubImage2D(uint target, int level, int x, int y, int width, int height, uint format, uint type, [In] byte[] data);
        internal delegate void GetTexImage(uint target, int level, uint format, uint type, [Out] byte[] data);
        internal delegate void GenSamplers(int count, out uint id);
        internal delegate void SamplerParameteri(uint id, uint key, int value);
        internal delegate void BindSampler(uint unit, uint id);
        internal delegate void DeleteSamplers(int count, in uint id);
        internal delegate void DeleteTextures(int count, in uint id);
        internal delegate void GenFramebuffers(int count, out uint id);
        internal delegate void BindFramebuffer(uint target, uint id);
        internal delegate void DeleteFramebuffers(int count, in uint id);
        internal delegate uint CheckFramebufferStatus(uint target);
        internal delegate void GenRenderbuffers(int count, out uint id);
        internal delegate void BindRenderbuffer(uint target, uint id);
        internal delegate void RenderbufferStorage(uint target, uint format, int width, int height);
        internal delegate void FramebufferRenderbuffer(uint target, uint attachment, uint kind, uint image);
        internal delegate void DeleteRenderbuffers(int count, in uint id);
        internal delegate void Enable(uint value);
        internal delegate void ClearColor(float r,float g,float b,float a);
        internal delegate void Clear(uint mask);
        internal delegate void Viewport(int x,int y,int w,int h);
        internal delegate void UniformMatrix4fv(int slot, int count, byte transpose, [In] float[] data);
        internal delegate void Uniform4fv(int slot, int count, [In] float[] data);
        internal delegate void Uniform3fv(int slot, int count, [In] float[] data);
        internal delegate void DrawElements(uint mode, int count, uint type, IntPtr offset);
        internal delegate void ReadPixels(int x,int y,int w,int h,uint format,uint type,[Out] byte[] pixels);
        internal readonly GenVertexArrays glGenVertexArrays;
        internal readonly BindVertexArray glBindVertexArray;
        internal readonly DeleteVertexArrays glDeleteVertexArrays;
        internal readonly EnableVertexAttribArray glEnableVertexAttribArray;
        internal readonly VertexAttribPointer glVertexAttribPointer;
        internal readonly GenTextures glGenTextures;
        internal readonly BindTexture glBindTexture;
        internal readonly TexParameteri glTexParameteri;
        internal readonly TexImage2D glTexImage2D;
        internal readonly TexSubImage2D glTexSubImage2D;
        internal readonly GetTexImage glGetTexImage;
        internal readonly GenSamplers glGenSamplers;
        internal readonly SamplerParameteri glSamplerParameteri;
        internal readonly BindSampler glBindSampler;
        internal readonly DeleteSamplers glDeleteSamplers;
        internal readonly DeleteTextures glDeleteTextures;
        internal readonly GenFramebuffers glGenFramebuffers;
        internal readonly BindFramebuffer glBindFramebuffer;
        internal readonly DeleteFramebuffers glDeleteFramebuffers;
        internal readonly CheckFramebufferStatus glCheckFramebufferStatus;
        internal readonly GenRenderbuffers glGenRenderbuffers;
        internal readonly BindRenderbuffer glBindRenderbuffer;
        internal readonly RenderbufferStorage glRenderbufferStorage;
        internal readonly FramebufferRenderbuffer glFramebufferRenderbuffer;
        internal readonly DeleteRenderbuffers glDeleteRenderbuffers;
        internal readonly Enable glEnable;
        internal readonly ClearColor glClearColor;
        internal readonly Clear glClear;
        internal readonly Viewport glViewport;
        internal readonly UniformMatrix4fv glUniformMatrix4fv;
        internal readonly Uniform4fv glUniform4fv;
        internal readonly Uniform3fv glUniform3fv;
        internal readonly DrawElements glDrawElements;
        internal readonly ReadPixels glReadPixels;

        internal Graphics(CodelangOpenGL owner, string vertex, string fragment) {
            gl=owner;
            var ctx=gl.context;
            glGenVertexArrays=ctx.Load<GenVertexArrays>("glGenVertexArrays");
            glBindVertexArray=ctx.Load<BindVertexArray>("glBindVertexArray");
            glDeleteVertexArrays=ctx.Load<DeleteVertexArrays>("glDeleteVertexArrays");
            glEnableVertexAttribArray=ctx.Load<EnableVertexAttribArray>("glEnableVertexAttribArray");
            glVertexAttribPointer=ctx.Load<VertexAttribPointer>("glVertexAttribPointer");
            glGenTextures=ctx.Load<GenTextures>("glGenTextures");
            glBindTexture=ctx.Load<BindTexture>("glBindTexture");
            glTexParameteri=ctx.Load<TexParameteri>("glTexParameteri");
            glTexImage2D=ctx.Load<TexImage2D>("glTexImage2D");
            glTexSubImage2D=ctx.Load<TexSubImage2D>("glTexSubImage2D");
            glGetTexImage=ctx.Load<GetTexImage>("glGetTexImage");
            glGenSamplers=ctx.Load<GenSamplers>("glGenSamplers");
            glSamplerParameteri=ctx.Load<SamplerParameteri>("glSamplerParameteri");
            glBindSampler=ctx.Load<BindSampler>("glBindSampler");
            glDeleteSamplers=ctx.Load<DeleteSamplers>("glDeleteSamplers");
            glDeleteTextures=ctx.Load<DeleteTextures>("glDeleteTextures");
            glGenFramebuffers=ctx.Load<GenFramebuffers>("glGenFramebuffers");
            glBindFramebuffer=ctx.Load<BindFramebuffer>("glBindFramebuffer");
            glDeleteFramebuffers=ctx.Load<DeleteFramebuffers>("glDeleteFramebuffers");
            glCheckFramebufferStatus=ctx.Load<CheckFramebufferStatus>("glCheckFramebufferStatus");
            glGenRenderbuffers=ctx.Load<GenRenderbuffers>("glGenRenderbuffers");
            glBindRenderbuffer=ctx.Load<BindRenderbuffer>("glBindRenderbuffer");
            glRenderbufferStorage=ctx.Load<RenderbufferStorage>("glRenderbufferStorage");
            glFramebufferRenderbuffer=ctx.Load<FramebufferRenderbuffer>("glFramebufferRenderbuffer");
            glDeleteRenderbuffers=ctx.Load<DeleteRenderbuffers>("glDeleteRenderbuffers");
            glEnable=ctx.Load<Enable>("glEnable");
            glClearColor=ctx.Load<ClearColor>("glClearColor");
            glClear=ctx.Load<Clear>("glClear");
            glViewport=ctx.Load<Viewport>("glViewport");
            glUniformMatrix4fv=ctx.Load<UniformMatrix4fv>("glUniformMatrix4fv");
            glUniform4fv=ctx.Load<Uniform4fv>("glUniform4fv");
            glUniform3fv=ctx.Load<Uniform3fv>("glUniform3fv");
            glDrawElements=ctx.Load<DrawElements>("glDrawElements");
            glReadPixels=ctx.Load<ReadPixels>("glReadPixels");
            try {
                program=ctx.Load<CreateProgram>("glCreateProgram")();
                Attach(0x8B31,vertex);
                Attach(0x8B30,fragment);
                ctx.Load<LinkProgram>("glLinkProgram")(program);
                ctx.Load<GetProgramiv>("glGetProgramiv")(program,0x8B82,out int linked);
                if (linked==0) {
                    var log=new StringBuilder(4096);
                    ctx.Load<GetProgramInfoLog>("glGetProgramInfoLog")(program,log.Capacity,out _,log);
                    throw new InvalidOperationException("Mesh link failed "+log);
                }
                gl.glUseProgram(program);
                glGenVertexArrays(1,out vao);
                glBindVertexArray(vao);
                for (uint i=0;i<3;i++) glEnableVertexAttribArray(i);
                glEnable(0x0B71); // depth test
                glClearColor(0.039f,0.067f,0.125f,1);
                gl.Check("initialize mesh pipeline");
            } catch { Dispose(); throw; }
        }
        void Attach(uint kind, string text) {
            var ctx=gl.context;
            var delete=ctx.Load<DeleteShader>("glDeleteShader");
            uint shader=ctx.Load<CreateShader>("glCreateShader")(kind);
            try {
                IntPtr source=Marshal.StringToCoTaskMemUTF8(text);
                try { ctx.Load<ShaderSource>("glShaderSource")(shader,1,source,0); }
                finally { Marshal.FreeCoTaskMem(source); }
                ctx.Load<CompileShader>("glCompileShader")(shader);
                ctx.Load<GetShaderiv>("glGetShaderiv")(shader,0x8B81,out int compiled);
                if (compiled==0) {
                    var log=new StringBuilder(4096);
                    ctx.Load<GetShaderInfoLog>("glGetShaderInfoLog")(shader,log.Capacity,out _,log);
                    throw new InvalidOperationException("Mesh shader failed "+log);
                }
                ctx.Load<AttachShader>("glAttachShader")(program,shader);
            } finally { delete(shader); }
        }
        internal void Render(Buffers.Frame target, float[] matrix, Buffers.Model[] models) {
            glBindFramebuffer(Fbo,((Image)target.image.Data).id);
            glViewport(0,0,target.Width,target.Height);
            glUniformMatrix4fv(0,1,0,matrix);
            gl.Check("select frame");
            glClear(0x4100); // color and depth
            foreach (var model in models) {
                gl.glBindBuffer(0x8892,((ObjectBuffer)model.mesh.vertex.Data).id);
                gl.glBindBuffer(0x8893,((ObjectBuffer)model.mesh.index.Data).id);
                glVertexAttribPointer(0,3,0x1406,0,32,0);
                glVertexAttribPointer(1,3,0x1406,0,32,12);
                glVertexAttribPointer(2,2,0x1406,0,32,24);
                glBindTexture(Texture2D,((Image)model.texture.image.Data).id);
                glBindSampler(0,model.sampler?.id ?? 0);
                glUniform4fv(4,1,model.transform);
                glUniform3fv(5,1,model.tint);
                gl.Check("bind mesh");
                glDrawElements(4,model.mesh.IndexCount,0x1405,0); // uint32 triangles
                gl.Check("draw mesh");
            }
        }
        public void Dispose() {
            foreach (var sampler in samplers)
                if (sampler!=null) glDeleteSamplers(1,sampler.id);
            if (vao!=0) glDeleteVertexArrays(1,vao);
            if (program!=0) {
                gl.glUseProgram(0);
                gl.glDeleteProgram(program);
            }
        }
    }

    sealed class Image : Buffers.Allocation {
        readonly CodelangOpenGL gl;
        readonly Graphics api;
        internal readonly uint id;
        readonly uint color, depth;
        readonly int width, height;
        readonly bool target;
        internal Image(CodelangOpenGL gl, int width, int height, bool target) {
            this.gl=gl;
            api=gl.graphics;
            this.width=width;
            this.height=height;
            this.target=target;
            Size=(long)width*height*(target ? 8 : 4);
            gl.context.Check();
            try {
                if (target) {
                    api.glGenFramebuffers(1,out id);
                    api.glBindFramebuffer(Fbo,id);
                    gl.Check("create framebuffer");
                    api.glGenRenderbuffers(1,out color);
                    api.glGenRenderbuffers(1,out depth);
                    Attach(color,0x8058,0x8CE0); // RGBA8
                    Attach(depth,0x88F0,0x821A); // DEPTH24_STENCIL8
                    if (api.glCheckFramebufferStatus(Fbo)!=0x8CD5)
                        throw new InvalidOperationException("Incomplete framebuffer");
                } else {
                    api.glGenTextures(1,out id);
                    api.glBindTexture(Texture2D,id);
                    api.glTexParameteri(Texture2D,0x2801,0x2601); // linear min/mag, repeat
                    api.glTexParameteri(Texture2D,0x2800,0x2601);
                }
                gl.Check("create image");
            } catch { Dispose(); throw; }
        }
        void Attach(uint buffer, uint format, uint attachment) {
            api.glBindRenderbuffer(Rbo,buffer);
            api.glRenderbufferStorage(Rbo,format,width,height);
            api.glFramebufferRenderbuffer(Fbo,attachment,Rbo,buffer);
            gl.Check("attach renderbuffer");
        }
        internal void Patch(int x, int y, int w, int h, byte[] data) {
            gl.context.Check();
            if (target || x<0 || y<0 || w<1 || h<1 || w>width-x || h>height-y || data.Length!=w*h*4)
                throw new InvalidOperationException("Invalid texture patch");
            api.glBindTexture(Texture2D,id);
            gl.Check("bind texture for editing");
            api.glTexSubImage2D(Texture2D,0,x,y,w,h,Rgba,UByte,data);
            gl.Check("update texture");
        }
        internal override void Access(int offset, byte[] value, bool write) {
            gl.context.Check();
            if (offset!=0 || value.Length!=width*height*4 || (target && write))
                throw new InvalidOperationException("Invalid image access");
            if (target) {
                api.glBindFramebuffer(Fbo,id);
                gl.Check("bind frame for reading");
                api.glReadPixels(0,0,width,height,Rgba,UByte,value);
            } else {
                api.glBindTexture(Texture2D,id);
                gl.Check("bind texture");
                if (write) api.glTexImage2D(Texture2D,0,0x8058,width,height,0,Rgba,UByte,value);
                else api.glGetTexImage(Texture2D,0,Rgba,UByte,value);
            }
            gl.Check("access image");
        }
        public override void Dispose() {
            gl.context.Check();
            if (target) {
                if (id!=0) api.glDeleteFramebuffers(1,id);
                if (color!=0) api.glDeleteRenderbuffers(1,color);
                if (depth!=0) api.glDeleteRenderbuffers(1,depth);
            } else if (id!=0) api.glDeleteTextures(1,id);
        }
    }
    internal void EnableGraphics(string vertex, string fragment) {
        context.Check();
        graphics=new Graphics(this,vertex,fragment);
    }
    public Buffers.Allocation NewImage(int width, int height, bool target) => new Image(this,width,height,target);
    public void Patch(Buffers.Allocation texture, int x, int y, int width, int height, byte[] rgba) =>
        ((Image)texture).Patch(x,y,width,height,rgba);

    // Queue-owned immutable objects live until Drain, so repeated requests
    // and queued draws can always share the same native name.
    public bool Owns(Buffers.Sampler sampler) => graphics.samplers[sampler.slot]==sampler;
    public Buffers.Sampler GetSampler(int slot, int filter, int u, int v) {
        context.Check();
        var cached=graphics.samplers[slot];
        if (cached!=null) return cached;
        graphics.glGenSamplers(1,out uint id);
        try {
            Check("create sampler");
            graphics.glSamplerParameteri(id,0x2801,filter); // MIN_FILTER
            graphics.glSamplerParameteri(id,0x2800,filter); // MAG_FILTER
            graphics.glSamplerParameteri(id,0x2802,u); // WRAP_S
            graphics.glSamplerParameteri(id,0x2803,v); // WRAP_T
            Check("configure sampler");
            return graphics.samplers[slot]=new Buffers.Sampler(slot,id);
        } catch {
            if (id!=0) graphics.glDeleteSamplers(1,id);
            throw;
        }
    }
    public void Draw(Buffers.Frame target, float[] matrix, Buffers.Model[] models) {
        context.Check();
        pending.EnsureCapacity(pending.Count+1);
        graphics.Render(target,matrix,models);
        Signal();
    }
}
