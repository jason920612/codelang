// Mesh resources use the queue's existing checked allocation, transfer,
// host access and completion rules. Keep their raw buffers private so a
// general GPU write cannot invalidate the index bounds seen at upload.
using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;

public sealed partial class CodelangBuffers {
    public sealed class Mesh {
        internal readonly Buffer vertex, index;
        public double UploadMilliseconds { get; }
        internal Mesh(Buffer vertex, Buffer index, double uploadMilliseconds) {
            this.vertex=vertex; this.index=index; UploadMilliseconds=uploadMilliseconds;
        }
        public int VertexCount => vertex.Capacity/32;
        public int IndexCount => index.Capacity/4;
        public int LastUse => vertex.LastUse;
    }
    public sealed class Texture {
        internal readonly Buffer image;
        internal Texture(Buffer image, int width, int height) { this.image=image; Width=width; Height=height; }
        public int Width { get; }
        public int Height { get; }
        public int LastUse => image.LastUse;
    }
    public sealed class Frame {
        internal readonly Buffer image;
        internal Frame(Buffer image, int width, int height) { this.image=image; Width=width; Height=height; }
        public int Width { get; }
        public int Height { get; }
        public int LastUse => image.LastUse;
    }
    public enum TextureFilter { Nearest, Linear }
    public enum TextureWrap { Repeat, Clamp, Mirror }
    public sealed class Sampler {
        internal readonly int slot;
        internal readonly uint id;
        internal Sampler(int slot, uint id) { this.slot=slot; this.id=id; }
    }
    public sealed class Model {
        internal readonly Mesh mesh;
        internal readonly Texture texture;
        internal readonly Sampler sampler;
        internal readonly float[] transform, tint;
        internal Model(Mesh mesh, Texture texture, Sampler sampler, float[] transform, float[] tint) {
            this.mesh=mesh; this.texture=texture; this.sampler=sampler; this.transform=transform; this.tint=tint;
        }
    }

    Entry meshRange, imageBytes, texelRegion, samplerPlan, camera, quad, curve, revolve, vertexLimit;
    internal interface Renderer {
        Allocation NewImage(int width,int height,bool target);
        void Patch(Allocation texture,int x,int y,int width,int height,byte[] rgba);
        Sampler GetSampler(int slot,int filter,int u,int v);
        bool Owns(Sampler sampler);
        void Draw(Frame target,float[] matrix,Model[] models);
    }
    Renderer renderer;
    public void EnableGraphics(IntPtr rangeEntry, IntPtr imageBytesEntry, IntPtr regionEntry, IntPtr samplerEntry,
            IntPtr cameraEntry, IntPtr quadEntry,
            IntPtr curveEntry, IntPtr revolveEntry, string vertex, string fragment, IntPtr barrier=default,
            IntPtr limit=default, CodelangGpuBuild shaders=null) {
        Check();
        if (!(driver is Renderer selected) || renderer!=null || kernel!=null)
            throw new InvalidOperationException("Need a dedicated graphics queue");
        meshRange=Marshal.GetDelegateForFunctionPointer<Entry>(rangeEntry);
        imageBytes=Marshal.GetDelegateForFunctionPointer<Entry>(imageBytesEntry);
        texelRegion=Marshal.GetDelegateForFunctionPointer<Entry>(regionEntry);
        samplerPlan=Marshal.GetDelegateForFunctionPointer<Entry>(samplerEntry);
        camera=Marshal.GetDelegateForFunctionPointer<Entry>(cameraEntry);
        quad=Marshal.GetDelegateForFunctionPointer<Entry>(quadEntry);
        curve=Marshal.GetDelegateForFunctionPointer<Entry>(curveEntry);
        revolve=Marshal.GetDelegateForFunctionPointer<Entry>(revolveEntry);
        if (driver is CodelangOpenGL gl) gl.EnableGraphics(vertex,fragment);
        else if (driver is CodelangDirectX12 dx) dx.EnableGraphics(vertex,barrier,limit);
        else if (driver is CodelangMetal metal) metal.EnableGraphics(limit);
        else {
            vertexLimit=Marshal.GetDelegateForFunctionPointer<Entry>(limit);
            ((CodelangVulkan)driver).EnableGraphics(barrier,shaders);
        }
        renderer=selected;
    }
    void Graphics() {
        Check();
        if (renderer==null) throw new InvalidOperationException("Use -Graphics with OpenGL, Vulkan, DirectX12 or Metal");
    }
    static int Invoke(Entry entry, params long[] args) {
        int status=entry(1,(ulong)args.Length,args);
        if (status!=0) throw new ArgumentException("GPU contract rejected graphics command, ABI status "+status);
        return checked((int)args[args.Length-1]);
    }
    public uint[] GridIndices(int columns, int rows, bool alternate) {
        Graphics();
        long vertices=(long)columns*rows;
        if (columns<2 || rows<2 || vertices>67108863) throw new ArgumentOutOfRangeException("grid");
        var data=new uint[checked((columns-1)*(rows-1)*6)];
        long[] args={0,0,0,0,0,0,0,columns,vertices,alternate ? 1 : 0,0};
        int offset=0;
        for (int row=0;row<rows-1;row++) {
            for (int col=0;col<columns-1;col++) {
                args[6]=row*columns+col;
                int count=Invoke(quad,args);
                for (int i=0;i<count;i++) data[offset++]=(uint)args[i];
            }
        }
        return data;
    }
    // Each quadratic segment reuses the endpoint of the preceding one.
    public Mesh Revolve(double[] profile, int segments, int steps) {
        Graphics();
        if (profile==null || profile.Length<6 || (profile.Length-2)%4!=0)
            throw new ArgumentException("Expected one start pair followed by control/end pairs");
        if (steps<1 || segments<3 || segments>67108862) throw new ArgumentOutOfRangeException("subdivisions");
        int pieces=(profile.Length-2)/4;
        int columns=segments+1;
        long rowCount=(long)pieces*steps+1;
        if (rowCount>67108863/columns) throw new ArgumentOutOfRangeException("mesh size");
        int rows=(int)rowCount;
        var vertices=new float[rows*columns*8];
        var sine=new long[columns];
        var cosine=new long[columns];
        for (int col=0;col<segments;col++) {
            double angle=2*Math.PI*col/segments;
            sine[col]=BitConverter.DoubleToInt64Bits(Math.Sin(angle));
            cosine[col]=BitConverter.DoubleToInt64Bits(Math.Cos(angle));
        }
        cosine[segments]=cosine[0];
        var section=new long[12];
        var point=new long[17];
        int offset=0;
        for (int row=0;row<rows;row++) {
            int piece=Math.Min(row/steps,pieces-1);
            for (int k=0;k<6;k++) section[k]=BitConverter.DoubleToInt64Bits(profile[piece*4+k]);
            section[6]=BitConverter.DoubleToInt64Bits((double)(row-piece*steps)/steps);
            Invoke(curve,section);
            Array.Copy(section,7,point,0,4);
            point[7]=BitConverter.DoubleToInt64Bits((double)row/(rows-1));
            for (int col=0;col<columns;col++) {
                point[4]=sine[col];
                point[5]=cosine[col];
                point[6]=BitConverter.DoubleToInt64Bits((double)col/segments);
                Invoke(revolve,point);
                for (int k=0;k<8;k++) vertices[offset++]=(float)BitConverter.Int64BitsToDouble(point[8+k]);
            }
        }
        return CreateMesh(vertices,GridIndices(columns,rows,false));
    }

    // Reduce exactly the immutable byte snapshot submitted to the driver.
    // The public API never accepts a caller's assertion about the maximum.
    int Range(int vertices, int indices, bool isIndex, int first, byte[] data, int prior, int after) {
        uint greatest=0;
        if (isIndex) {
            foreach (uint value in MemoryMarshal.Cast<byte,uint>(data)) greatest=Math.Max(greatest,value);
            if (driver is CodelangVulkan vk) vertices=Invoke(vertexLimit,vertices,vk.fullIndices ? 1 : 0,0);
        } else {
            foreach (float value in MemoryMarshal.Cast<byte,float>(data))
                if (!float.IsFinite(value)) throw new ArgumentException("Nonfinite vertex");
        }
        return Invoke(meshRange,vertices,indices,isIndex ? 1 : 0,first,data.Length/4,greatest,prior,after,0);
    }
    static byte[] Snapshot(Array values) {
        if (values==null) throw new ArgumentNullException(nameof(values));
        var data=new byte[System.Buffer.ByteLength(values)];
        System.Buffer.BlockCopy(values,0,data,0,data.Length);
        return data;
    }
    public Mesh CreateMesh(float[] vertices, uint[] indices) {
        Graphics();
        var v=Snapshot(vertices);
        var i=Snapshot(indices);
        Range(v.Length/32,i.Length/4,false,0,v,0,0);
        Range(v.Length/32,i.Length/4,true,0,i,0,0);
        var vertex=Create(v.Length,Usage.Vertex);
        Buffer index=null;
        try {
            index=Create(i.Length,Usage.Index);
            // CPU time for the two validated uploads, excluding allocation.
            long start=System.Diagnostics.Stopwatch.GetTimestamp();
            Upload(vertex,0,v);
            Upload(index,0,i);
            return new Mesh(vertex,index,System.Diagnostics.Stopwatch.GetElapsedTime(start).TotalMilliseconds);
        } catch {
            if (!failed) {
                if (index!=null) Release(index);
                Release(vertex);
            }
            throw;
        }
    }
    void RequireMesh(Mesh mesh) {
        if (mesh==null) throw new ArgumentNullException(nameof(mesh));
        Check(mesh.vertex);
        Check(mesh.index);
    }
    void Edit(Mesh mesh, int first, int after, Array values, bool index) {
        Graphics();
        RequireMesh(mesh);
        var data=Snapshot(values);
        var dst=index ? mesh.index : mesh.vertex;
        int offset=Range(mesh.VertexCount,mesh.IndexCount,index,first,data,dst.LastUse,after);
        Upload(dst,offset,data);
    }
    public void EditVertices(Mesh mesh, int first, int after, float[] vertices) => Edit(mesh,first,after,vertices,false);
    public void EditIndices(Mesh mesh, int first, int after, uint[] indices) => Edit(mesh,first,after,indices,true);

    Buffer Image(int width, int height, byte[] pixels) {
        Graphics();
        bool target=pixels==null;
        int bytes=Invoke(imageBytes,width,height,target ? 1 : 0,0,0,Completed,0);
        if (pixels!=null && pixels.Length!=bytes) throw new ArgumentException("Expected RGBA8 pixels");
        // Frames allocate and clear RGBA8 plus a four-byte depth attachment.
        // Only the first (color) plane is visible on readback.
        var b=CreateBuffer(bytes,Usage.Staging,()=>renderer.NewImage(width,height,target));
        try {
            if (!target) Upload(b,0,pixels);
            return b;
        } catch {
            if (!failed) Release(b);
            throw;
        }
    }
    public Frame CreateFrame(int width, int height) => new Frame(Image(width,height,null),width,height);
    public Texture CreateTexture(int width, int height, byte[] rgba) =>
        new Texture(Image(width,height,rgba ?? throw new ArgumentNullException(nameof(rgba))),width,height);

    Buffer TextureAccess(Texture texture, int after) {
        Graphics();
        if (texture==null) throw new ArgumentNullException(nameof(texture));
        Check(texture.image);
        Invoke(imageBytes,texture.Width,texture.Height,0,texture.LastUse,after,Completed,0);
        return texture.image;
    }
    public void EditTexture(Texture texture, int x, int y, int width, int height, int after, byte[] rgba) {
        var b=TextureAccess(texture,after);
        if (rgba==null) throw new ArgumentNullException(nameof(rgba));
        long[] args={0,texture.Width,texture.Height,x,y,width,height,rgba.Length,0};
        int span=Invoke(texelRegion,args);
        var next=Plan(b,host,1,args[0],span,Completed);
        try { renderer.Patch(b.Data,x,y,width,height,rgba); }
        catch { failed=true; throw; }
        b.State=next;
    }
    public byte[] ReadTexture(Texture texture, int after) {
        var b=TextureAccess(texture,after);
        return Read(b,0,b.Capacity);
    }
    public Sampler CreateSampler(TextureFilter filter, TextureWrap u, TextureWrap v) {
        Graphics();
        long[] args={0,0,0,(int)filter,(int)u,(int)v,0};
        int slot=Invoke(samplerPlan,args);
        try { return renderer.GetSampler(slot,(int)args[0],(int)args[1],(int)args[2]); }
        catch { failed=true; throw; }
    }
    public byte[] ReadFrame(Frame target) {
        if (target==null) throw new ArgumentNullException(nameof(target));
        Graphics();
        Check(target.image);
        int color=Invoke(imageBytes,target.Width,target.Height,0,target.LastUse,target.LastUse,Completed,0);
        return Read(target.image,0,color);
    }
    public void RetireFrame(Frame target) => Retire(target.image);
    public void RetireTexture(Texture texture) => Retire(texture.image);
    public void RetireMesh(Mesh mesh) {
        RequireMesh(mesh);
        Retire(mesh.vertex);
        Retire(mesh.index);
    }

    public Model Place(Mesh mesh, Texture texture, float x, float y, float z, float scale, float r, float g, float b) =>
        Place(mesh,texture,null,x,y,z,scale,r,g,b);
    public Model Place(Mesh mesh, Texture texture, Sampler sampler, float x, float y, float z, float scale, float r, float g, float b) {
        Graphics();
        RequireMesh(mesh);
        if (texture==null) throw new ArgumentNullException(nameof(texture));
        Check(texture.image);
        if (sampler!=null && !renderer.Owns(sampler)) throw new ArgumentException("Foreign sampler");
        if (!float.IsFinite(x) || !float.IsFinite(y) || !float.IsFinite(z) || !float.IsFinite(scale) ||
            !(scale>0 && r>=0 && r<=1 && g>=0 && g<=1 && b>=0 && b<=1))
            throw new ArgumentException("Invalid transform or material");
        sampler??=CreateSampler(TextureFilter.Linear,TextureWrap.Repeat,TextureWrap.Repeat);
        return new Model(mesh,texture,sampler,new[]{x,y,z,scale},new[]{r,g,b});
    }
    float[] Camera(int width, int height, double yaw, double pitch) {
        if (!double.IsFinite(yaw) || !double.IsFinite(pitch)) throw new ArgumentException("Nonfinite camera angle");
        double extent=2.18*Math.Min(width,height);
        double[] input={extent/width,extent/height,Math.Cos(yaw),Math.Sin(yaw),Math.Cos(pitch),Math.Sin(pitch)};
        var args=new long[23];
        for (int i=0;i<input.Length;i++) args[i]=BitConverter.DoubleToInt64Bits(input[i]);
        Invoke(camera,args);
        var matrix=new float[16];
        for (int i=0;i<16;i++) matrix[i]=(float)BitConverter.Int64BitsToDouble(args[i+6]);
        return matrix;
    }
    public int Draw(Frame target, int after, double yaw, double pitch, params Model[] objects) {
        Graphics();
        if (target==null || objects==null || objects.Length==0) throw new ArgumentException("Missing draw resources");
        Check(target.image);
        int bytes=Invoke(imageBytes,target.Width,target.Height,1,target.LastUse,after,Completed,0);
        var write=Plan(target.image,transfer,1,0,bytes,after,Submitted);
        var matrix=Camera(target.Width,target.Height,yaw,pitch);
        var models=(Model[])objects.Clone();
        var reads=new Dictionary<Buffer,long[]>();
        // These private buffers have only CPU producers (serial zero).
        void Include(Buffer b) {
            if (!reads.ContainsKey(b)) reads.Add(b,Plan(b,transfer,0,0,b.Capacity,0,Submitted));
        }
        foreach (var item in models) {
            if (item==null) throw new ArgumentException("Missing model");
            RequireMesh(item.mesh);
            if (item.sampler!=null && !renderer.Owns(item.sampler)) throw new ArgumentException("Foreign sampler");
            Include(item.mesh.vertex);
            Include(item.mesh.index);
            Include(item.texture.image);
        }
        try { renderer.Draw(target,matrix,models); }
        catch { failed=true; throw; }
        foreach (var read in reads) read.Key.State=read.Value;
        target.image.State=write;
        LastHazards=(int)write[9];
        return ++Submitted;
    }
}
