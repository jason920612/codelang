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
        internal Texture(Buffer image) { this.image=image; }
        public int LastUse => image.LastUse;
    }
    public sealed class Frame {
        internal readonly Buffer image;
        internal Frame(Buffer image, int width, int height) { this.image=image; Width=width; Height=height; }
        public int Width { get; }
        public int Height { get; }
        public int LastUse => image.LastUse;
    }
    public sealed class Model {
        internal readonly Mesh mesh;
        internal readonly Texture texture;
        internal readonly float[] transform, tint;
        internal Model(Mesh mesh, Texture texture, float[] transform, float[] tint) {
            this.mesh=mesh; this.texture=texture; this.transform=transform; this.tint=tint;
        }
    }

    Entry meshRange, surface, camera, quad, curve, revolve;
    CodelangOpenGL renderer;
    public void EnableGraphics(IntPtr rangeEntry, IntPtr surfaceEntry, IntPtr cameraEntry, IntPtr quadEntry,
            IntPtr curveEntry, IntPtr revolveEntry, string vertex, string fragment) {
        Check();
        if (!(driver is CodelangOpenGL gl) || renderer!=null || kernel!=null)
            throw new InvalidOperationException("Need a dedicated OpenGL graphics queue");
        meshRange=Marshal.GetDelegateForFunctionPointer<Entry>(rangeEntry);
        surface=Marshal.GetDelegateForFunctionPointer<Entry>(surfaceEntry);
        camera=Marshal.GetDelegateForFunctionPointer<Entry>(cameraEntry);
        quad=Marshal.GetDelegateForFunctionPointer<Entry>(quadEntry);
        curve=Marshal.GetDelegateForFunctionPointer<Entry>(curveEntry);
        revolve=Marshal.GetDelegateForFunctionPointer<Entry>(revolveEntry);
        gl.EnableGraphics(vertex,fragment);
        renderer=gl;
    }
    void Graphics() {
        Check();
        if (renderer==null) throw new InvalidOperationException("Use -Graphics with OpenGL");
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
        int bytes=Invoke(surface,width,height,0,0,Completed,0);
        if (pixels!=null && pixels.Length!=bytes) throw new ArgumentException("Expected RGBA8 pixels");
        var b=new Buffer(Usage.Staging);
        live.Add(b);
        try { Replace(b,bytes,0,()=>renderer.NewImage(width,height,pixels==null)); }
        catch { live.Remove(b); throw; }
        if (pixels!=null) Upload(b,0,pixels);
        return b;
    }
    public Frame CreateFrame(int width, int height) => new Frame(Image(width,height,null),width,height);
    public Texture CreateTexture(int width, int height, byte[] rgba) =>
        new Texture(Image(width,height,rgba ?? throw new ArgumentNullException(nameof(rgba))));
    public byte[] ReadFrame(Frame target) {
        if (target==null) throw new ArgumentNullException(nameof(target));
        return Read(target.image,0,target.image.Capacity);
    }
    public void RetireFrame(Frame target) => Retire(target.image);
    public void RetireTexture(Texture texture) => Retire(texture.image);
    public void RetireMesh(Mesh mesh) {
        RequireMesh(mesh);
        Retire(mesh.vertex);
        Retire(mesh.index);
    }

    public Model Place(Mesh mesh, Texture texture, float x, float y, float z, float scale, float r, float g, float b) {
        Graphics();
        RequireMesh(mesh);
        if (texture==null) throw new ArgumentNullException(nameof(texture));
        Check(texture.image);
        if (!float.IsFinite(x) || !float.IsFinite(y) || !float.IsFinite(z) || !float.IsFinite(scale) ||
            !(scale>0 && r>=0 && r<=1 && g>=0 && g<=1 && b>=0 && b<=1))
            throw new ArgumentException("Invalid transform or material");
        return new Model(mesh,texture,new[]{x,y,z,scale},new[]{r,g,b});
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
        int bytes=Invoke(surface,target.Width,target.Height,target.LastUse,after,Completed,0);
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
