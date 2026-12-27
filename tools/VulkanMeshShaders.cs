// Built-in Vulkan counterpart of mesh.vert and mesh.frag. Assemble only
// these two fixed SPIR-V 1.0 modules, with no runtime shader compiler.
// Numbers follow spirv.h and GLSL.std.450.h. All coordinates and lighting
// are binary32. The 96-byte push block is identical in both stages.
using System;
using System.Collections.Generic;

internal sealed class VulkanMeshShaders {
    readonly uint Float, Vec2, Vec3, Vec4, Mat4, Uint, Push, Main, Glsl;
    readonly CodelangBuffers.Entry packet;
    const uint Input=1, Output=3, PushConstant=9;
    const uint FAdd=129, FSub=131, FMul=133, TimesScalar=142, Dot=148;
    const uint Pow=26, Sqrt=31, InverseSqrt=32, Max=40, Clamp=43, Mix=46, SmoothStep=49, Normalize=69;
    uint next=1;
    readonly List<uint> words=new(){0x07230203,0x10000,0,0,0};
    readonly List<uint> annotations=new(), types=new(), body=new(), ports=new();

    // Only the verified encoder allocates IDs and packs instruction headers.
    // The first four slots are the new bound and a variable-length prefix.
    uint Record(List<uint> section,uint op,int mode,uint type,uint[] operands) {
        long[] frame={0,0,0,0,next,op,mode,type,operands.Length,0};
        int status=packet(1,(ulong)frame.Length,frame);
        if (status!=0) throw new ArgumentException($"SPIR-V opcode {op}, layout {mode}, tail {operands.Length} rejected, ABI status {status}");
        int count=checked((int)frame[9]);
        next=checked((uint)frame[0]);
        for (int i=1;i<=count;i++) section.Add(checked((uint)frame[i]));
        section.AddRange(operands);
        return mode==0 ? 0 : (uint)frame[count];
    }
    void Emit(List<uint> section,uint op,params uint[] operands) => Record(section,op,0,0,operands);
    uint Declare(List<uint> section,uint op,params uint[] operands) => Record(section,op,1,0,operands);
    uint Define(List<uint> section,uint op,uint type,params uint[] operands) => Record(section,op,2,type,operands);
    uint Pointer(uint storage,uint type) => Declare(types,32,storage,type);
    uint Port(uint storage,uint type,uint location,bool position=false) {
        uint id=Define(types,59,Pointer(storage,type),storage);
        Emit(annotations,71,id,position ? 11u : 30u,location);
        ports.Add(id);
        return id;
    }
    VulkanMeshShaders(CodelangBuffers.Entry packet) {
        this.packet=packet;
        Emit(words,17,1); // Shader
        Glsl=Declare(words,11,0x4c534c47,0x6474732e,0x3035342e,0); // GLSL.std.450
        Emit(words,14,0,1); // Logical GLSL450
        uint Void=Declare(types,19);
        Float=Declare(types,22,32);
        Vec2=Declare(types,23,Float,2);
        Vec3=Declare(types,23,Float,3);
        Vec4=Declare(types,23,Float,4);
        Mat4=Declare(types,24,Vec4,4);
        Uint=Declare(types,21,32,0);
        uint Block=Declare(types,30,Mat4,Vec4,Vec4);
        Emit(annotations,71,Block,2);
        Emit(annotations,72,Block,0,5); // ColMajor
        Emit(annotations,72,Block,0,7,16);
        Emit(annotations,72,Block,0,35,0);
        Emit(annotations,72,Block,1,35,64);
        Emit(annotations,72,Block,2,35,80);
        Push=Define(types,59,Pointer(PushConstant,Block),PushConstant);
        uint Signature=Declare(types,33,Void);
        Main=Define(body,54,Void,0,Signature);
        Declare(body,248);
    }
    byte[] Finish(bool fragment) {
        Emit(body,253);
        Emit(body,56);
        var entry=new List<uint>{fragment ? 4u : 0u,Main,0x6e69616d,0};
        entry.AddRange(ports);
        Emit(words,15,entry.ToArray());
        if (fragment) Emit(words,16,Main,7); // OriginUpperLeft
        words.AddRange(annotations);
        words.AddRange(types);
        words.AddRange(body);
        words[3]=next;
        byte[] code=new byte[words.Count*4];
        Buffer.BlockCopy(words.ToArray(),0,code,0,code.Length);
        return code;
    }
    uint F(float value) => Define(types,43,Float,BitConverter.SingleToUInt32Bits(value));
    uint Color(float r,float g,float b) => Define(types,44,Vec3,F(r),F(g),F(b));
    uint Load(uint type,uint id) => Define(body,61,type,id);
    void Store(uint port,uint id) => Emit(body,62,port,id);
    uint Field(uint type,uint member) => Load(type,Define(body,65,Pointer(PushConstant,type),Push,Define(types,43,Uint,member)));
    uint Component(uint value,uint i) => Define(body,81,Float,value,i);
    uint XYZ(uint value) => Define(body,79,Vec3,value,value,0,1,2);
    uint Op(uint op,uint type,uint a,uint b) => Define(body,op,type,a,b);
    uint Scale(uint vector,uint factor) => Op(TimesScalar,Vec3,vector,factor);
    uint Add(uint a,uint b) => Op(FAdd,Vec3,a,b);
    uint Ext(uint op,uint type,params uint[] args) {
        var operands=new uint[args.Length+2];
        operands[0]=Glsl;
        operands[1]=op;
        args.CopyTo(operands,2);
        return Define(body,12,type,operands);
    }
    uint Blend(uint a,uint b,uint weight) => Ext(Mix,Vec3,a,b,Define(body,80,Vec3,weight,weight,weight));

    internal static byte[] Vertex(CodelangBuffers.Entry packet) => new VulkanMeshShaders(packet).VertexCode();
    byte[] VertexCode() {
        uint vertex=Load(Vec3,Port(Input,Vec3,0)), normal=Load(Vec3,Port(Input,Vec3,1)), uv=Load(Vec2,Port(Input,Vec2,2));
        uint camera=Field(Mat4,0), transform=Field(Vec4,1);
        uint position=Add(Scale(vertex,Component(transform,3)),XYZ(transform));
        uint clip=Op(145,Vec4,camera,Define(body,80,Vec4,position,F(1))); // MatrixTimesVector
        // Convert GL's [-w,w] clip depth to [0,w]. A positive viewport
        // height keeps row zero at the same memory offset on readback.
        uint w=Component(clip,3);
        uint z=Op(FMul,Float,Op(FAdd,Float,Component(clip,2),w),F(0.5f));
        Store(Port(Output,Vec4,0,true),Define(body,80,Vec4,Component(clip,0),Component(clip,1),z,w));
        uint row=Define(body,80,Vec3,Define(body,81,Float,camera,0,3),Define(body,81,Float,camera,1,3),
            Define(body,81,Float,camera,2,3));
        Store(Port(Output,Vec3,0),normal);
        Store(Port(Output,Vec3,1),Op(FSub,Vec3,Scale(row,F(-5)),position));
        Store(Port(Output,Vec2,2),uv);
        Store(Port(Output,Float,3),w);
        return Finish(false);
    }

    internal static byte[] Fragment(CodelangBuffers.Entry packet) => new VulkanMeshShaders(packet).FragmentCode();
    byte[] FragmentCode() {
        uint image=Declare(types,25,Float,1,0,0,0,1,0); // sampled 2D, no array or MSAA
        uint combined=Declare(types,27,image);
        uint surface=Define(types,59,Pointer(0,combined),0);
        Emit(annotations,71,surface,34,0);
        Emit(annotations,71,surface,33,0);
        uint normal=Load(Vec3,Port(Input,Vec3,0)), toEye=Load(Vec3,Port(Input,Vec3,1));
        uint uv=Load(Vec2,Port(Input,Vec2,2)), distance=Load(Float,Port(Input,Float,3));
        uint texel=Define(body,87,Vec4,Load(combined,surface),uv);
        uint albedo=XYZ(Field(Vec4,2));
        uint zero=F(0), one=F(1), half=F(0.5f);
        uint n=Scale(normal,Ext(InverseSqrt,Float,Ext(Max,Float,Op(Dot,Float,normal,normal),F(1e-12f))));
        uint sun=Ext(Normalize,Vec3,Color(-0.55f,0.85f,0.6f));
        uint sky=Blend(Color(0.09f,0.10f,0.17f),Color(0.38f,0.48f,0.62f),
            Op(FAdd,Float,half,Op(FMul,Float,half,Component(n,1))));
        uint light=Add(sky,Scale(Color(1.2f,1.04f,0.82f),Ext(Max,Float,Op(Dot,Float,n,sun),zero)));
        uint lit=Op(FMul,Vec3,Op(FMul,Vec3,XYZ(texel),albedo),Ext(Sqrt,Vec3,light));
        uint view=Ext(Normalize,Vec3,toEye);
        uint halfway=Ext(Normalize,Vec3,Add(view,sun));
        uint shine=Ext(Pow,Float,Ext(Max,Float,zero,Op(Dot,Float,n,halfway)),F(54));
        uint rim=Ext(Pow,Float,Op(FSub,Float,one,Ext(Clamp,Float,Op(Dot,Float,n,view),zero,one)),F(3));
        uint gloss=Add(Scale(Color(0.42f,0.42f,0.42f),shine),Scale(Color(0.11f,0.14f,0.17f),rim));
        uint rgb=Add(lit,Scale(gloss,Component(texel,3)));
        uint fog=Op(FMul,Float,F(0.25f),Ext(SmoothStep,Float,F(4.5f),F(8),distance));
        Store(Port(Output,Vec4,0),Define(body,80,Vec4,Blend(rgb,Color(0.43f,0.56f,0.71f),fog),one));
        return Finish(true);
    }
}
