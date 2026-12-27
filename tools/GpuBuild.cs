// Process-local cache for the optional AMD64 GPU host. Store output bytes,
// never driver objects, native pointers or a proof copied from another build.
using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;

public sealed class CodelangGpuBuild {
    const long Limit=16*1024*1024;
    const int Capacity=8;
    static readonly object gate=new();
    static Generation current;
    sealed class Generation {
        internal string Compiler;
        internal byte[] Executable;
        internal Dictionary<string,byte[]> Project;
        internal Dictionary<string,byte[]> Libraries=new();
        internal List<Kernel> Kernels=new();
        internal MeshPrograms Mesh;
        internal long Size => Executable.LongLength + Project.Values.Sum(v=>v.LongLength)
            + Libraries.Values.Sum(v=>v.LongLength) + Kernels.Sum(k=>k.Size) + (Mesh?.Size ?? 0);
    }
    sealed class MeshPrograms {
        internal Dictionary<string,byte[]> Sources;
        internal byte[] Vertex, Fragment;
        internal long Size => Sources.Values.Sum(v=>v.LongLength)+Vertex.LongLength+Fragment.LongLength;
    }
    sealed class Kernel {
        internal string Name;
        internal byte[] Source, Reference;
        internal Dictionary<string,byte[]> Shaders=new();
        internal long Size => Source.LongLength+Reference.LongLength+Shaders.Values.Sum(v=>v.LongLength);
    }
    readonly Dictionary<string,byte[]> images=new();
    public int Compiled { get; private set; }
    public int LibraryHits { get; private set; }
    public bool ShaderHit { get; private set; }
    public bool MeshHit { get; private set; }
    public long CacheBytes { get; private set; }
    public int CachedKernels { get; private set; }
    public static void Clear() { lock (gate) current=null; }

    public byte[] Bytes(string name) => (byte[])images[name].Clone();

    // The installed gpu.clproj and its sibling gpu*.cl modules form a
    // closed source set. Compile exactly these bytes in a private directory.
    static Dictionary<string,byte[]> ProjectFiles(string root) {
        var files=new Dictionary<string,byte[]> {["gpu.clproj"]=File.ReadAllBytes(Path.Combine(root,"gpu.clproj"))};
        foreach (string file in Directory.EnumerateFiles(root,"gpu*.cl"))
            files.Add(Path.GetFileName(file),File.ReadAllBytes(file));
        return files;
    }
    static bool Same(Dictionary<string,byte[]> a,Dictionary<string,byte[]> b) =>
        a.Count==b.Count && a.All(pair=>b.TryGetValue(pair.Key,out var value) && value.AsSpan().SequenceEqual(pair.Value));

    // The compiler writes the artifact directly to the pipe, including
    // embedded zeroes. No .shader file or persistent executable cache.
    byte[] Compile(string compiler,string file,string name,string target,bool separate) {
        var start=new ProcessStartInfo(compiler) {
            UseShellExecute=false,CreateNoWindow=true,RedirectStandardOutput=true,RedirectStandardError=true
        };
        var args=start.ArgumentList;
        args.Add("build"); args.Add(file); args.Add(name); args.Add("--strict");
        if (target==null) args.Add("--library");
        else { args.Add("--target"); args.Add(target); }
        if (separate) args.Add("--separate");
        args.Add("-o"); args.Add("-");
        using var child=Process.Start(start) ?? throw new InvalidOperationException("Cannot start clself");
        var errors=child.StandardError.ReadToEndAsync();
        using var data=new MemoryStream();
        child.StandardOutput.BaseStream.CopyTo(data);
        child.WaitForExit();
        string diagnostic=errors.GetAwaiter().GetResult();
        if (child.ExitCode!=0 || data.Length==0)
            throw new InvalidOperationException("Could not build "+name+" "+diagnostic.Trim());
        Compiled++;
        return data.ToArray();
    }

    // Compile the shared encoder only on misses. Keep the two modules,
    // never the temporary library or its native callback.
    MeshPrograms Assemble(string compiler,Dictionary<string,byte[]> sources) {
        var work=Directory.CreateTempSubdirectory("codelang-spirv-");
        string file=Path.Combine(work.FullName,OperatingSystem.IsWindows() ? "mesh.dll" : "mesh.so");
        try {
            foreach (var pair in sources) File.WriteAllBytes(Path.Combine(work.FullName,pair.Key),pair.Value);
            File.WriteAllBytes(file,Compile(compiler,Path.Combine(work.FullName,"mesh.clproj"),"mSpvMesh",null,false));
            var lib=NativeLibrary.Load(file);
            try {
                var packet=Marshal.GetDelegateForFunctionPointer<CodelangBuffers.Entry>(NativeLibrary.GetExport(lib,"mSpvMesh"));
                return new MeshPrograms{Sources=sources,Vertex=VulkanMeshShaders.Vertex(packet),Fragment=VulkanMeshShaders.Fragment(packet)};
            } finally { NativeLibrary.Free(lib); }
        } finally {
            File.Delete(file);
            foreach (string key in sources.Keys) File.Delete(Path.Combine(work.FullName,key));
            work.Delete();
        }
    }

    public static CodelangGpuBuild Prepare(string compiler,string root,string source,string name,
            string target,string[] libraries,bool bypass,bool mesh=false) {
        lock (gate) {
            var result=new CodelangGpuBuild();
            result.Build(compiler,root,source,name,target,libraries,bypass,mesh);
            return result;
        }
    }

    void Build(string compiler,string root,string source,string name,string target,string[] libraries,bool bypass,bool mesh) {
        var next=new Generation {Compiler=compiler,Executable=File.ReadAllBytes(compiler),Project=ProjectFiles(root)};
        var prior=bypass ? null : current;
        if (prior!=null && prior.Compiler==compiler && next.Executable.AsSpan().SequenceEqual(prior.Executable)) {
            next.Kernels.AddRange(prior.Kernels);
            next.Mesh=prior.Mesh;
            if (Same(next.Project,prior.Project)) next.Libraries=new(prior.Libraries);
        }
        // Copy on write. A failed target, reference or support build must
        // not change either the last complete set or the eviction order.
        if (mesh) {
            var files=new Dictionary<string,byte[]>();
            foreach (string key in new[]{"mesh.clproj","spirv.cl","mesh.cl"})
                files.Add(key,File.ReadAllBytes(Path.Combine(root,"..","compiler","machine",key)));
            MeshHit=next.Mesh!=null && Same(next.Mesh.Sources,files);
            if (!MeshHit) next.Mesh=Assemble(compiler,files);
            images.Add("vertex",next.Mesh.Vertex);
            images.Add("fragment",next.Mesh.Fragment);
        }
        if (!string.IsNullOrEmpty(source)) {
            byte[] input=File.ReadAllBytes(source);
            var kernel=new Kernel {Name=name,Source=input};
            var match=next.Kernels.Find(k=>k.Name==name && input.AsSpan().SequenceEqual(k.Source));
            if (match!=null) {
                next.Kernels.Remove(match);
                kernel.Reference=match.Reference;
                kernel.Shaders=new(match.Shaders);
                LibraryHits++;
            }
            ShaderHit=kernel.Shaders.TryGetValue(target,out var shader);
            if (!ShaderHit) {
                var scratch=Directory.CreateTempSubdirectory("codelang-kernel-");
                string file=Path.Combine(scratch.FullName,"kernel.cl");
                try {
                    File.WriteAllBytes(file,input);
                    shader=Compile(compiler,file,name,target,false);
                    kernel.Shaders.Add(target,shader);
                    kernel.Reference??=Compile(compiler,file,name,null,false);
                } finally { File.Delete(file); scratch.Delete(); }
            }
            next.Kernels.Add(kernel);
            images.Add("shader",shader);
            images.Add("reference",kernel.Reference);
        }
        DirectoryInfo project=null;
        try {
            foreach (string entry in libraries) {
                if (next.Libraries.TryGetValue(entry,out var lib)) LibraryHits++;
                else {
                    if (project==null) {
                        project=Directory.CreateTempSubdirectory("codelang-contracts-");
                        foreach (var pair in next.Project)
                            File.WriteAllBytes(Path.Combine(project.FullName,pair.Key),pair.Value);
                    }
                    lib=Compile(compiler,Path.Combine(project.FullName,"gpu.clproj"),entry,null,true);
                    next.Libraries.Add(entry,lib);
                }
                images.Add(entry,lib);
            }
        } finally {
            if (project!=null) {
                foreach (string file in next.Project.Keys) File.Delete(Path.Combine(project.FullName,file));
                project.Delete();
            }
        }
        if (Compiled!=0 && !File.ReadAllBytes(compiler).AsSpan().SequenceEqual(next.Executable))
            throw new InvalidOperationException("Compiler changed during GPU build");
        if (!bypass) {
            while (next.Kernels.Count!=0 && (next.Kernels.Count>Capacity || next.Size>Limit))
                next.Kernels.RemoveAt(0);
            if (next.Size<=Limit) current=next;
        }
        CacheBytes=current?.Size ?? 0;
        CachedKernels=current?.Kernels.Count ?? 0;
    }
}
