// Offscreen context for one AMD64 queue. Never adopt a caller's GL context.
using System;
using System.Runtime.InteropServices;
using System.Threading;

internal sealed class CodelangGlContext : IDisposable {
    const string Egl="libEGL.so.1";
    [DllImport(Egl)] static extern IntPtr eglGetDisplay(IntPtr native);
    [DllImport(Egl)] static extern IntPtr eglGetPlatformDisplay(uint platform, IntPtr native, IntPtr attribs);
    [DllImport(Egl)] static extern int eglInitialize(IntPtr display, out int major, out int minor);
    [DllImport(Egl)] static extern int eglChooseConfig(IntPtr display, int[] attrs, out IntPtr config, int limit, out int count);
    [DllImport(Egl)] static extern uint eglQueryAPI();
    [DllImport(Egl)] static extern int eglBindAPI(uint api);
    [DllImport(Egl)] static extern IntPtr eglCreateContext(IntPtr display, IntPtr config, IntPtr share, int[] attrs);
    [DllImport(Egl)] static extern IntPtr eglCreatePbufferSurface(IntPtr display, IntPtr config, int[] attrs);
    [DllImport(Egl)] static extern int eglMakeCurrent(IntPtr display, IntPtr draw, IntPtr read, IntPtr gl);
    [DllImport(Egl)] static extern IntPtr eglGetCurrentContext();
    [DllImport(Egl)] static extern IntPtr eglGetProcAddress(string name);
    [DllImport(Egl)] static extern int eglDestroyContext(IntPtr display, IntPtr gl);
    [DllImport(Egl)] static extern int eglDestroySurface(IntPtr display, IntPtr surface);
    [DllImport(Egl)] static extern int eglTerminate(IntPtr display);
    [DllImport(Egl)] static extern int eglGetError();

    [DllImport("user32",CharSet=CharSet.Unicode)] static extern IntPtr CreateWindowEx(
        uint ex, string cls, string title, uint style, int x, int y, int width, int height,
        IntPtr parent, IntPtr menu, IntPtr instance, IntPtr args);
    [DllImport("user32")] static extern bool DestroyWindow(IntPtr window);
    [DllImport("user32")] static extern IntPtr GetDC(IntPtr window);
    [DllImport("user32")] static extern int ReleaseDC(IntPtr window, IntPtr dc);
    [DllImport("gdi32")] static extern int ChoosePixelFormat(IntPtr dc, byte[] format);
    [DllImport("gdi32")] static extern bool SetPixelFormat(IntPtr dc, int index, byte[] format);
    [DllImport("opengl32")] static extern IntPtr wglCreateContext(IntPtr dc);
    [DllImport("opengl32")] static extern bool wglMakeCurrent(IntPtr dc, IntPtr context);
    [DllImport("opengl32")] static extern bool wglDeleteContext(IntPtr context);
    [DllImport("opengl32")] static extern IntPtr wglGetCurrentContext();
    [DllImport("opengl32",ExactSpelling=true)] static extern IntPtr wglGetProcAddress(string name);
    [DllImport("kernel32",CharSet=CharSet.Unicode)] static extern IntPtr GetModuleHandle(string module);

    // EGL displays can be shared across threads. Do not terminate one while
    // another queue uses it. This bridge owns a dedicated process display.
    static int eglInUse;
    readonly bool windows=OperatingSystem.IsWindows();
    IntPtr window, dc, display, surface, context;
    bool ownsDisplay;
    uint previousApi;
    internal CodelangGlContext() {
        if (RuntimeInformation.ProcessArchitecture!=Architecture.X64 || (!windows && !OperatingSystem.IsLinux()))
            throw new PlatformNotSupportedException("OpenGL bridge requires Windows or Linux AMD64");
        if (Current()!=0) throw new InvalidOperationException("OpenGL requires a thread without a current context");
        try {
            if (windows) OpenWgl(); else OpenEgl();
        } catch { Dispose(); throw; }
    }
    IntPtr Current() => windows ? wglGetCurrentContext() : eglGetCurrentContext();
    internal void Check() {
        if (context==0 || Current()!=context) throw new InvalidOperationException("OpenGL context changed");
    }
    void OpenWgl() {
        // Invisible built-in STATIC window with an RGBA OpenGL pixel format.
        window=CreateWindowEx(0,"STATIC","",0x80000000,0,0,1,1,0,0,0,0);
        if (window==0 || (dc=GetDC(window))==0) throw new InvalidOperationException("No WGL window DC");
        var format=new byte[40];
        format[0]=40; format[2]=1; format[4]=0x24; format[9]=32;
        int index=ChoosePixelFormat(dc,format);
        if (index==0 || !SetPixelFormat(dc,index,format)) throw new NotSupportedException("No OpenGL pixel format");
        context=wglCreateContext(dc);
        if (context==0 || !wglMakeCurrent(dc,context)) throw new NotSupportedException("No WGL context");
    }
    static void Require(bool ok, string action) {
        if (!ok) throw new NotSupportedException($"{action} failed with EGL 0x{eglGetError():X}");
    }
    void OpenEgl() {
        if (Interlocked.CompareExchange(ref eglInUse,1,0)!=0)
            throw new InvalidOperationException("EGL queue already active");
        ownsDisplay=true;
        bool headless=string.IsNullOrEmpty(Environment.GetEnvironmentVariable("DISPLAY")) &&
            string.IsNullOrEmpty(Environment.GetEnvironmentVariable("WAYLAND_DISPLAY")) &&
            string.IsNullOrEmpty(Environment.GetEnvironmentVariable("EGL_PLATFORM"));
        var d=headless ? eglGetPlatformDisplay(0x31DD,0,0) : eglGetDisplay(0);
        Require(d!=0 && eglInitialize(d,out _,out _)!=0,"eglInitialize");
        display=d;
        previousApi=eglQueryAPI();
        Require(eglBindAPI(0x30A2)!=0,"eglBindAPI OpenGL");
        const int end=0x3038;
        int[] config={0x3033,1,0x3040,8,end}; // PBUFFER_BIT, OPENGL_BIT
        Require(eglChooseConfig(d,config,out var chosen,1,out int count)!=0 && count==1,"eglChooseConfig");
        surface=eglCreatePbufferSurface(d,chosen,new[]{0x3057,1,0x3056,1,end});
        Require(surface!=0,"eglCreatePbufferSurface");
        context=eglCreateContext(d,chosen,0,new[]{0x3098,4,0x30FB,3,0x30FD,1,end});
        Require(context!=0,"eglCreateContext 4.3 core");
        Require(eglMakeCurrent(d,surface,surface,context)!=0,"eglMakeCurrent");
    }
    internal T Load<T>(string name) where T:Delegate {
        var p=windows ? wglGetProcAddress(name) : eglGetProcAddress(name);
        if (windows && (p==-1 || (ulong)p<=3)) {
            // The Windows loader exports the OpenGL 1.1 functions directly.
            var module=GetModuleHandle("opengl32.dll");
            if (module==0 || !NativeLibrary.TryGetExport(module,name,out p)) p=0;
        }
        if (p==0) throw new NotSupportedException("Missing OpenGL function "+name);
        return Marshal.GetDelegateForFunctionPointer<T>(p);
    }
    public void Dispose() {
        if (windows) {
            if (context!=0 && Current()==context) wglMakeCurrent(0,0);
            if (context!=0) wglDeleteContext(context);
            if (dc!=0) ReleaseDC(window,dc);
            if (window!=0) DestroyWindow(window);
        } else if (ownsDisplay) {
            if (context!=0 && Current()==context) eglMakeCurrent(display,0,0,0);
            if (context!=0) eglDestroyContext(display,context);
            if (surface!=0) eglDestroySurface(display,surface);
            if (previousApi!=0) eglBindAPI(previousApi);
            if (display!=0) eglTerminate(display);
            ownsDisplay=false;
            Interlocked.Exchange(ref eglInUse,0);
        }
        context=dc=window=surface=display=0;
    }
}
