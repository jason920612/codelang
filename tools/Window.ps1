# PowerShell 7 on Windows, desktop host for the checked example.
# The compiler and the portable replay do not load Windows Forms.
param([Parameter(Mandatory)][string]$Compiler, [switch]$Smoke)
$ErrorActionPreference = 'Stop'
Add-Type -AssemblyName System.Windows.Forms
if ($Smoke) {
    [Windows.Forms.Application]::SetUnhandledExceptionMode([Windows.Forms.UnhandledExceptionMode]::ThrowException)
}
if (-not ('CodelangWindowAdapter' -as [type])) {
    Add-Type -TypeDefinition @'
using System;
using System.Runtime.InteropServices;

public sealed class CodelangWindowAdapter : IDisposable {
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    delegate int Entry(ulong version, ulong count, IntPtr frame, IntPtr source);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    delegate long Next(IntPtr inputs, ulong count, IntPtr reply, ulong capacity);
    readonly Next read;
    readonly Entry step;
    readonly long[] message = new long[3];
    public readonly long[] State = {0, 0, 0, 0, 26000, -17000, 0};
    IntPtr source, frame;
    public CodelangWindowAdapter(IntPtr address) {
        step = Marshal.GetDelegateForFunctionPointer<Entry>(address);
        read = Read;
        try {
            source = Marshal.AllocHGlobal(88);
            frame = Marshal.AllocHGlobal(56);
            Marshal.Copy(new byte[88], 0, source, 88);
            Marshal.WriteInt64(source, 0, 2);
            Marshal.WriteInt64(source, 8, 1);
            var name = System.Text.Encoding.ASCII.GetBytes("nextWindowEvent");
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
        if (frame == IntPtr.Zero) throw new ObjectDisposedException("window");
        message[0] = kind;
        message[1] = Math.Clamp(a, -65535, 65535);
        message[2] = Math.Clamp(b, -65535, 65535);
        int status = step(2, 7, frame, source);
        GC.KeepAlive(read);
        if (status != 0) throw new InvalidOperationException("windowStep status " + status);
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
'@
}

function Send-ViewerEvent([int]$Kind, [int]$A=0, [int]$B=0) {
    $action = $camera.Post($Kind,$A,$B)
    if ($action -gt 0 -and $Kind -ne 10) { $canvas.Invalidate() }
}

function Paint-ViewerScene([Drawing.Graphics]$Graphics) {
    if ($camera.Post(10,0,0) -ne 1) { return }
    $width = $canvas.ClientSize.Width
    $height = $canvas.ClientSize.Height
    $Graphics.SmoothingMode = [Drawing.Drawing2D.SmoothingMode]::AntiAlias
    $Graphics.Clear([Drawing.Color]::FromArgb(15,23,38))
    $yaw = $camera.State[4]/1000.0
    $pitch = $camera.State[5]/1000.0
    $cy = [Math]::Cos($yaw*[Math]::PI/180)
    $sy = [Math]::Sin($yaw*[Math]::PI/180)
    $cp = [Math]::Cos($pitch*[Math]::PI/180)
    $sp = [Math]::Sin($pitch*[Math]::PI/180)
    $radius = [Math]::Min($width,$height)*0.205
    $points = [Drawing.PointF[]]::new(8)
    for ($i=0; $i -lt 8; ++$i) {
        $x = 2*($i -band 1)-1
        $y = ($i -band 2)-1
        $z = ($i -band 4)/2-1
        $dx = $x*$cy + $z*$sy
        $depth = $z*$cy - $x*$sy
        $dy = $y*$cp - $depth*$sp
        $scale = 5*$radius/(5+$depth*$cp+$y*$sp)
        $points[$i] = [Drawing.PointF]::new($width/2+$dx*$scale,$height/2+$dy*$scale)
    }
    for ($i=0; $i -lt 8; ++$i) {
        foreach ($bit in 1,2,4) {
            if (!($i -band $bit)) {
                $pen = if ($bit -eq 4) { $depthPen } elseif ($i -ge 4) { $farPen } else { $nearPen }
                $Graphics.DrawLine($pen,$points[$i],$points[$i+$bit])
            }
        }
    }
    $Graphics.DrawString('Codelang   /   Camera',$titleFont,$lightBrush,22,18)
    $Graphics.DrawString(('Yaw {0,7:N2}°    Pitch {1,7:N2}°' -f $yaw,$pitch),$labelFont,$mintBrush,23,50)
    $Graphics.DrawString('Drag to orbit     ←  →  Rotate     Esc  Close',$labelFont,$lightBrush,23,($height-42))
    $run.Painted++
}

$directory = Join-Path ([IO.Path]::GetTempPath()) ('codelang-window-'+[guid]::NewGuid().ToString('N'))
$project = Join-Path (Split-Path -Parent $PSScriptRoot) 'examples/window.clproj'
$library = Join-Path $directory 'viewport.dll'
$handle = [IntPtr]::Zero
$run = @{ X=0; Y=0; Painted=0; Ticks=0; Resizes=0; Closed=$false; Last=0L }
$owned = [Collections.Generic.List[IDisposable]]::new()
New-Item -ItemType Directory -Path $directory | Out-Null
try {
    & $Compiler build $project windowStep --library --strict --separate -o $library
    if ($LASTEXITCODE) { throw 'windowStep could not be built' }
    $handle = [Runtime.InteropServices.NativeLibrary]::Load($library)
    $camera = [CodelangWindowAdapter]::new([Runtime.InteropServices.NativeLibrary]::GetExport($handle,'windowStep'))
    $owned.Add($camera)
    $nearPen = [Drawing.Pen]::new([Drawing.Color]::FromArgb(111,242,207),3)
    $depthPen = [Drawing.Pen]::new([Drawing.Color]::FromArgb(92,162,251),2)
    $farPen = [Drawing.Pen]::new([Drawing.Color]::FromArgb(65,99,157),2)
    $lightBrush = [Drawing.SolidBrush]::new([Drawing.Color]::FromArgb(220,235,250))
    $mintBrush = [Drawing.SolidBrush]::new($nearPen.Color)
    $titleFont = [Drawing.Font]::new('Segoe UI',14,[Drawing.FontStyle]::Bold)
    $labelFont = [Drawing.Font]::new('Consolas',11)
    foreach ($resource in $nearPen,$depthPen,$farPen,$lightBrush,$mintBrush,$titleFont,$labelFont) {
        $owned.Add($resource)
    }
    $window = [Windows.Forms.Form]::new()
    $owned.Add($window)
    $window.Text = 'Codelang · Camera'
    $window.StartPosition = 'CenterScreen'
    $window.ClientSize = [Drawing.Size]::new(800,540)
    $window.MinimumSize = [Drawing.Size]::new(420,300)
    $window.KeyPreview = $true
    $canvas = [Windows.Forms.PictureBox]::new()
    $canvas.Dock = 'Fill'
    $window.Controls.Add($canvas)
    $timer = [Windows.Forms.Timer]::new()
    $owned.Add($timer)
    $timer.Interval = 16
    $clock = [Diagnostics.Stopwatch]::StartNew()
    $window.Add_Resize({
        $run.Resizes++
        $canvas.Capture=$false
        if ($window.WindowState -eq 'Minimized') { Send-ViewerEvent 1 0 0 }
        else { Send-ViewerEvent 1 $window.ClientSize.Width $window.ClientSize.Height }
    })
    $window.Add_Activated({ $run.Last=$clock.ElapsedMilliseconds; Send-ViewerEvent 2 })
    $window.Add_Deactivate({ $canvas.Capture=$false; Send-ViewerEvent 3 })
    $window.Add_PreviewKeyDown({
        param($sender,$preview)
        if ($preview.KeyCode -in 'Left','Right') { $preview.IsInputKey=$true }
    })
    $window.Add_KeyDown({
        param($sender,$argsKey)
        switch ($argsKey.KeyCode) {
            'Left'  { Send-ViewerEvent 7 -1 }
            'Right' { Send-ViewerEvent 7 1 }
            'Escape' { $window.Close() }
        }
    })
    $window.Add_KeyUp({
        param($sender,$argsKey)
        if (($argsKey.KeyCode -eq 'Left' -and $camera.State[3] -lt 0) -or
            ($argsKey.KeyCode -eq 'Right' -and $camera.State[3] -gt 0)) { Send-ViewerEvent 8 }
    })
    $canvas.Add_MouseDown({
        param($sender,$mouse)
        if ($mouse.Button -eq 'Left') {
            $run.X=$mouse.X; $run.Y=$mouse.Y
            $canvas.Capture=$true
            Send-ViewerEvent 4
        }
    })
    $canvas.Add_MouseMove({
        param($sender,$mouse)
        if ($canvas.Capture -and $mouse.Button -eq 'Left') {
            Send-ViewerEvent 6 ($mouse.X-$run.X) ($mouse.Y-$run.Y)
            $run.X=$mouse.X; $run.Y=$mouse.Y
        }
    })
    $canvas.Add_MouseUp({ $canvas.Capture=$false; Send-ViewerEvent 5 })
    $canvas.Add_MouseCaptureChanged({ if (!$canvas.Capture) { Send-ViewerEvent 5 } })
    $canvas.Add_Paint({ param($sender,$paint) Paint-ViewerScene $paint.Graphics })
    $timer.Add_Tick({
        $now=$clock.ElapsedMilliseconds
        $delta=[Math]::Min(65535L, $now-$run.Last)
        $run.Last=$now
        $run.Ticks++
        Send-ViewerEvent 9 $delta
    })
    $window.Add_FormClosing({
        $timer.Stop()
        $run.Closed=($camera.Post(11,0,0) -eq -1)
    })
    Send-ViewerEvent 1 $window.ClientSize.Width $window.ClientSize.Height
    $run.Last=$clock.ElapsedMilliseconds
    $timer.Start()
    if ($Smoke) {
        # Use a real hidden HWND and its message queue. No global input,
        # screen capture or user interaction is required.
        $hwnd=$window.Handle
        $null=$canvas.Handle
        $window.ClientSize=[Drawing.Size]::new(640,400)
        Send-ViewerEvent 2
        Send-ViewerEvent 4
        Send-ViewerEvent 6 -12 20
        if (($camera.State -join ' ') -ne '640 400 2 0 23000 -12000 1') { throw 'Drag failed' }
        Send-ViewerEvent 5
        $keyEvent=[Windows.Forms.KeyEventArgs]::new([Windows.Forms.Keys]::Right)
        $flags=[Reflection.BindingFlags]'Instance, NonPublic'
        $window.GetType().GetMethod('OnKeyDown',$flags).Invoke($window,@($keyEvent))
        while ($run.Ticks -lt 3 -and $clock.ElapsedMilliseconds -lt 3000) {
            [Windows.Forms.Application]::DoEvents()
            Start-Sleep -Milliseconds 5
        }
        if ($run.Ticks -lt 3 -or $camera.State[4] -le 23000) { throw 'Timer did not move the camera' }
        $window.GetType().GetMethod('OnKeyUp',$flags).Invoke($window,@($keyEvent))
        if ($camera.State[3] -ne 0) { throw 'Key release failed' }
        $bitmap=[Drawing.Bitmap]::new(640,400)
        $owned.Add($bitmap)
        $canvas.DrawToBitmap($bitmap,[Drawing.Rectangle]::new(0,0,640,400))
        if (!$hwnd -or !$run.Resizes -or !$run.Painted -or $camera.State[0] -ne 640) { throw 'Resize or paint failed' }
        $window.Close()
        if (!$run.Closed -or $camera.State[2] -ne 3 -or $camera.Post(11,0,0) -ne -1) { throw 'Close failed' }
        "Windows HWND, resize, $($run.Ticks) monotonic ticks, paint and repeated close passed"
    } else {
        [Windows.Forms.Application]::Run($window)
    }
} finally {
    for ($i=$owned.Count-1; $i -ge 0; --$i) { $owned[$i].Dispose() }
    if ($handle) { [Runtime.InteropServices.NativeLibrary]::Free($handle) }
    if (Test-Path -LiteralPath $library) { Remove-Item -LiteralPath $library }
    Remove-Item -LiteralPath $directory
}
