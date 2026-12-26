# PowerShell 7 on Windows AMD64. Use -Smoke for a hidden, offscreen check.
param([Parameter(Mandatory)][string]$Compiler, [switch]$Smoke, [string]$Png)
$ErrorActionPreference='Stop'
Add-Type -AssemblyName System.Windows.Forms
if (-not ('CodelangGpu' -as [type])) { Add-Type -Path (Join-Path $PSScriptRoot 'Gpu.cs') }
[Windows.Forms.Application]::SetUnhandledExceptionMode([Windows.Forms.UnhandledExceptionMode]::ThrowException)
$work=Join-Path ([IO.Path]::GetTempPath()) ('codelang-gpu-'+[guid]::NewGuid().ToString('N'))
$project=Join-Path (Split-Path -Parent $PSScriptRoot) 'stdlib/gpu.clproj'
$libs=@{}
$entry=@{}
$window=$gpu=$timer=$null
function Save-Frame([byte[]]$Pixels, [int]$W, [int]$H, [string]$Path) {
    $bitmap=[Drawing.Bitmap]::new($W,$H,[Drawing.Imaging.PixelFormat]::Format32bppArgb)
    try {
        $rect=[Drawing.Rectangle]::new(0,0,$W,$H)
        $data=$bitmap.LockBits($rect,'WriteOnly',$bitmap.PixelFormat)
        try { [Runtime.InteropServices.Marshal]::Copy($Pixels,0,$data.Scan0,$Pixels.Length) }
        finally { $bitmap.UnlockBits($data) }
        $bitmap.RotateFlip('RotateNoneFlipY')
        $file=[IO.File]::Open($Path,'CreateNew','Write','None')
        try { $bitmap.Save($file,[Drawing.Imaging.ImageFormat]::Png) }
        finally { $file.Dispose() }
    } finally { $bitmap.Dispose() }
}
New-Item -ItemType Directory -Path $work | Out-Null
try {
    foreach ($name in 'gpuStep','gpuCamera') {
        $dll=Join-Path $work "$name.dll"
        & $Compiler build $project $name --library --strict --separate -o $dll
        if ($LASTEXITCODE) { throw "Could not build $name" }
        $libs[$name]=[Runtime.InteropServices.NativeLibrary]::Load($dll)
        $entry[$name]=[Runtime.InteropServices.NativeLibrary]::GetExport($libs[$name],$name)
    }
    $window=[Windows.Forms.Form]::new()
    $window.Text='Codelang · Indexed cube'
    $window.ClientSize=[Drawing.Size]::new(800,600)
    $window.StartPosition='CenterScreen'
    $window.MaximumSize=[Drawing.Size]::new(4096,4096)
    $window.Add_KeyDown({param($s,$key) if ($key.KeyCode -eq 'Escape') { $window.Close() } })
    $hwnd=$window.Handle
    if ($Smoke) {
        try {
            $invalid=[CodelangGpu]::new($hwnd,$entry.gpuStep,$entry.gpuCamera,$true)
            $invalid.Dispose()
            throw 'Invalid shader unexpectedly compiled'
        } catch {
            if ($_.Exception.GetBaseException().Message -notlike 'Shader compile failed*') { throw }
        }
    }
    $gpu=[CodelangGpu]::new($hwnd,$entry.gpuStep,$entry.gpuCamera,$false)
    if ($Smoke -or $Png) {
        $front=$gpu.Render(320,240,0,0,$true)
        $i=4*(120*320+160)
        if ($front.Length -ne 320*240*4 -or $front[$i+1] -lt 165 -or $front[$i+2] -gt 60 -or
            $front[1] -gt 30 -or $gpu.Phase -ne 1) { throw 'Near face, depth or background failed' }
        $back=$gpu.Render(320,240,[Math]::PI,0,$true)
        if ($back[$i+2] -lt 165 -or $back[$i+1] -gt 80) { throw 'Rotation failed' }
        if ($gpu.Render(0,0,0,0,$true).Length -ne 0) { throw 'Zero size failed' }
        $frame=$gpu.Render(640,480,-0.61,0.42,$true)
        if ($frame.Length -ne 640*480*4 -or $frame[4*(240*640+320)+1] -lt 120) { throw 'Resize failed' }
        if ($Smoke) {
            $null=$gpu.Render(800,600,1,0.35,$false)
            $gpu.SimulateLoss()
            if ($gpu.Phase -ne 3) { throw 'Lost state missing' }
            try {
                $null=$gpu.Render(320,240,1,1,$true)
                throw 'Lost device accepted another frame'
            } catch {
                if ($_.Exception.GetBaseException() -isnot [ObjectDisposedException]) { throw }
            }
            $gpu.Dispose()
            if ($gpu.Phase -ne 4) { throw 'Close failed' }
            "GPU $($gpu.Renderer) passed shader recovery, indexed depth, rotation, resize, present and simulated loss"
        }
        if ($Png) {
            $outputFile=$ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Png)
            Save-Frame $frame 640 480 $outputFile
        }
    } else {
        $timer=[Windows.Forms.Timer]::new()
        $timer.Interval=16
        $clock=[Diagnostics.Stopwatch]::StartNew()
        $timer.Add_Tick({
            $size=$window.ClientSize
            if ($window.WindowState -eq 'Minimized') { $size=[Drawing.Size]::Empty }
            $null=$gpu.Render($size.Width,$size.Height,$clock.Elapsed.TotalSeconds*0.7,0.42,$false)
        })
        $window.Add_FormClosing({ $timer.Stop(); $gpu.Dispose() })
        $timer.Start()
        [Windows.Forms.Application]::Run($window)
    }
} finally {
    try {
        if ($timer) { $timer.Dispose() }
        if ($gpu) { $gpu.Dispose() }
        if ($window) { $window.Dispose() }
    } finally {
        foreach ($lib in $libs.Values) { [Runtime.InteropServices.NativeLibrary]::Free($lib) }
        foreach ($name in 'gpuStep','gpuCamera') {
            $dll=Join-Path $work "$name.dll"
            if (Test-Path -LiteralPath $dll) { Remove-Item -LiteralPath $dll }
        }
        Remove-Item -LiteralPath $work
    }
}
