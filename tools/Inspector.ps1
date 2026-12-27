# Optional Windows AMD64 inspector. Run in a dedicated PowerShell 7 process.
param([Parameter(Mandatory)][string]$Compiler, [switch]$Smoke)
$ErrorActionPreference='Stop'
Add-Type -AssemblyName System.Windows.Forms
$types=[Windows.Forms.Form],[Windows.Forms.Message],[Drawing.Bitmap],[Drawing.Rectangle]
$refs=@($types | ForEach-Object { $_.Assembly.Location })
$refs+=@('System.ComponentModel','System.ComponentModel.Primitives','System.ComponentModel.TypeConverter',
    'System.Collections','System.ObjectModel','System.Runtime.InteropServices','System.Runtime','System.Console','System.Text.Encoding.Extensions')
$src=@('Gpu.cs','DesktopEvents.cs','Inspector.cs') | ForEach-Object { Join-Path $PSScriptRoot $_ }
Add-Type -Path $src -ReferencedAssemblies $refs
[Windows.Forms.Application]::SetUnhandledExceptionMode([Windows.Forms.UnhandledExceptionMode]::ThrowException)
$null=[Windows.Forms.Application]::SetHighDpiMode('PerMonitorV2')
$work=Join-Path ([IO.Path]::GetTempPath()) ('codelang-inspector-'+[guid]::NewGuid().ToString('N'))
$root=Split-Path -Parent $PSScriptRoot
$projects=@{inspector='examples/inspector.clproj';gpuStep='stdlib/gpu.clproj';gpuCamera='stdlib/gpu.clproj'}
$libs=@{}
$entry=@{}
$window=$null
New-Item -ItemType Directory -Path $work | Out-Null
try {
    foreach ($name in $projects.Keys) {
        $dll=Join-Path $work "$name.dll"
        & $Compiler build (Join-Path $root $projects[$name]) $name --library --strict --separate -o $dll
        if ($LASTEXITCODE) { throw "Could not build $name" }
        $libs[$name]=[Runtime.InteropServices.NativeLibrary]::Load($dll)
        $entry[$name]=[Runtime.InteropServices.NativeLibrary]::GetExport($libs[$name],$name)
    }
    $window=[CodelangInspector]::new($entry.inspector,$entry.gpuStep,$entry.gpuCamera)
    if ($Smoke) {
        $window.Smoke()
        'Windows inspector passed selection, focus, IME replay, commit, capture, scaling and close'
    } else {
        [Windows.Forms.Application]::Run($window)
    }
} finally {
    try { if ($window) { $window.Dispose() } }
    finally {
        foreach ($lib in $libs.Values) { [Runtime.InteropServices.NativeLibrary]::Free($lib) }
        foreach ($name in $projects.Keys) {
            $dll=Join-Path $work "$name.dll"
            if (Test-Path -LiteralPath $dll) { Remove-Item -LiteralPath $dll }
        }
        Remove-Item -LiteralPath $work
    }
}
