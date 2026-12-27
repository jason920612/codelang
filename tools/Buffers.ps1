# Optional PowerShell 7 host. The Run block owns a queue only for its duration.
[CmdletBinding(DefaultParameterSetName='Run')]
param(
    [Parameter(Mandatory,ParameterSetName='List')][switch]$List,
    [Parameter(Mandatory,ParameterSetName='Run')][string]$Compiler,
    [Parameter(ParameterSetName='Run')][ValidateSet('Replay','Vulkan')][string]$Backend='Vulkan',
    [Parameter(ParameterSetName='Run')][int]$Device=0,
    [Parameter(Mandatory,ParameterSetName='Run')][scriptblock]$Run
)
$ErrorActionPreference='Stop'
if (-not ('CodelangBuffers' -as [type])) {
    Add-Type -Path (Join-Path $PSScriptRoot 'Buffers.cs'),(Join-Path $PSScriptRoot 'Vulkan.cs')
}
if ($List) {
    $index=0
    foreach ($description in [CodelangBuffers]::ListDevices()) { "[$index] $description"; $index++ }
    return
}
$work=Join-Path ([IO.Path]::GetTempPath()) ('codelang-buffers-'+[guid]::NewGuid().ToString('N'))
$project=Join-Path (Split-Path -Parent $PSScriptRoot) 'stdlib/gpu.clproj'
$names='gpuAllocate','gpuHost','gpuTransfer'
$ext=if ($IsWindows) { '.dll' } else { '.so' }
$libs=@{}
$entry=@{}
$queue=$null
New-Item -ItemType Directory -Path $work | Out-Null
try {
    foreach ($name in $names) {
        $lib=Join-Path $work "$name$ext"
        & $Compiler build $project $name --library --strict --separate -o $lib
        if ($LASTEXITCODE) { throw "Could not build $name" }
        $libs[$name]=[Runtime.InteropServices.NativeLibrary]::Load($lib)
        $entry[$name]=[Runtime.InteropServices.NativeLibrary]::GetExport($libs[$name],$name)
    }
    $queue=[CodelangBuffers]::new($entry.gpuAllocate,$entry.gpuHost,$entry.gpuTransfer,($Backend -eq 'Replay'),$Device)
    & $Run $queue
} finally {
    try { if ($queue) { $queue.Dispose() } }
    finally {
        foreach ($lib in $libs.Values) { [Runtime.InteropServices.NativeLibrary]::Free($lib) }
        foreach ($name in $names) {
            $lib=Join-Path $work "$name$ext"
            if (Test-Path -LiteralPath $lib) { Remove-Item -LiteralPath $lib }
        }
        Remove-Item -LiteralPath $work
    }
}
