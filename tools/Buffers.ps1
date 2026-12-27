# Optional PowerShell 7 host. The Run block owns a queue only for its duration.
[CmdletBinding(DefaultParameterSetName='Run')]
param(
    [Parameter(Mandatory,ParameterSetName='List')][switch]$List,
    [Parameter(Mandatory,ParameterSetName='Run')][string]$Compiler,
    [Parameter(ParameterSetName='Run')][ValidateSet('Replay','Vulkan')][string]$Backend='Vulkan',
    [Parameter(ParameterSetName='Run')][int]$Device=0,
    [Parameter(ParameterSetName='Run')][ValidateNotNullOrEmpty()][string]$Source,
    [Parameter(ParameterSetName='Run')][ValidateNotNullOrEmpty()][string]$Kernel,
    [Parameter(Mandatory,ParameterSetName='Run')][scriptblock]$Run
)
$ErrorActionPreference='Stop'
if (-not ('CodelangBuffers' -as [type])) {
    Add-Type -Path (Join-Path $PSScriptRoot 'Buffers.cs'),(Join-Path $PSScriptRoot 'Vulkan.cs'),(Join-Path $PSScriptRoot 'VulkanCompute.cs')
}
if ($List) {
    $index=0
    foreach ($description in [CodelangBuffers]::ListDevices()) { "[$index] $description"; $index++ }
    return
}
if ([bool]$Source -ne [bool]$Kernel) { throw 'Specify both -Source and -Kernel' }
$work=Join-Path ([IO.Path]::GetTempPath()) ('codelang-buffers-'+[guid]::NewGuid().ToString('N'))
$snapshot=Join-Path $work 'kernel.cl'
$shader=Join-Path $work 'kernel.spv'
$project=Join-Path (Split-Path -Parent $PSScriptRoot) 'stdlib/gpu.clproj'
$names='gpuAllocate','gpuHost','gpuTransfer'
if ($Source) { $names+='gpuDispatch','reference' }
$ext=if ($IsWindows) { '.dll' } else { '.so' }
$libs=@{}
$entry=@{}
$queue=$null
New-Item -ItemType Directory -Path $work | Out-Null
try {
    if ($Source) {
        # Compile both targets from one immutable copy of a standalone file.
        [IO.File]::WriteAllBytes($snapshot,[IO.File]::ReadAllBytes((Resolve-Path -LiteralPath $Source).ProviderPath))
        & $Compiler build $snapshot $Kernel --target spirv-compute --strict -o $shader
        if ($LASTEXITCODE) { throw "Could not build compute kernel $Kernel" }
    }
    foreach ($name in $names) {
        $lib=Join-Path $work "$name$ext"
        $symbol=$name
        if ($name -eq 'reference') {
            $symbol=$Kernel
            & $Compiler build $snapshot $Kernel --library --strict -o $lib
        } else {
            & $Compiler build $project $name --library --strict --separate -o $lib
        }
        if ($LASTEXITCODE) { throw "Could not build $name" }
        $libs[$name]=[Runtime.InteropServices.NativeLibrary]::Load($lib)
        $entry[$name]=[Runtime.InteropServices.NativeLibrary]::GetExport($libs[$name],$symbol)
    }
    if ($Source) {
        $queue=[CodelangBuffers]::new($entry.gpuAllocate,$entry.gpuHost,$entry.gpuTransfer,($Backend -eq 'Replay'),$Device,
            $entry.gpuDispatch,$entry.reference,[IO.File]::ReadAllBytes($shader))
    } else {
        $queue=[CodelangBuffers]::new($entry.gpuAllocate,$entry.gpuHost,$entry.gpuTransfer,($Backend -eq 'Replay'),$Device)
    }
    & $Run $queue
} finally {
    try { if ($queue) { $queue.Dispose() } }
    finally {
        foreach ($lib in $libs.Values) { [Runtime.InteropServices.NativeLibrary]::Free($lib) }
        foreach ($name in $names) {
            $lib=Join-Path $work "$name$ext"
            if (Test-Path -LiteralPath $lib) { Remove-Item -LiteralPath $lib }
        }
        foreach ($file in $snapshot,$shader) {
            if (Test-Path -LiteralPath $file) { Remove-Item -LiteralPath $file }
        }
        Remove-Item -LiteralPath $work
    }
}
