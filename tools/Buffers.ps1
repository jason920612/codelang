# Optional PowerShell 7 host. The Run block owns a queue only for its duration.
[CmdletBinding(DefaultParameterSetName='Run')]
param(
    [Parameter(Mandatory,ParameterSetName='List')][switch]$List,
    [Parameter(Mandatory,ParameterSetName='Run')][string]$Compiler,
    [ValidateSet('Replay','Vulkan','OpenGL','DirectX12','Metal')][string]$Backend='Vulkan',
    [Parameter(ParameterSetName='Run')][int]$Device=0,
    [Parameter(ParameterSetName='Run')][switch]$Graphics,
    [Parameter(ParameterSetName='Run')][switch]$Parallel,
    [Parameter(ParameterSetName='Run')][ValidateNotNullOrEmpty()][string]$Source,
    [Parameter(ParameterSetName='Run')][ValidateNotNullOrEmpty()][string]$Kernel,
    [Parameter(Mandatory,ParameterSetName='Run')][scriptblock]$Run,
    [string[]]$MetalCommand
)
$ErrorActionPreference='Stop'
if ($Backend -eq 'Metal' -and !$MetalCommand) { throw 'Specify -MetalCommand to start MetalHost.swift --queue' }
if ($Backend -ne 'Metal' -and $MetalCommand) { throw '-MetalCommand requires -Backend Metal' }
if (-not ('CodelangBuffers' -as [type])) {
    $files='Buffers.cs','Vulkan.cs','VulkanCompute.cs','DirectX12.cs','Metal.cs','GlContext.cs','OpenGL.cs','Mesh.cs','OpenGLDraw.cs'
    Add-Type -Path ($files | ForEach-Object { Join-Path $PSScriptRoot $_ })
}
if ($List) {
    $index=0
    foreach ($description in [CodelangBuffers]::ListDevices($Backend,$MetalCommand)) { "[$index] $description"; $index++ }
    return
}
if ($Parallel -and $Backend -eq 'OpenGL') { throw 'OpenGL requires one queue' }
if ([bool]$Source -ne [bool]$Kernel) { throw 'Specify both -Source and -Kernel' }
if ($Graphics -and ($Backend -ne 'OpenGL' -or $Source)) { throw 'Use -Graphics with -Backend OpenGL and no compute kernel' }
$work=Join-Path ([IO.Path]::GetTempPath()) ('codelang-buffers-'+[guid]::NewGuid().ToString('N'))
$snapshot=Join-Path $work 'kernel.cl'
$target=if ($Backend -eq 'DirectX12') { 'hlsl-compute' } elseif ($Backend -eq 'Metal') { 'metal-compute' } else { 'spirv-compute' }
$shader=Join-Path $work 'kernel.shader'
$project=Join-Path (Split-Path -Parent $PSScriptRoot) 'stdlib/gpu.clproj'
$names='gpuAllocate','gpuHost','gpuTransfer'
if ($Parallel) { $names+='gpuSchedule' }
if ($Source) { $names+='gpuDispatch','reference' }
if ($Backend -eq 'OpenGL') { $names+='gpuGlPlan' }
if ($Backend -eq 'DirectX12') { $names+='gpuDxPlan' }
if ($Backend -eq 'Metal') { $names+='gpuMetalPlan' }
if ($Graphics) { $names+='gpuMeshRange','gpuSurface','gpuCamera','gpuQuad','gpuCurve','gpuRevolve' }
$ext=if ($IsWindows) { '.dll' } else { '.so' }
$libs=@{}
$entry=@{gpuSchedule=[IntPtr]::Zero;gpuDispatch=[IntPtr]::Zero;reference=[IntPtr]::Zero;gpuGlPlan=[IntPtr]::Zero;gpuDxPlan=[IntPtr]::Zero;gpuMetalPlan=[IntPtr]::Zero}
$queue=$null
New-Item -ItemType Directory -Path $work | Out-Null
try {
    if ($Source) {
        # Compile both targets from one immutable copy of a standalone file.
        [IO.File]::WriteAllBytes($snapshot,[IO.File]::ReadAllBytes((Resolve-Path -LiteralPath $Source).ProviderPath))
        & $Compiler build $snapshot $Kernel --target $target --strict -o $shader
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
    $binary=$null
    if ($Source) { $binary=[IO.File]::ReadAllBytes($shader) }
    $queue=[CodelangBuffers]::new($entry.gpuAllocate,$entry.gpuHost,$entry.gpuTransfer,$Backend,$Device,
        $entry.gpuDispatch,$entry.reference,$binary,$entry.gpuGlPlan,$entry.gpuDxPlan,$entry.gpuMetalPlan,$MetalCommand,$entry.gpuSchedule)
    if ($Graphics) {
        $queue.EnableGraphics($entry.gpuMeshRange,$entry.gpuSurface,$entry.gpuCamera,$entry.gpuQuad,$entry.gpuCurve,$entry.gpuRevolve,
            (Get-Content -LiteralPath (Join-Path $PSScriptRoot 'mesh.vert') -Raw),
            (Get-Content -LiteralPath (Join-Path $PSScriptRoot 'mesh.frag') -Raw))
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
