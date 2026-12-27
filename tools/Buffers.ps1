# Optional PowerShell 7 host. The Run block owns a queue only for its duration.
[CmdletBinding(DefaultParameterSetName='Run')]
param(
    [Parameter(Mandatory,ParameterSetName='Clear')][switch]$ClearCache,
    [Parameter(Mandatory,ParameterSetName='List')][switch]$List,
    [Parameter(Mandatory,ParameterSetName='Run')][string]$Compiler,
    [ValidateSet('Replay','Vulkan','OpenGL','DirectX12','Metal')][string]$Backend='Vulkan',
    [Parameter(ParameterSetName='Run')][int]$Device=0,
    [Parameter(ParameterSetName='Run')][ValidateRange(0,[long]::MaxValue)][long]$BufferBudgetBytes,
    [Parameter(ParameterSetName='Run')][switch]$NoCache,
    [Parameter(ParameterSetName='Run')][ref]$BuildInfo,
    [Parameter(ParameterSetName='Run')][switch]$Graphics,
    [Parameter(ParameterSetName='Run')][switch]$Parallel,
    [Parameter(ParameterSetName='Run')][switch]$PreferParallel,
    [Parameter(ParameterSetName='Run')][ValidateNotNullOrEmpty()][string]$Source,
    [Parameter(ParameterSetName='Run')][ValidateNotNullOrEmpty()][string]$Kernel,
    [Parameter(Mandatory,ParameterSetName='Run')][scriptblock]$Run,
    [string[]]$MetalCommand
)
$ErrorActionPreference='Stop'
if ($ClearCache) {
    if ('CodelangGpuBuild' -as [type]) { [CodelangGpuBuild]::Clear() }
    return
}
if ($Backend -eq 'Metal' -and !$MetalCommand) { throw 'Specify -MetalCommand to start MetalHost.swift --queue' }
if ($Backend -ne 'Metal' -and $MetalCommand) { throw '-MetalCommand requires -Backend Metal' }
if (-not ('CodelangBuffers' -as [type])) {
    $files='GpuBuild.cs','Buffers.cs','Vulkan.cs','VulkanCompute.cs','VulkanDraw.cs','VulkanMeshShaders.cs','DirectX12.cs','DirectX12Draw.cs','Metal.cs','GlContext.cs','OpenGL.cs','Mesh.cs','OpenGLDraw.cs'
    Add-Type -Path ($files | ForEach-Object { Join-Path $PSScriptRoot $_ })
}
if (-not ('CodelangGpuBuild' -as [type]) -or ![CodelangGpuBuild].GetProperty('MeshHit') -or ![CodelangBuffers].GetProperty('BufferBudgetBytes') -or ![CodelangBuffers].GetNestedType('Renderer','NonPublic')) {
    throw 'Start a new PowerShell process to use the updated GPU host'
}
if ($List) {
    $index=0
    foreach ($description in [CodelangBuffers]::ListDevices($Backend,$MetalCommand)) { "[$index] $description"; $index++ }
    return
}
if ($Parallel -and $PreferParallel) { throw 'Choose either -Parallel or -PreferParallel' }
if ($Parallel -and $Backend -eq 'OpenGL') { throw 'OpenGL requires one queue' }
if ([bool]$Source -ne [bool]$Kernel) { throw 'Specify both -Source and -Kernel' }
if ($Graphics -and ($Backend -eq 'Replay' -or $Source)) { throw 'Use -Graphics with OpenGL, Vulkan, DirectX12 or Metal and no compute kernel' }
if ($Graphics -and $Backend -in 'DirectX12','Metal' -and ![CodelangBuffers].Assembly.GetType("Codelang$Backend",$true,$true).GetInterface('Renderer')) {
    throw "Start a new PowerShell process to use $Backend graphics"
}
if ($Graphics -and $Parallel) { throw 'Graphics requires one queue' }
$target=if ($Backend -eq 'DirectX12') { 'hlsl-compute' } elseif ($Backend -eq 'Metal') { 'metal-compute' } else { 'spirv-compute' }
$gpuRoot=Join-Path (Split-Path -Parent $PSScriptRoot) 'stdlib'
$names='gpuAllocate','gpuHost','gpuTransfer'
if ($PSBoundParameters.ContainsKey('BufferBudgetBytes')) { $names+='gpuBudget' }
if ($Parallel -or $PreferParallel) { $names+='gpuQueuePlan','gpuSchedule' }
if ($Source) { $names+='gpuDispatch' }
if ($Backend -eq 'OpenGL') { $names+='gpuGlPlan' }
if ($Backend -eq 'DirectX12') { $names+='gpuDxPlan' }
if ($Backend -eq 'Metal') { $names+='gpuMetalPlan' }
if ($Graphics) {
    $names+='gpuMeshRange','gpuImageBytes','gpuTexelRegion','gpuCamera','gpuQuad','gpuCurve','gpuRevolve'
    if ($Backend -eq 'Vulkan') { $names+='gpuVkVertices','gpuVkSampler','gpuVkBarrier' }
    elseif ($Backend -eq 'DirectX12') { $names+='gpuDxSampler','gpuDxImage','gpuDxFootprint' }
    elseif ($Backend -eq 'Metal') { $names+='gpuMetalSampler','gpuMetalDraw' }
    else { $names+='gpuSampler' }
}
$kernelPath=if ($Source) { (Resolve-Path -LiteralPath $Source).ProviderPath } else { '' }
$compilerPath=if ([IO.Path]::GetDirectoryName($Compiler)) {
    (Resolve-Path -LiteralPath $Compiler).ProviderPath
} else {
    (Get-Command -Name $Compiler -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source
}
$gpuBuild=[CodelangGpuBuild]::Prepare($compilerPath,$gpuRoot,$kernelPath,$Kernel,$target,$names,$NoCache.IsPresent,($Graphics -and $Backend -eq 'Vulkan'))
if ($BuildInfo) {
    $BuildInfo.Value=[pscustomobject]@{
        Compiled=$gpuBuild.Compiled; LibraryHits=$gpuBuild.LibraryHits; ShaderHit=$gpuBuild.ShaderHit; MeshHit=$gpuBuild.MeshHit
        CacheBytes=$gpuBuild.CacheBytes; CachedKernels=$gpuBuild.CachedKernels
    }
}
$binary=$null
if ($Source) { $binary=$gpuBuild.Bytes('shader'); $names+='reference' }
$work=[IO.Directory]::CreateTempSubdirectory('codelang-buffers-').FullName
$ext=if ($IsWindows) { '.dll' } else { '.so' }
$libs=@{}
$entry=@{gpuQueuePlan=[IntPtr]::Zero;gpuSchedule=[IntPtr]::Zero;gpuDispatch=[IntPtr]::Zero;reference=[IntPtr]::Zero;gpuGlPlan=[IntPtr]::Zero;gpuDxPlan=[IntPtr]::Zero;gpuMetalPlan=[IntPtr]::Zero}
$entry.gpuBudget=[IntPtr]::Zero
$entry.gpuVkBarrier=[IntPtr]::Zero
$entry.gpuVkVertices=[IntPtr]::Zero
$queue=$null
try {
    foreach ($name in $names) {
        $lib=Join-Path $work "$name$ext"
        $symbol=if ($name -eq 'reference') { $Kernel } else { $name }
        [IO.File]::WriteAllBytes($lib,$gpuBuild.Bytes($name))
        $libs[$name]=[Runtime.InteropServices.NativeLibrary]::Load($lib)
        $entry[$name]=[Runtime.InteropServices.NativeLibrary]::GetExport($libs[$name],$symbol)
    }
    $queue=[CodelangBuffers]::new($entry.gpuAllocate,$entry.gpuHost,$entry.gpuTransfer,$Backend,$Device,
        $entry.gpuDispatch,$entry.reference,$binary,$entry.gpuGlPlan,$entry.gpuDxPlan,$entry.gpuMetalPlan,$MetalCommand,$entry.gpuSchedule,
        $entry.gpuQueuePlan,$PreferParallel.IsPresent,$entry.gpuBudget,$BufferBudgetBytes,$Graphics.IsPresent)
    if ($Graphics) {
        $vertex=$fragment=''
        $sampler=$entry.gpuVkSampler
        $barrier=$entry.gpuVkBarrier
        $limit=$entry.gpuVkVertices
        if ($Backend -eq 'OpenGL') {
            $vertex=Get-Content -LiteralPath (Join-Path $PSScriptRoot 'mesh.vert') -Raw
            $fragment=Get-Content -LiteralPath (Join-Path $PSScriptRoot 'mesh.frag') -Raw
            $sampler=$entry.gpuSampler
        } elseif ($Backend -eq 'DirectX12') {
            $vertex=Get-Content -LiteralPath (Join-Path $PSScriptRoot 'mesh.hlsl') -Raw
            $sampler=$entry.gpuDxSampler
            $barrier=$entry.gpuDxImage
            $limit=$entry.gpuDxFootprint
        } elseif ($Backend -eq 'Metal') {
            $sampler=$entry.gpuMetalSampler
            $limit=$entry.gpuMetalDraw
        }
        $queue.EnableGraphics($entry.gpuMeshRange,$entry.gpuImageBytes,$entry.gpuTexelRegion,$sampler,
            $entry.gpuCamera,$entry.gpuQuad,$entry.gpuCurve,$entry.gpuRevolve,$vertex,$fragment,$barrier,$limit,$gpuBuild)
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
        Remove-Item -LiteralPath $work
    }
}
