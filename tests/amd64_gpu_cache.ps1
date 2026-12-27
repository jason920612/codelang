# Exercise cache identity and rejection without a GPU, SDK or external compiler.
param([Parameter(Mandatory)][string]$Compiler)
$ErrorActionPreference='Stop'
$run=Join-Path $PSScriptRoot '../tools/Buffers.ps1'
$cli=(Resolve-Path -LiteralPath $Compiler).ProviderPath
$example=Get-Content -LiteralPath (Join-Path $PSScriptRoot '../examples/compute.cl') -Raw
$work=[IO.Directory]::CreateTempSubdirectory('codelang-cache-test-')
$inputFile=Join-Path $work.FullName 'kernel.cl'
$manifest=Join-Path $work.FullName 'gpu.clproj'
$module=Join-Path $work.FullName 'gpu.cl'
$copy=Join-Path $work.FullName $(if ($IsWindows) { 'clself.exe' } else { 'clself' })
function Assert-Run([string]$Name,[long]$Answer,[int]$Builds,[switch]$Bypass) {
    $info=$null
    $actual=& $run -Compiler $cli -Backend Replay -Source $inputFile -Kernel $Name -NoCache:$Bypass -BuildInfo ([ref]$info) -Run {
        param($queue)
        $queue.Reference([uint[]]@(255,255))[1]
    }
    if ($actual -ne $Answer -or $info.Compiled -ne $Builds -or $info.ShaderHit -ne ($Builds -eq 0) -or
        $info.LibraryHits -ne (5-[Math]::Max(0,$Builds-1)) -or $info.CachedKernels -gt 8 -or $info.CacheBytes -gt 16MB) {
        throw "Incorrect result or cache metrics for $Name, got $actual and $info"
    }
}
function Assert-Rejected([scriptblock]$Call,[string]$Reason) {
    try { $null=& $Call }
    catch {
        if (!$_.Exception.GetBaseException().Message.Contains($Reason)) { throw }
        return
    }
    throw "Expected rejection for $Reason"
}
function Get-Product([string]$Target,[string]$Executable=$cli) {
    [CodelangGpuBuild]::Prepare($Executable,$work.FullName,$inputFile,'luminance',$Target,@('luminance'),$false)
}
try {
    & $run -ClearCache
    [IO.File]::WriteAllText($inputFile,$example)
    $stamp=[IO.File]::GetLastWriteTimeUtc($inputFile)
    Assert-Run luminance 76 6
    Assert-Run luminance 76 0
    Assert-Run invertWord 4294967040 2
    Assert-Run luminance 76 6 -Bypass
    Assert-Run luminance 76 0
    # Change the same entry name through all three supported signatures.
    # Each cached reference must retain the frame shape of its own shader.
    [IO.File]::WriteAllText($inputFile,@'
intent Luminance<i64>(p:0..4294967295, i:0..4294967295) -> 0..4294967295 {
    uses [];
    ensures result==i;
}
fn luminance implements Luminance { return [i] = i; }
'@)
    Assert-Run luminance 1 2
    Assert-Run luminance 1 0
    $two=[IO.File]::ReadAllText($inputFile)
    [IO.File]::WriteAllText($inputFile,@'
intent Luminance<i64>(p:0..4294967295, i:0..4294967295, size:1..4294967295) -> 0..4294967295 {
    uses [];
    ensures result==p/size;
}
fn luminance implements Luminance { return [p,size] = p/size; }
'@)
    Assert-Run luminance 127 2
    Assert-Run luminance 127 0
    [IO.File]::WriteAllText($inputFile,$two)
    Assert-Run luminance 1 0
    [IO.File]::WriteAllText($inputFile,$example)
    Assert-Run luminance 76 0
    # Same timestamp, path and length. Both the contract and the body changed.
    $edited=$example.Replace('*77','*76')
    [IO.File]::WriteAllText($inputFile,$edited)
    [IO.File]::SetLastWriteTimeUtc($inputFile,$stamp)
    Assert-Run luminance 75 2
    [IO.File]::WriteAllText($inputFile,$example.Replace('weighted/256','weighted/257'))
    Assert-Rejected { Assert-Run luminance 76 0 } 'Luminance'
    [IO.File]::WriteAllText($inputFile,$example.Replace('red [pixel]','red []'))
    Assert-Rejected { Assert-Run luminance 76 0 } 'missing-dependency'
    [IO.File]::WriteAllText($inputFile,$edited)
    Assert-Run luminance 75 0

    # Change only the installed project, then reuse one reference across
    # the three target formats. A returned byte array is never the cache.
    [IO.File]::WriteAllText($manifest,'project modules [Demo "gpu.cl" uses [] exports [luminance,swapRB,invertWord]]; strict;')
    [IO.File]::WriteAllText($module,$example)
    $spv=Get-Product spirv-compute
    if (!$spv.ShaderHit -or $spv.Compiled -ne 1) { throw 'Project invalidation' }
    $bytes=$spv.Bytes('shader')
    if ($bytes[0] -ne 3) { throw 'Invalid SPIR-V' }
    $bytes[0]=0
    foreach ($target in 'metal-compute','hlsl-compute') {
        $text=Get-Product $target
        if ($text.ShaderHit -or $text.Compiled -ne 1 -or $text.LibraryHits -ne 2) { throw "Wrong key $target" }
        $hot=Get-Product $target
        $prefix=if ($target -eq 'metal-compute') { '#include' } else { 'StructuredBuffer' }
        if (!$hot.ShaderHit -or $hot.Compiled -or ![Text.Encoding]::UTF8.GetString($hot.Bytes('shader')).StartsWith($prefix)) {
            throw "Wrong cached text $target"
        }
    }
    if ((Get-Product spirv-compute).Bytes('shader')[0] -ne 3) { throw 'Cache aliased caller data' }
    [IO.File]::WriteAllText($module,$example.Replace('weighted/256','weighted/257'))
    [IO.File]::WriteAllText($inputFile,$edited+" ")
    Assert-Rejected { Get-Product spirv-compute } 'Luminance'
    [IO.File]::WriteAllText($module,$example)
    [IO.File]::WriteAllText($inputFile,$edited)
    if ((Get-Product spirv-compute).Compiled) { throw 'Failed build replaced last good generation' }
    [IO.File]::WriteAllText($inputFile,$edited+" ")
    if ((Get-Product spirv-compute).Compiled -ne 2) { throw 'Failed project published a kernel' }
    [IO.File]::WriteAllText($module,$edited)
    if ((Get-Product spirv-compute).Compiled -ne 1) { throw 'Missed module edit' }
    [IO.File]::Copy($cli,$copy)
    if (!$IsWindows) { [IO.File]::SetUnixFileMode($copy,[IO.File]::GetUnixFileMode($cli)) }
    if ((Get-Product spirv-compute $copy).Compiled -ne 3) { throw 'Compiler path alias' }
    # An empty executable must never obtain the prior successful artifacts.
    [IO.File]::WriteAllBytes($copy,[byte[]]::new(0))
    try { $null=Get-Product spirv-compute $copy; throw 'Reused a replaced compiler' }
    catch { if ($_.Exception.Message -eq 'Reused a replaced compiler') { throw } }

    & $run -ClearCache
    [IO.File]::WriteAllText($inputFile,$example)
    Assert-Run luminance 76 6
    foreach ($i in 1..8) {
        [IO.File]::WriteAllText($inputFile,$example+([char]10)+"// $i")
        Assert-Run luminance 76 2
    }
    Assert-Run luminance 76 0
    [IO.File]::WriteAllText($inputFile,$example)
    Assert-Run luminance 76 2
    & $run -ClearCache
    Assert-Run luminance 76 6
    # The fixed Vulkan shaders have a separate source closure. Exercise
    # the actual strict encoder and the native ABI without opening a GPU.
    $root=$work.CreateSubdirectory('stdlib')
    $tree=$work.CreateSubdirectory('compiler')
    $machine=$tree.CreateSubdirectory('machine')
    $sources='mesh.clproj','mesh.cl','spirv.cl'
    function Get-Mesh([bool]$Bypass=$false) {
        [CodelangGpuBuild]::Prepare($cli,$root.FullName,'','','spirv-compute',@(),$Bypass,$true)
    }
    try {
        [IO.File]::Copy($manifest,(Join-Path $root.FullName 'gpu.clproj'))
        foreach ($key in $sources) {
            [IO.File]::Copy((Join-Path $PSScriptRoot "../compiler/machine/$key"),(Join-Path $machine.FullName $key))
        }
        $cold=Get-Mesh
        if ($cold.MeshHit -or $cold.Compiled -ne 1) { throw 'Missing cold mesh build' }
        $bytes=$cold.Bytes('vertex')
        $bytes[0]=0
        $hot=Get-Mesh
        if (!$hot.MeshHit -or $hot.Compiled -or $hot.Bytes('vertex')[0] -ne 3 -or
            $hot.Bytes('fragment')[0] -ne 3 -or $hot.CacheBytes -gt 16MB) { throw 'Incorrect mesh cache hit' }
        if ((Get-Mesh $true).MeshHit) { throw 'Mesh bypass reused the cache' }
        $shared=Join-Path $machine.FullName 'spirv.cl'
        $original=[IO.File]::ReadAllText($shared)
        $stamp=[IO.File]::GetLastWriteTimeUtc($shared)
        [IO.File]::WriteAllText($shared,$original.Replace('= width*65536+code;','= width*65535+code;'))
        [IO.File]::SetLastWriteTimeUtc($shared,$stamp)
        Assert-Rejected { Get-Mesh } 'mSpvHeader'
        [IO.File]::WriteAllText($shared,$original)
        if (!(Get-Mesh).MeshHit) { throw 'Failed proof displaced cached programs' }
        $layout=Join-Path $machine.FullName 'mesh.cl'
        $original=[IO.File]::ReadAllText($layout)
        [IO.File]::WriteAllText($layout,$original.Replace('code==17 && tail==1','code==17 && tail==2'))
        Assert-Rejected { Get-Mesh } 'SPIR-V opcode 17'
        [IO.File]::WriteAllText($layout,$original)
        if (!(Get-Mesh).MeshHit) { throw 'Rejected instruction displaced cached programs' }
        [IO.File]::AppendAllText((Join-Path $machine.FullName 'mesh.clproj')," ")
        if ((Get-Mesh).Compiled -ne 1) { throw 'Missed mesh project edit' }
    } finally {
        foreach ($key in $sources) { [IO.File]::Delete((Join-Path $machine.FullName $key)) }
        [IO.File]::Delete((Join-Path $root.FullName 'gpu.clproj'))
        $machine.Delete()
        $tree.Delete()
        $root.Delete()
    }
    'GPU cache hit, mesh assembly, edits, failed build isolation, target separation, eviction and clear passed'
} finally {
    & $run -ClearCache
    foreach ($file in $inputFile,$module,$manifest,$copy) { [IO.File]::Delete($file) }
    $work.Delete()
}
