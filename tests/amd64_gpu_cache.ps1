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
        $queue.Reference([uint[]]@(255))[0]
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
    'GPU cache hit, edits, failed build isolation, target separation, eviction and clear passed'
} finally {
    & $run -ClearCache
    foreach ($file in $inputFile,$module,$manifest,$copy) { [IO.File]::Delete($file) }
    $work.Delete()
}
