# Exercise the same two dependent commands with and without a peer queue.
param([Parameter(Mandatory)][string]$Compiler,
    [ValidateSet('Replay','Vulkan','OpenGL','DirectX12','Metal')][string]$Backend='Replay',
    [int]$Device=0,[string[]]$MetalCommand,[ValidateRange(1,2)][int]$ExpectedQueues)
$ErrorActionPreference='Stop'
$run=Join-Path $PSScriptRoot '../tools/Buffers.ps1'
$options=@{ Compiler=$Compiler; Backend=$Backend; Device=$Device; MetalCommand=$MetalCommand
    Source=(Join-Path $PSScriptRoot '../examples/compute.cl'); Kernel='invertWord' }
function Assert-Rejected([scriptblock]$Action,[string]$Reason) {
    try { $null=& $Action }
    catch {
        if (!$_.Exception.GetBaseException().Message.Contains($Reason)) { throw }
        return
    }
    throw "Expected rejection for $Reason"
}
Assert-Rejected { & $run @options -PreferParallel -Parallel -Run { throw 'Conflicting options executed' } } 'Choose either'
if ($Backend -eq 'Replay') {
    $invalid=$options.Clone()
    $invalid.Device=1
    Assert-Rejected { & $run @invalid -PreferParallel -Run { throw 'Wrong device' } } 'device'
}
$probe={
    param($q)
    $a,$b=$q.Create(8,'Storage'),$q.Create(8,'Storage')
    $q.Upload($a,0,[byte[]](0,1,2,3,4,5,6,255))
    $one=$q.Dispatch($a,0,$b,0,2)
    Assert-Rejected { $q.Copy($b,0,0,$a,0,$one,8) } 'GPU contract rejected'
    $two=$q.Copy($b,0,$one,$a,0,$one,8)
    if ($two -ne 2 -or $q.LastQueue -ne ($q.QueueCount-1) -or $q.LastWait -ne ($q.QueueCount-1)) {
        throw "Incorrect execution order on $($q.Name)"
    }
    $null=$q.Wait($two)
    if (($q.Read($a,0,8) -join ',') -ne '255,254,253,252,251,250,249,0') { throw 'Incorrect output' }
    [pscustomobject]@{ Name=$q.Name; Count=$q.QueueCount; Reason=$q.QueueFallback }
}
$actual=& $run @options -PreferParallel -Run $probe
if (($ExpectedQueues -and $actual.Count -ne $ExpectedQueues) -or
    ($actual.Count -eq 1) -ne [bool]$actual.Reason) { throw "Unexpected preference result $actual" }
if ($actual.Count -eq 1) {
    Assert-Rejected { & $run @options -Parallel -Run { throw 'Silently downgraded' } } $actual.Reason
} else {
    $required=& $run @options -Parallel -Run $probe
    if ($required.Count -ne 2 -or $required.Reason) { throw 'Dual queue required' }
}
$default=& $run @options -Run $probe
if ($default.Count -ne 1 -or $default.Reason) { throw 'Default queue count changed' }
"$($actual.Name) preferred queues=$($actual.Count) fallback=$($actual.Reason)"
