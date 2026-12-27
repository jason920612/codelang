# Run the same peak-capacity and staging lifetime checks on each queue.
param([Parameter(Mandatory)][string]$Compiler,
    [ValidateSet('Replay','Vulkan','OpenGL','DirectX12','Metal')][string]$Backend='Replay',
    [int]$Device=0,[string[]]$MetalCommand)
$ErrorActionPreference='Stop'
$run=Join-Path $PSScriptRoot '../tools/Buffers.ps1'
$options=@{Compiler=$Compiler; Backend=$Backend; Device=$Device; MetalCommand=$MetalCommand}
function Assert-BudgetRejected([scriptblock]$Action) {
    try { $null=& $Action }
    catch {
        if (!$_.Exception.GetBaseException().Message.Contains('Buffer capacity budget exceeded')) { throw }
        return
    }
    throw "Over-budget allocation succeeded: $Action"
}
function Assert-Counters($Queue,[long]$Current,[long]$Peak) {
    if ($Queue.CapacityBytes -ne $Current -or $Queue.PeakCapacityBytes -ne $Peak -or
        $Queue.RemainingBufferBytes -ne ($Queue.BufferBudgetBytes-$Current)) {
        throw "Expected capacity $Current peak $Peak, got $($Queue.CapacityBytes) and $($Queue.PeakCapacityBytes)"
    }
}
& $run @options -BufferBudgetBytes 64 -PreferParallel -Run {
    param($q)
    if ($q.BufferBudgetBytes -ne 64) { throw 'Missing budget' }
    Assert-Counters $q 0 0
    Assert-BudgetRejected { $q.Create(65,'Storage') }
    $a=$q.Create(32,'Storage')
    $q.Upload($a,0,[byte[]](7,6,5,4))
    $initial=$q.AllocatedBytes
    # New capacity alone fits. The old allocation still owns 32 bytes.
    Assert-BudgetRejected { $q.Resize($a,33) }
    if ($a.Capacity -ne 32 -or $a.Initialized -ne 4 -or $q.AllocatedBytes -ne $initial -or
        ($q.Read($a,0,4) -join ',') -ne '7,6,5,4') { throw 'Rejected resize changed the old buffer' }
    Assert-Counters $q 32 32
    $q.Resize($a,32)
    Assert-Counters $q 32 64
    if ($a.Initialized) { throw 'Successful resize retained old contents' }
    $b=$q.Create(1,'Staging')
    $data=[byte[]](1..32)
    Assert-BudgetRejected { $q.UploadAsync($a,0,0,$data) }
    Assert-Counters $q 33 64
    if ($q.Submitted -or $q.PendingReleases -or $a.LastUse) { throw 'Denied upload submitted work' }
    $q.Release($b)
    $ticket=$q.UploadAsync($a,0,0,$data)
    Assert-Counters $q 64 64
    Assert-BudgetRejected { $q.ReadAsync($a,0,$ticket,32) }
    if ($q.Submitted -ne $ticket -or $q.PendingReleases -ne 1) { throw 'Denied read changed the queue' }
    $null=$q.Wait($ticket)
    Assert-Counters $q 32 64
    $snapshot=$q.ReadAsync($a,0,$ticket,32)
    $q.Retire($a)
    Assert-Counters $q 64 64
    Assert-BudgetRejected { $q.Create(1,'Index') }
    $null=$q.Wait($snapshot.Ticket)
    Assert-Counters $q 32 64
    if (![Linq.Enumerable]::SequenceEqual[byte]($data,$q.Receive($snapshot))) { throw 'Snapshot mismatch' }
    Assert-Counters $q 0 64
    $c=$q.Create(64,'Vertex')
    $q.Release($c)
    if ($q.PendingReleases -or $q.AllocatedBytes) { throw 'Leaked allocation' }
    Assert-Counters $q 0 64
    "$Backend device $Device capacity, resize and staging budget passed"
}
if ($Backend -eq 'OpenGL') {
    & $run @options -BufferBudgetBytes 108 -Graphics -Run {
        param($q)
        [single[]]$v=-1,-1,0,0,0,1,0,0, 1,-1,0,0,0,1,1,0, -1,1,0,0,0,1,0,1
        # The vertex buffer fits. Failing the second allocation must free it.
        Assert-BudgetRejected { $q.CreateMesh($v,[uint[]](0,1,2,0,1,2)) }
        Assert-Counters $q 0 96
        if ($q.AllocatedBytes) { throw 'Leaked vertex buffer' }
        $mesh=$q.CreateMesh($v,[uint[]](0,1,2))
        Assert-Counters $q 108 108
        $q.RetireMesh($mesh)
        Assert-Counters $q 0 108
    }
}
if ($Backend -eq 'Replay') {
    & $run @options -BufferBudgetBytes 0 -Run {
        param($q)
        Assert-BudgetRejected { $q.Create(1,'Staging') }
        Assert-Counters $q 0 0
    }
    & $run @options -BufferBudgetBytes ([long]::MaxValue) -Run {
        param($q)
        $b=$q.Create(1,'Uniform')
        Assert-Counters $q 1 1
        $q.Release($b)
    }
    & $run @options -Run {
        param($q)
        if ($null -ne $q.BufferBudgetBytes -or $null -ne $q.CapacityBytes -or
            $null -ne $q.PeakCapacityBytes -or $null -ne $q.RemainingBufferBytes) { throw 'Implicit budget' }
        $q.Release($q.Create(1,'Storage'))
    }
}
