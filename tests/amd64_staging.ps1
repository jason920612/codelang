param([Parameter(Mandatory)][string]$Compiler,
    [ValidateSet('Replay','Vulkan','DirectX12','OpenGL','Metal')][string]$Backend='Replay',
    [int]$Device=0,[string[]]$MetalCommand,[switch]$Parallel)
$ErrorActionPreference='Stop'
$run=Join-Path $PSScriptRoot '../tools/Buffers.ps1'
$file=Join-Path $PSScriptRoot '../examples/compute.cl'
& $run -Compiler $Compiler -Backend $Backend -Device $Device -MetalCommand $MetalCommand -Parallel:$Parallel -Source $file -Kernel invertWord -Run {
    param($q)
    function Assert-Rejected([scriptblock]$Action,[string]$Reason='GPU contract rejected') {
        try { $null=& $Action }
        catch {
            if (!$_.Exception.GetBaseException().Message.Contains($Reason)) { throw }
            return
        }
        throw "Unexpected success $Action"
    }
    function Assert-Bytes($Snapshot,[byte[]]$Expected) {
        if (![Linq.Enumerable]::SequenceEqual[byte]($q.Receive($Snapshot),$Expected)) {
            throw "Readback mismatch at ticket $($Snapshot.Ticket)"
        }
    }
    $n=65539
    $bytes=4*$n
    $source=$q.Create($bytes+3,'Storage')
    $target=$q.Create($bytes,'Storage')
    $initial=$q.AllocatedBytes
    $data=[byte[]]::new($bytes+3)
    [Random]::new(348).NextBytes($data)
    $expected=$data.Clone()
    Assert-Rejected { $q.ReadAsync($source,0,0,1) }
    Assert-Rejected { $q.UploadAsync($source,1,0,$data) }
    Assert-Rejected { $q.UploadAsync($source,0,1,$data) }
    if ($q.AllocatedBytes -ne $initial -or $q.Submitted) { throw 'Allocated before validation' }
    $first=$q.UploadAsync($source,0,0,$data)
    [Array]::Clear($data)
    $before=$q.ReadAsync($source,0,$first,$bytes+3)
    Assert-Rejected { $q.Receive($before) }
    $allocated=$q.AllocatedBytes
    [byte[]]$patch=1,2,3,4,5,6,7
    Assert-Rejected { $q.UploadAsync($source,1,$first,$patch) }
    Assert-Rejected { $q.ReadAsync($source,0,$before.Ticket,1) }
    Assert-Rejected { $q.ReadAsync($source,1,$first,2147483647) }
    if ($q.AllocatedBytes -ne $allocated -or $q.Submitted -ne 2) { throw 'Rejected transfer changed state' }
    $third=$q.UploadAsync($source,1,$before.Ticket,$patch)
    $after=$q.ReadAsync($source,1,$third,7)
    $compute=$q.Dispatch($source,$third,$target,0,$n)
    $result=$q.ReadAsync($target,0,$compute,$bytes)
    $unused=$q.ReadAsync($source,$bytes,$third,3)
    $q.Discard($unused)
    Assert-Rejected { $q.Receive($unused) } 'buffer'
    Assert-Rejected { $q.Discard($unused) } 'buffer'
    $q.Retire($source)
    $q.Retire($target)
    if ($q.Submitted -ne 7 -or $q.Completed -or $q.PendingReleases -ne 5) { throw 'Early synchronization' }
    if ($q.Wait(1) -ne 1 -or $q.PendingReleases -ne 4) { throw 'Upload staging lifetime' }
    Assert-Rejected { $q.Receive($before) }
    if ($q.Wait(2) -ne 2) { throw 'Early wait' }
    Assert-Bytes $before $expected
    Assert-Rejected { $q.Receive($before) } 'buffer'
    Assert-Rejected { $q.Discard($before) } 'buffer'
    Assert-Rejected { $q.Receive($after) }
    $null=$q.Poll()
    $null=$q.Wait(7)
    if ($q.PendingReleases) { throw 'Deferred staging leak' }
    $patch.CopyTo($expected,1)
    $inputWords=[uint[]]::new($n)
    [Buffer]::BlockCopy($expected,0,$inputWords,0,$bytes)
    [Buffer]::BlockCopy($q.Reference($inputWords),0,$expected,0,$bytes)
    [Array]::Resize([ref]$expected,$bytes)
    # Receive in reverse order, after both public buffers have been freed.
    Assert-Bytes $result $expected
    Assert-Bytes $after $patch
    if ($q.AllocatedBytes) { throw 'Readback leak' }
    # Shutdown also owns outstanding uploads and abandoned readbacks.
    $other=$q.Create(7,'Staging')
    $ready=$q.UploadAsync($other,0,0,$patch)
    $null=$q.ReadAsync($other,0,$ready,7)
    $q.Dispose()
    if ($q.AllocatedBytes -or $q.PendingReleases) { throw 'Staging drain' }
    "$($q.Name) queues=$($q.QueueCount) asynchronous upload, snapshots, discard and drain passed"
}
