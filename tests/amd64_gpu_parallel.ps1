param([Parameter(Mandatory)][string]$Compiler,
    [ValidateSet('Replay','Vulkan','DirectX12','Metal')][string]$Backend='Replay',
    [int]$Device=0,[string[]]$MetalCommand)
$ErrorActionPreference='Stop'
$run=Join-Path $PSScriptRoot '../tools/Buffers.ps1'
$file=Join-Path $PSScriptRoot '../examples/compute.cl'
& $run -Compiler $Compiler -Backend $Backend -Device $Device -MetalCommand $MetalCommand -Parallel -Source $file -Kernel invertWord -Run {
    param($q)
    function Assert-Order([int]$Ticket,[int]$Peer) {
        if ($q.LastQueue -ne (($Ticket-1)%2) -or $q.LastWait -ne $Peer -or $q.Submitted -ne $Ticket) {
            throw "Ticket $Ticket expected wait $Peer, got queue $($q.LastQueue) wait $($q.LastWait)"
        }
    }
    function Assert-Rejected([scriptblock]$Action) {
        try { $null=& $Action }
        catch {
            if (!$_.Exception.GetBaseException().Message.Contains('GPU contract rejected')) { throw }
            return
        }
        throw "Unexpected success $Action"
    }
    function Assert-Data($Buffer,[byte[]]$Expected) {
        if (![Linq.Enumerable]::SequenceEqual[byte]($Expected,$q.Read($Buffer,0,$Expected.Length))) {
            throw "Wrong readback after $($q.Completed)"
        }
    }
    if ($q.QueueCount -ne 2) { throw 'Single queue fallback' }
    $n=65539
    $size=$n*4
    $a,$b,$c,$d,$e,$f=1..6 | ForEach-Object { $q.Create($size,'Storage') }
    $random=[Random]::new(347)
    $left=[byte[]]::new($size)
    $right=[byte[]]::new($size)
    $random.NextBytes($left)
    $random.NextBytes($right)
    $q.Upload($a,0,$left)
    $q.Upload($d,0,$right)
    $words=[uint[]]::new($n)
    [Buffer]::BlockCopy($left,0,$words,0,$size)
    $inverted=[byte[]]::new($size)
    [Buffer]::BlockCopy($q.Reference($words),0,$inverted,0,$size)

    # The newer reader of A is on the eventual writer's own queue.
    Assert-Order ($q.Dispatch($a,0,$b,0,$n)) 0
    Assert-Order ($q.Copy($a,0,0,$c,0,0,$size)) 0
    Assert-Order ($q.Copy($d,0,0,$e,0,0,$size)) 0
    Assert-Rejected { $q.Copy($d,0,0,$a,0,1,$size) }
    Assert-Order 3 0
    if ($a.LastUse -ne 2 -or $d.LastUse -ne 3) { throw 'Rejected submission changed state' }
    Assert-Order ($q.Copy($d,0,0,$a,0,2,$size)) 1
    Assert-Order ($q.Dispatch($a,4,$f,0,$n)) 4
    # The peer reader of D (3) is later than the peer producer of B (1).
    Assert-Order ($q.Copy($b,0,1,$d,0,4,$size)) 3
    Assert-Order ($q.Dispatch($f,5,$c,2,$n)) 2
    Assert-Order ($q.Copy($e,0,3,$f,0,7,$size)) 7
    Assert-Order ($q.Copy($d,0,6,$c,0,7,$size)) 6
    Assert-Order ($q.Dispatch($c,9,$a,5,$n)) 9
    if ($q.Completed) { throw 'Unexpected implicit wait' }
    $q.Retire($b)
    if ($q.Wait(5) -ne 5 -or $q.PendingReleases -ne 1) { throw 'Early reclamation' }
    Assert-Rejected { $q.Read($d,0,4) }
    if ($q.Wait(6) -ne 6 -or $q.PendingReleases) { throw 'Late reclamation' }
    Assert-Data $d $inverted
    $null=$q.Poll()
    $null=$q.Wait(10)
    Assert-Data $c $inverted
    Assert-Data $a $left
    Assert-Data $f $right
    Assert-Data $e $right
    $q.Resize($a,$size)
    $q.Resize($d,$size)
    $q.Upload($d,0,$left)
    Assert-Order ($q.Copy($d,0,0,$a,0,0,$size)) 0
    $null=$q.Wait(11)
    Assert-Data $a $left
    foreach ($buffer in $a,$c,$d,$e,$f) { $q.Release($buffer) }
    if ($q.AllocatedBytes) { throw 'Allocation leak' }
    "$($q.Name) two queues passed fork, join, overwrite, lifetime and reset"
}
