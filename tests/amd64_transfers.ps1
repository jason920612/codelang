param([Parameter(Mandatory)][string]$Compiler,
    [ValidateSet('Replay','Vulkan','OpenGL','DirectX12','Metal')][string]$Backend='Replay',[int]$Device=0,
    [string[]]$MetalCommand,[switch]$Parallel)
$ErrorActionPreference='Stop'
& (Join-Path $PSScriptRoot '../tools/Buffers.ps1') -Compiler $Compiler -Backend $Backend -Device $Device -Parallel:$Parallel -MetalCommand $MetalCommand -Run {
    param($gpu)
    function Assert-Rejected([scriptblock]$Action,[string]$Reason='GPU contract rejected') {
        try { $null=& $Action }
        catch {
            if (!$_.Exception.GetBaseException().Message.Contains($Reason)) { throw }
            return
        }
        throw "Unexpected success $Action"
    }
    function Assert-Bytes($Buffer,[int]$Offset,[byte[]]$Expected) {
        if (($gpu.Read($Buffer,$Offset,$Expected.Length) -join ',') -cne ($Expected -join ',')) {
            throw "Incorrect readback at $Offset"
        }
    }
    Assert-Rejected { $gpu.Create(0,'Staging') }
    $a=$gpu.Create(16,'Staging')
    $b=$gpu.Create(16,'Vertex')
    $c=$gpu.Create(16,'Index')
    $d=$gpu.Create(16,'Uniform, Storage')
    $initial=$gpu.AllocatedBytes
    if ($initial -lt 64) { throw 'Missing allocation' }
    [byte[]]$data=1..16
    Assert-Rejected { $gpu.Upload($a,1,$data[0..3]) }
    Assert-Rejected { $gpu.Read($a,0,1) }
    $gpu.Upload($a,0,$data[0..7])
    Assert-Rejected { $gpu.Copy($a,0,0,$b,0,0,9) }
    $gpu.Upload($a,8,$data[8..15])
    Assert-Rejected { $gpu.Copy($a,0,0,$a,0,0,16) } 'distinct allocations'
    Assert-Rejected { $gpu.Copy($a,0,0,$b,1,0,16) }
    Assert-Rejected { $gpu.Copy($a,0,0,$b,0,1,16) }
    if ($a.LastUse -or $gpu.Submitted -or $b.Initialized) { throw 'Failed copy published state' }

    # Two independent readers. A synchronous host read can also use the
    # source, without advancing the public completion serial.
    if ($gpu.Copy($a,0,0,$b,0,0,16) -ne 1 -or $gpu.LastHazards) { throw 'First submission' }
    if ($gpu.Copy($a,4,0,$d,0,0,8) -ne 2 -or $gpu.LastHazards) { throw 'Concurrent reads' }
    Assert-Bytes $a 0 $data
    Assert-Rejected { $gpu.Upload($a,0,$data) }
    Assert-Rejected { $gpu.Resize($a,32) }
    Assert-Rejected { $gpu.Release($b) }
    Assert-Rejected { $gpu.Read($b,0,4) }
    Assert-Rejected { $gpu.Copy($b,0,0,$c,0,0,16) }
    if ($gpu.Copy($b,0,1,$c,0,0,16) -ne 3 -or $gpu.LastHazards -ne 1) { throw 'RAW' }
    Assert-Rejected { $gpu.Copy($d,0,2,$b,0,1,8) }
    if ($d.LastUse -ne 2 -or $b.LastUse -ne 3 -or $gpu.Submitted -ne 3) { throw 'Partial commit' }
    if ($gpu.Copy($d,0,2,$b,0,3,8) -ne 4 -or $gpu.LastHazards -ne 7) { throw 'RAW + WAR + WAW' }
    Assert-Rejected { $gpu.Copy($a,0,0,$b,0,3,8) }
    if ($gpu.Copy($a,0,0,$b,8,4,8) -ne 5 -or $gpu.LastHazards -ne 4) { throw 'WAW' }
    if ($gpu.Copy($b,0,5,$a,0,5,16) -ne 6 -or $gpu.LastHazards -ne 3) { throw 'RAW + WAR' }
    if ($gpu.Completed -ne 0) { throw 'Implicit wait' }
    $gpu.Retire($d)
    Assert-Rejected { $gpu.Release($d) } 'buffer'
    Assert-Rejected { $gpu.Wait(7) } 'serial'
    if ($gpu.Wait(3) -ne 3 -or $gpu.PendingReleases -ne 1 -or $gpu.AllocatedBytes -ne $initial) {
        throw 'Early reclamation'
    }
    Assert-Bytes $c 0 $data
    if ($gpu.Wait(4) -ne 4 -or $gpu.PendingReleases -ne 0 -or $gpu.AllocatedBytes -ge $initial) {
        throw 'Deferred release'
    }
    Assert-Rejected { $gpu.Read($a,0,1) }
    $null=$gpu.Poll()
    $null=$gpu.Wait(6)
    Assert-Bytes $a 0 ($data[4..11]+$data[0..7])
    $gpu.Resize($b,32)
    if ($b.Initialized -or $b.Capacity -ne 32 -or $b.LastUse -or $b.LastWrite) { throw 'Stale allocation' }
    Assert-Rejected { $gpu.Read($b,0,1) }
    $gpu.Upload($b,0,$data)
    $gpu.Upload($b,16,$data)
    Assert-Rejected { $gpu.Upload($b,17,$data) }
    Assert-Rejected { $gpu.Read($b,2147483647,1) }
    $serial=$gpu.Copy($b,15,0,$c,1,3,9)
    $null=$gpu.Wait($serial)
    Assert-Bytes $c 1 (@(16)+$data[0..7])
    foreach ($item in $a,$b,$c) { $gpu.Release($item) }
    Assert-Rejected { $gpu.Release($c) } 'buffer'
    if ($gpu.AllocatedBytes -ne 0) { throw 'Allocation leak' }
    if ($Backend -eq 'Metal') {
        # 65 extra bytes force a second loop iteration in the capped byte
        # kernel. Check both inactive tails, and the original source.
        $length=65535*64+65
        $src=$gpu.Create($length+7,'Staging')
        $dst=$gpu.Create($length+11,'Vertex')
        $inputBytes=[byte[]]::new($src.Capacity)
        $expected=[byte[]]::new($dst.Capacity)
        $random=[Random]::new(346)
        $random.NextBytes($inputBytes)
        $random.NextBytes($expected)
        $gpu.Upload($src,0,$inputBytes)
        $gpu.Upload($dst,0,$expected)
        $last=$gpu.Copy($src,3,0,$dst,5,0,$length)
        [Buffer]::BlockCopy($inputBytes,3,$expected,5,$length)
        $null=$gpu.Wait($last)
        if (![Linq.Enumerable]::SequenceEqual[byte]($expected,$gpu.Read($dst,0,$dst.Capacity)) -or
            ![Linq.Enumerable]::SequenceEqual[byte]($inputBytes,$gpu.Read($src,0,$src.Capacity))) {
            throw 'Metal strided copy changed unrelated bytes'
        }
        $gpu.Release($src)
        $gpu.Release($dst)
        "Metal unaligned $length-byte copy and guards passed"
    }
    # Closing a queue with work outstanding must drain it before cleanup.
    $x=$gpu.Create(4,'Storage')
    $y=$gpu.Create(4,'Storage')
    $gpu.Upload($x,0,$data[0..3])
    $null=$gpu.Copy($x,0,0,$y,0,0,4)
    $gpu.Retire($x)
    $gpu.Dispose()
    if ($gpu.AllocatedBytes -or $gpu.PendingReleases) { throw 'Drain' }
    "$($gpu.Name) passed transfer dependencies, six queued copies, resize, readback and retirement"
}
