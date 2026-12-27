param([Parameter(Mandatory)][string]$Compiler,
    [ValidateSet('Replay','Vulkan','OpenGL','DirectX12','Metal')][string]$Backend='Replay',[int]$Device=0,
    [string[]]$MetalCommand,[switch]$Parallel)
$ErrorActionPreference='Stop'
$run=Join-Path $PSScriptRoot '../tools/Buffers.ps1'
$file=Join-Path $PSScriptRoot '../examples/compute.cl'
foreach ($fn in 'luminance','swapRB','invertWord','gridCell','chromaKey') {
    & $run -Compiler $Compiler -Backend $Backend -Device $Device -Parallel:$Parallel -MetalCommand $MetalCommand -Source $file -Kernel $fn -Run {
        param($q)
        function Assert-Rejected([scriptblock]$Action,[string]$Reason='GPU contract rejected') {
            try { $null=& $Action }
            catch {
                if (!$_.Exception.GetBaseException().Message.Contains($Reason)) { throw }
                return
            }
            throw "Unexpected success $Action"
        }
        function Assert-Equal([uint[]]$Words,[byte[]]$Actual) {
            $expected=[byte[]]::new(4*$Words.Length)
            [Buffer]::BlockCopy($Words,0,$expected,0,$expected.Length)
            if (![Linq.Enumerable]::SequenceEqual[byte]($expected,$Actual)) { throw "$fn readback mismatch" }
        }
        # Independent known answers keep replay meaningful without a GPU.
        [uint[]]$pixels=0,255,65280,16711680,4294967295,2147483648
        if ($fn -eq 'gridCell') { $pixels=[uint[]](0,65535,589861,16711680,4294967295,2147483648) }
        if ($fn -eq 'chromaKey') {
            # Below/at the cutoff, red and blue ties, maximum green, opaque red.
            $pixels=[uint[]](0x7f00,0x8000,0x8080,0x808000,4278255360,4278190335)
        }
        $known=switch ($fn) {
            luminance { '0,76,149,28,255,0' }
            swapRB { '0,16711680,65280,255,4294967295,2147483648' }
            invertWord { '4294967295,4294967040,4294902015,4278255615,0,2147483647' }
            gridCell { '0,4294901760,196615,0,65535,0' }
            chromaKey { '32512,0,32896,8421376,0,4278190335' }
        }
        if (($q.Reference($pixels) -join ',') -cne $known) { throw "$fn wrong CPU result" }
        $random=[Random]::new(341)
        $total=0
        foreach ($n in 1,63,64,65,1048579) {
            $bytes=4*$n
            $inputBytes=[byte[]]::new($bytes)
            $random.NextBytes($inputBytes)
            [Buffer]::BlockCopy($pixels,0,$inputBytes,0,[Math]::Min($bytes,24))
            [uint[]]$words=[uint[]]::new($n)
            [Buffer]::BlockCopy($inputBytes,0,$words,0,$bytes)
            $expected=$q.Reference($words)
            $again=$q.Reference($expected)
            $source=$q.Create($bytes,'Staging')
            $a=$q.Create($bytes,'Storage')
            $b=$q.Create($bytes+256,'Storage, Vertex')
            $out=$q.Create($bytes,'Staging')
            $q.Upload($source,0,$inputBytes)
            $sentinel=[byte[]]::new($bytes+256)
            $random.NextBytes($sentinel)
            $q.Upload($b,0,$sentinel)
            $first=$q.Copy($source,0,0,$a,0,0,$bytes)
            if ($n -eq 65) {
                Assert-Rejected { $q.Dispatch($a,$first,$b,0,0) }
                Assert-Rejected { $q.Dispatch($a,$first,$b,0,4194241) }
                Assert-Rejected { $q.Dispatch($a,$first,$b,0,66) }
                Assert-Rejected { $q.Dispatch($a,0,$b,0,$n) }
                Assert-Rejected { $q.Dispatch($a,$first,$b,1,$n) }
                Assert-Rejected { $q.Dispatch($source,0,$b,0,$n) }
                Assert-Rejected { $q.Dispatch($a,$first,$out,0,$n) }
                Assert-Rejected { $q.Dispatch($a,$first,$a,$first,$n) } 'distinct allocations'
                if ($q.Submitted -ne $first -or $a.LastUse -ne $first -or $b.LastUse) { throw 'Partial commit' }
            }
            $second=$q.Dispatch($a,$first,$b,0,$n)
            if ($q.LastHazards -ne 1) { throw 'Missing transfer-to-compute RAW' }
            Assert-Rejected { $q.Read($b,0,4) }
            Assert-Rejected { $q.Dispatch($b,$second,$a,$first,$n) }
            $third=$q.Dispatch($b,$second,$a,$second,$n)
            if ($q.LastHazards -ne 7) { throw 'Missing compute RAW/WAR/WAW' }
            $fourth=$q.Copy($a,0,$third,$out,0,0,$bytes)
            if ($q.LastHazards -ne 1 -or $q.Completed -ne $first-1) { throw 'Compute to transfer or implicit wait' }
            $q.Retire($source)
            $q.Retire($a)
            $null=$q.Wait($fourth)
            Assert-Equal $expected ($q.Read($b,0,$bytes))
            Assert-Equal $again ($q.Read($out,0,$bytes))
            if (![Linq.Enumerable]::SequenceEqual[byte]([byte[]]$sentinel[$bytes..($bytes+255)],$q.Read($b,$bytes,256))) {
                throw 'Partial group overwrote the tail'
            }
            $q.Release($b)
            $q.Release($out)
            if ($q.AllocatedBytes -or $q.PendingReleases) { throw 'Unreleased allocations' }
            $total+=2*$n
        }
        "$($q.Name) $fn checked=$total maxUnsignedError=0"
        if (($Parallel -or $Backend -in 'DirectX12','Metal') -and $fn -eq 'invertWord') {
            # Swap storage buffers on a long run with no host access between
            # dispatches. Non-word tails differ, so byte and word counts matter.
            $a=$q.Create(261,'Storage')
            $b=$q.Create(263,'Storage')
            [byte[]]$original=[byte[]]::new(261)
            $random.NextBytes($original)
            $q.Upload($a,0,$original)
            $inverse=[byte[]]::new(263)
            $random.NextBytes($inverse)
            $q.Upload($b,0,$inverse)
            for ($i=0;$i -lt 260;$i++) { $inverse[$i]=255-$original[$i] }
            $before=$q.Completed
            $from=$a
            $to=$b
            for ($i=0;$i -lt 65;$i++) {
                $last=$q.Dispatch($from,$from.LastWrite,$to,$to.LastUse,65)
                $from,$to=$to,$from
            }
            if ($q.Completed -ne $before -or $last -ne $before+65) { throw 'Fence sequence' }
            $null=$q.Wait($last)
            if (![Linq.Enumerable]::SequenceEqual[byte]($original,$q.Read($a,0,261)) -or
                ![Linq.Enumerable]::SequenceEqual[byte]($inverse,$q.Read($b,0,263))) { throw 'Odd tail mismatch' }
            $q.Release($a)
            $q.Release($b)
            "$Backend passed 65 queued dispatches with unequal byte tails"
        }
    }
}
