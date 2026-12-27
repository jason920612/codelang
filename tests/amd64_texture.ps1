# Constant UVs make the expected texel independent of the viewport.
param([Parameter(Mandatory)][string]$Compiler,
    [ValidateSet('OpenGL','Vulkan','DirectX12','Metal')][string]$Backend='OpenGL',[int]$Device=0,
    [string[]]$MetalCommand)
$ErrorActionPreference='Stop'
$run=Join-Path $PSScriptRoot '../tools/Buffers.ps1'
$opts=@{Compiler=$Compiler;Backend=$Backend;Device=$Device;Graphics=$true}
if ($Backend -eq 'Metal') { $opts.MetalCommand=$MetalCommand }
function Reject([scriptblock]$Action,[string]$Reason='GPU contract rejected') {
    try { $null=& $Action }
    catch {
        if (!$_.Exception.GetBaseException().Message.Contains($Reason)) { throw }
        return
    }
    throw "Unexpected success $Action"
}
# 152 bytes of geometry, 64 bytes of texels and two 32x32 color/depth pairs.
$old=& $run @opts -BufferBudgetBytes 16600 -Run {
    param($q)
    function Check-Pixels([byte[]]$expected) {
        $actual=$q.ReadTexture($t,$t.LastUse)
        if ($actual.Length -ne $expected.Length) { throw "Incorrect texture size at width $($t.Width)" }
        for ($i=0;$i -lt $actual.Length;$i++) {
            if ($actual[$i] -ne $expected[$i]) { throw "Changed texture byte $i at width $($t.Width)" }
        }
    }
    function Center($frame,[int]$channel) {
        $image=$q.ReadFrame($frame)
        if ($image.Length -ne 4096) { throw 'Depth exposed to readback' }
        $k=4*(32*16+16)
        if ($channel -ge 0) {
            for ($i=0;$i -lt 3;$i++) {
                if (($image[$k+$i] -gt 120) -ne ($i -eq $channel)) { throw "Wrong sampled color for channel $channel" }
            }
        }
        $image[$k..($k+2)] -join ','
    }
    [single[]]$v=-1,-1,0,0,0,1,1.29,-0.71, 1,-1,0,0,0,1,1.29,-0.71,
                 -1,1,0,0,0,1,1.29,-0.71, 1,1,0,0,0,1,1.29,-0.71
    $m=$q.CreateMesh($v,$q.GridIndices(2,2,$false))
    [byte[]]$red=@(255,0,0,0)*16
    $t=$q.CreateTexture(4,4,$red)
    if ($t.Width -ne 4 -or $t.Height -ne 4) { throw 'Incorrect dimensions' }
    $a=$q.CreateFrame(32,32)
    $extra=$q.Create(1,'Staging')
    Reject { $q.CreateFrame(32,32) } 'budget exceeded'
    if ($q.CapacityBytes -ne 8409 -or $q.PeakCapacityBytes -ne 8409) { throw 'Depth budget or rejection' }
    $q.Release($extra)
    $b=$q.CreateFrame(32,32)
    Reject { $q.CreateTexture(1,1,[byte[]](1,2,3,4)) } 'budget exceeded'
    $repeat=$q.CreateSampler('Nearest','Repeat','Repeat')
    $clamp=$q.CreateSampler('Nearest','Clamp','Repeat')
    $mirror=$q.CreateSampler('Nearest','Repeat','Mirror')
    $linear=$q.CreateSampler('Linear','Repeat','Repeat')
    if (![object]::ReferenceEquals($repeat,$q.CreateSampler('Nearest','Repeat','Repeat'))) { throw 'Sampler reuse' }
    $default=$q.Place($m,$t,0,0,0,1,1,1,1)
    $models=foreach ($s in $repeat,$clamp,$mirror,$linear) { $q.Place($m,$t,$s,0,0,0,1,1,1,1) }
    $one=$q.Draw($a,0,0,0,$models[0])
    $two=$q.Draw($b,0,0,0,$models[1])
    [byte[]]$patch=0,255,0,0,0,0,255,0,0,0,255,0,0,255,0,0
    Reject { $q.EditTexture($t,1,1,2,2,$two,$patch) }
    Reject { $q.ReadTexture($t,$two) }
    $null=$q.Wait($one)
    $null=Center $a 0
    Reject { $q.EditTexture($t,1,1,2,2,$two,$patch) }
    $null=$q.Wait($two)
    Reject { $q.EditTexture($t,1,1,2,2,$one,$patch) }
    Reject { $q.ReadTexture($t,$one) }
    Reject { $q.EditTexture($t,-1,0,2,2,$two,$patch) }
    Reject { $q.EditTexture($t,3,0,2,2,$two,$patch) }
    Reject { $q.EditTexture($t,0,3,2,2,$two,$patch) }
    Reject { $q.EditTexture($t,1,1,2,2,$two,$patch[0..14]) }
    Reject { $q.EditTexture($t,1,1,2,2,$two,$red) }
    Check-Pixels $red
    $q.EditTexture($t,1,1,2,2,$two,$patch)
    $expected=$red.Clone()
    [Array]::Copy($patch,0,$expected,20,8)
    [Array]::Copy($patch,8,$expected,36,8)
    Check-Pixels $expected
    if ($q.Submitted -ne $two -or $t.LastUse -ne $two -or $q.PeakCapacityBytes -ne 16600) { throw 'Unexpected patch state' }
    # Repeated UV selects (1,1), clamped U selects (3,1), mirrored V selects (1,2).
    $three=$q.Draw($a,$one,0,0,$models[0])
    $four=$q.Draw($b,$two,0,0,$models[1])
    $null=$q.Wait($four)
    $nearest=Center $a 1
    $null=Center $b 0
    $five=$q.Draw($a,$three,0,0,$models[2])
    $six=$q.Draw($b,$four,0,0,$default)
    $null=$q.Wait($six)
    $null=Center $a 2
    $baseline=Center $b -1
    $seven=$q.Draw($a,$five,0,0,$models[3])
    $null=$q.Wait($seven)
    if ((Center $a -1) -ne $baseline -or $baseline -eq $nearest) { throw 'Default linear sampler was not restored' }
    $q.EditTexture($t,0,0,4,4,$seven,$red)
    Check-Pixels $red
    $last=$q.Draw($a,$seven,0,0,$models[0])
    $q.RetireTexture($t)
    $q.RetireFrame($a)
    Reject { $q.ReadTexture($t,$last) } 'buffer'
    Reject { $q.EditTexture($t,1,1,2,2,$last,$patch) } 'buffer'
    if ($q.PendingReleases -ne 2 -or $q.RemainingBufferBytes -ne 0) { throw 'Early budget release' }
    $null=$q.Wait($last)
    if ($q.CapacityBytes -ne 8344 -or $q.PendingReleases) { throw 'Deferred capacity leak' }
    $q.RetireFrame($b)
    $q.RetireMesh($m)
    if ($q.CapacityBytes -or $q.AllocatedBytes) { throw 'Image leak' }
    # RGBA8 rows occupy 252, 256 and 260 bytes. Patch the last three
    # texels in two interior rows, including both sides of byte 256 at 65.
    foreach ($width in 63,64,65) {
        $stride=4*$width
        $original=[byte[]]::new(4*$stride)
        [Random]::new($width).NextBytes($original)
        $t=$q.CreateTexture($width,4,$original)
        Check-Pixels $original
        $expected=$original.Clone()
        $saved=[byte[]]::new(24)
        $patch=[byte[]]::new(24)
        for ($row=0;$row -lt 2;$row++) {
            $offset=($row+2)*$stride-12
            [Array]::Copy($original,$offset,$saved,12*$row,12)
            for ($k=0;$k -lt 12;$k++) { $patch[12*$row+$k]=255-$original[$offset+$k] }
            [Array]::Copy($patch,12*$row,$expected,$offset,12)
        }
        $q.EditTexture($t,$width-3,1,3,2,0,$patch)
        Check-Pixels $expected
        $q.EditTexture($t,$width-3,1,3,2,0,$saved)
        Check-Pixels $original
        if ($t.LastUse -or $q.Submitted -ne $last -or $q.Completed -ne $last) {
            throw "Texture transfer changed the main queue at width $width"
        }
        $q.RetireTexture($t)
        if ($q.PendingReleases -or $q.CapacityBytes -or $q.AllocatedBytes) { throw "Texture leak at width $width" }
    }
    $repeat
}
& $run @opts -Run {
    param($q)
    # The outside instances share a view, but not a sampler. Reorder
    # their bindings on a second frame while the first is still pending.
    $t=$q.CreateTexture(2,1,[byte[]](255,0,0,0,0,0,255,0))
    $green=$q.CreateTexture(1,1,[byte[]](0,255,0,0))
    [single[]]$v=-1,-1,0,0,0,1,1.29,0, 1,-1,0,0,0,1,1.29,0,
                 -1,1,0,0,0,1,1.29,0, 1,1,0,0,0,1,1.29,0
    $m=$q.CreateMesh($v,$q.GridIndices(2,2,$false))
    $repeat=$q.CreateSampler('Nearest','Repeat','Repeat')
    $clamp=$q.CreateSampler('Nearest','Clamp','Repeat')
    Reject { $q.Place($m,$t,$old,0,0,0,1,1,1,1) } 'Foreign sampler'
    $a=$q.CreateFrame(96,48)
    $b=$q.CreateFrame(96,48)
    $left=$q.Place($m,$t,$repeat,-1.3,0,0,0.6,1,1,1)
    $middle=$q.Place($m,$green,0,0,0,0.6,1,1,1)
    $right=$q.Place($m,$t,$clamp,1.3,0,0,0.6,1,1,1)
    $one=$q.Draw($a,0,0,0,$left,$middle,$right)
    $two=$q.Draw($b,0,0,0,$middle,$right,$left)
    $null=$q.Wait($two)
    foreach ($frame in $a,$b) {
        $pixels=$q.ReadFrame($frame)
        for ($i=0;$i -lt 3;$i++) {
            $k=4*(96*24+34+14*$i)
            for ($j=0;$j -lt 3;$j++) {
                if (($pixels[$k+$j] -gt 120) -ne ($i -eq $j)) { throw "Wrong view or sampler at $i" }
            }
        }
    }
    "$($q.Name) RGBA8 patches, immutable samplers, ordering and image budget passed"
}
