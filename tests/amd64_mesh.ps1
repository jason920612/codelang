param([Parameter(Mandatory)][string]$Compiler,
    [ValidateSet('OpenGL','Vulkan','DirectX12','Metal')][string]$Backend='OpenGL',[int]$Device=0,
    [string[]]$MetalCommand)
$ErrorActionPreference='Stop'
$opts=@{Compiler=$Compiler;Backend=$Backend;Device=$Device;Graphics=$true}
if ($Backend -eq 'Metal') { $opts.MetalCommand=$MetalCommand }
& (Join-Path $PSScriptRoot '../tools/Buffers.ps1') @opts -Run {
    param($q)
    function Reject([scriptblock]$Action,[string]$Reason='GPU contract rejected') {
        try { $null=& $Action }
        catch {
            if (!$_.Exception.GetBaseException().Message.Contains($Reason)) { throw }
            return
        }
        throw "Unexpected success $Action"
    }
    function Assert-Color($frame,[int]$x,[int]$y,[int]$channel) {
        $image=$q.ReadFrame($frame)
        $offset=4*($frame.Width*$y+$x)
        if ($image.Length -ne 4*$frame.Width*$frame.Height -or $image[$offset+3] -ne 255) {
            throw "Invalid RGBA8 frame at width $($frame.Width)"
        }
        for ($i=0;$i -lt 3;$i++) {
            $bright=$image[$offset+$i] -gt 120
            if ($bright -ne ($i -eq $channel)) { throw "Incorrect pixel at $x,$y for channel $channel" }
        }
    }
    [single[]]$v=-1,-1,0,0,0,1,0,0, 1,-1,0,0,0,1,1,0, -1,1,0,0,0,1,0,1, 1,1,0,0,0,1,1,1
    $i=$q.GridIndices(2,2,$false)
    if (($i -join ',') -ne '0,1,3,0,3,2') { throw 'Grid winding' }
    Reject { $q.CreateMesh($v,[uint[]](0,4,1)) }
    Reject { $q.CreateMesh($v,[uint[]](0,1,2,3)) }
    Reject { $q.CreateMesh($v[0..30],$i) }
    Reject { $q.CreateFrame(0,64) }
    Reject { $q.CreateTexture(2,1,[byte[]](1,2,3,4)) } 'RGBA8'
    if ($q.AllocatedBytes) { throw 'Rejected creation allocated storage' }
    $m=$q.CreateMesh($v,$i)
    $t=$q.CreateTexture(1,1,[byte[]](255,255,255,255))
    $red=$q.Place($m,$t,0,0,0,1,1,0,0)
    $green=$q.Place($m,$t,0,0,0,1,0,1,0)
    $blue=$q.Place($m,$t,0,0,0,1,0,0,1)
    # A single in-flight batch straddles the 256-byte copy pitch.
    $a=$q.CreateFrame(64,64)
    $b=$q.CreateFrame(63,64)
    $c=$q.CreateFrame(65,64)
    Reject { $q.ReadFrame($a) }
    $one=$q.Draw($a,0,0,0,$red)
    $two=$q.Draw($b,0,0,0,$green)
    $three=$q.Draw($c,0,0,0,$blue)
    if ($one -ne 1 -or $two -ne 2 -or $three -ne 3 -or $q.Completed -ne 0) { throw 'Expected three in flight' }
    Reject { $q.ReadFrame($a) }
    Reject { $q.Draw($a,$one,0,0,$blue) }
    Reject { $q.EditIndices($m,0,$three,[uint[]](0)) }
    Reject { $q.EditVertices($m,0,$three,$v) }
    $null=$q.Wait($one)
    Assert-Color $a 42 22 0
    Reject { $q.Draw($a,0,0,0,$blue) }
    Reject { $q.EditVertices($m,0,$three,$v) }
    $null=$q.Wait($three)
    Assert-Color $b 32 32 1
    Assert-Color $c 32 32 2
    Reject { $q.EditIndices($m,0,$one,[uint[]](0)) }
    Reject { $q.EditIndices($m,0,$three,[uint[]](0,1,4294967295)) }
    Reject { $q.EditIndices($m,5,$three,[uint[]](0,1)) }
    Reject { $q.EditVertices($m,0,$three,[single[]](1,2,3)) }
    Reject { $q.EditVertices($m,1,$three,$v) }
    Reject { $q.EditVertices($m,0,$three,[single[]]([float]::NaN,0,0,0,0,1,0,0)) } 'Nonfinite'
    if ($m.LastUse -ne 3 -or $a.LastUse -ne 1 -or $q.Submitted -ne 3) { throw 'Rejected command published state' }
    # Collapse the lower-right triangle, leaving the upper-left one intact.
    $q.EditIndices($m,1,$three,[uint[]](0))
    $changed=$q.Draw($a,$one,0,0,$red)
    $null=$q.Wait($changed)
    Assert-Color $a 42 22 -1
    Assert-Color $a 22 42 0
    # Restore the topology, then move its upper-left corner across the diagonal.
    $q.EditIndices($m,1,$changed,[uint[]](1))
    $q.EditVertices($m,2,$changed,$v[8..15])
    $last=$q.Draw($a,$changed,0,0,$green)
    # The nearer red instance must occlude the green one drawn last.
    $near=$q.Place($m,$t,0,0,0.2,1,1,0,0)
    $depth=$q.Draw($b,$two,0,0,$near,$green)
    $edge=$q.Draw($c,$three,[Math]::PI/2,0,$red)
    if ($changed -ne 4 -or $last -ne 5 -or $depth -ne 6 -or $edge -ne 7 -or
        $q.Completed -ne $changed -or $m.LastUse -ne $edge -or $t.LastUse -ne $edge) {
        throw 'Unexpected mesh or texture sequence after edits'
    }
    $q.RetireMesh($m)
    $q.RetireTexture($t)
    if ($q.PendingReleases -ne 3) { throw 'Early retirement' }
    $null=$q.Wait($last)
    Reject { $q.Draw($a,$last,0,0,$red) } 'buffer'
    if ($q.PendingReleases -ne 3) { throw 'Mesh still needed for other frames' }
    Assert-Color $a 42 22 1
    Assert-Color $a 22 42 -1
    $null=$q.Wait($edge)
    Assert-Color $b 42 22 0
    Assert-Color $c 42 22 -1
    foreach ($frame in $a,$b,$c) { $q.RetireFrame($frame) }
    if ($q.PendingReleases -or $q.AllocatedBytes -or $q.Submitted -ne $edge -or $q.Completed -ne $edge) {
        throw 'Resource leak or unexpected final sequence'
    }
    "$($q.Name) dynamic mesh edits, three in-flight frames and retirement passed"
}
