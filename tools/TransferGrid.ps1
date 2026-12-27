# Transfer a 1024 x 1024 grid of XYZ/RGB float32 vertices and edit one vertex.
# No draw calls. Report wall time for host upload, two copies and readback.
param([Parameter(Mandatory)][string]$Compiler,
    [ValidateSet('Replay','Vulkan','OpenGL','DirectX12','Metal')][string]$Backend='Vulkan',[int]$Device=0,
    [string[]]$MetalCommand)
$ErrorActionPreference='Stop'
& (Join-Path $PSScriptRoot 'Buffers.ps1') -Compiler $Compiler -Backend $Backend -Device $Device -MetalCommand $MetalCommand -Run {
    param($gpu)
    $size=1024*1024*24
    $grid=[byte[]]::new($size)
    $row=[single[]]::new(1024*6)
    for ($x=0;$x -lt 1024;$x++) {
        $row[6*$x]=$x
        $row[6*$x+3]=$x/1023.0
        $row[6*$x+5]=1
    }
    # Prepare the X and color values once. Set the Y lane of each row.
    $positions=[int[]]::new(1024)
    for ($x=0;$x -lt 1024;$x++) { $positions[$x]=6*$x+1 }
    for ($y=0;$y -lt 1024;$y++) {
        foreach ($i in $positions) { $row[$i]=$y }
        [Buffer]::BlockCopy($row,0,$grid,$y*24576,24576)
    }
    $source=$gpu.Create($size,'Staging')
    $mesh=$gpu.Create($size,'Vertex')
    $target=$gpu.Create($size,'Staging')
    $samples=[double[]]::new(5)
    $clock=[Diagnostics.Stopwatch]::new()
    for ($i=-1;$i -lt 5;$i++) {
        $clock.Restart()
        $gpu.Upload($source,0,$grid)
        $ready=$gpu.Copy($source,0,0,$mesh,0,$mesh.LastUse,$size)
        $ticket=$gpu.Copy($mesh,0,$ready,$target,0,$target.LastUse,$size)
        $null=$gpu.Wait($ticket)
        $copy=$gpu.Read($target,0,$size)
        $clock.Stop()
        if ($i -ge 0) { $samples[$i]=$clock.Elapsed.TotalMilliseconds }
        if (![Linq.Enumerable]::SequenceEqual[byte]($grid,$copy)) { throw 'Grid mismatch' }
    }
    # Raise the center vertex by one unit, preserving every other byte.
    $z=(512*1024+512)*24+8
    $edit=[BitConverter]::GetBytes([single]1)
    $edit.CopyTo($grid,$z)
    $gpu.Upload($source,0,$edit)
    $ready=$gpu.Copy($source,0,0,$mesh,$z,$mesh.LastUse,4)
    $ticket=$gpu.Copy($mesh,0,$ready,$target,0,$target.LastUse,$size)
    $null=$gpu.Wait($ticket)
    if (![Linq.Enumerable]::SequenceEqual[byte]($grid,$gpu.Read($target,0,$size))) { throw 'Edit mismatch' }
    [Array]::Sort($samples)
    [pscustomobject]@{
        Device=$gpu.Name
        Vertices=1048576
        AllocationBytes=$gpu.AllocatedBytes
        BytesPerCopy=$size
        MedianRoundTripMs=[Math]::Round($samples[2],2)
        EditBytes=4
    }
}
