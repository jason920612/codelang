# A procedural ceramic still life. The same mesh, camera and frame API
# drives the optional million-vertex benchmark and the exported image.
param([Parameter(Mandatory)][string]$Compiler,
    [ValidateSet('OpenGL','Vulkan','DirectX12','Metal')][string]$Backend='OpenGL',[int]$Device=0,
    [switch]$Million,[ValidateRange(1,10000)][int]$Frames=18,
    [ValidateRange(1,4096)][int]$Width=960,[ValidateRange(1,4096)][int]$Height=640,
    [double]$Yaw=0.08,[double]$Pitch=0.21,[string]$Png,[ref]$Readback,[string[]]$MetalCommand)
$ErrorActionPreference='Stop'
if ($Png) {
    $path=$ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Png)
    if (Test-Path -LiteralPath $path) { throw 'Output already exists' }
    if (-not ('CodelangFramePng' -as [type])) { Add-Type -Path (Join-Path $PSScriptRoot 'FramePng.cs') }
}
function New-Glaze([int]$Style) {
    $pixels=[byte[]]::new(128*128*4)
    $noise=[Random]::new(343)
    for ($y=0;$y -lt 128;$y++) {
        for ($x=0;$x -lt 128;$x++) {
            $k=4*($y*128+$x)
            $diamond=[Math]::Abs(($x%16)-8)+[Math]::Abs(($y%16)-8)
            $color=switch ($Style) {
                0 {
                    if ($y -gt 94) { 32,56,73 }
                    elseif ($y -in 16,18,62,64,85,86,93) { 253,186,93 }
                    elseif ($y -gt 18 -and $y -lt 62 -and ($diamond -eq 6 -or $diamond -eq 7)) { 175,220,196 }
                    elseif ($y -gt 18 -and $y -lt 62 -and $diamond -le 2) { 244,182,90 }
                    else { 25,125,134 }
                }
                1 {
                    if ($y -gt 90) { 87,42,40 }
                    elseif ($y -in 49,50,54,55,77,78,79) { 254,222,160 }
                    elseif ($y -lt 45 -and ($x%4) -eq 0) { 168,58,37 }
                    else { 230,99,55 }
                }
                2 {
                    if ($y -gt 40 -and $y -lt 46) { 220,146,48 }
                    elseif (($y -lt 32 -and ($x%8) -lt 3) -or ($y -gt 57 -and $y -lt 61)) { 38,77,140 }
                    else { 252,235,200 }
                }
            }
            $grain=$noise.Next(-7,6)
            for ($c=0;$c -lt 3;$c++) { $pixels[$k+$c]=[Math]::Clamp($color[$c]+$grain,0,255) }
            $pixels[$k+3]=200
        }
    }
    return ,$pixels
}
# Bake a contact shade into the display bases. On their flat upper
# segment v runs from 0.8 at the edge to 1 at the axis.
function New-Stone([double]$Radius) {
    $data=[byte[]]::new(256*4)
    for ($i=0;$i -lt 256;$i++) {
        $radial=(1-($i+0.5)/256.0)*5.0
        $shade=1.0
        if ($radial -le 1) {
            $x=[Math]::Clamp(($radial-$Radius)/0.35,0.0,1.0)
            $shade=0.30+0.70*$x*$x*(3-2*$x)
        } elseif ($i -lt 85) { $shade=0.55 }
        for ($c=0;$c -lt 3;$c++) { $data[$i*4+$c]=[byte](252*$shade) }
        $data[$i*4+3]=10
    }
    return ,$data
}
& (Join-Path $PSScriptRoot 'Buffers.ps1') -Graphics -Backend $Backend -Device $Device -Compiler $Compiler -MetalCommand $MetalCommand -Run {
    param($q)
    # Profile points are radius and height. Each pair of control and end
    # points continues a quadratic segment from the previous endpoint.
    [double[]]$vase=0,0, 0.2,0,0.44,0, 0.74,0.4,0.73,1.12, 0.72,1.72,0.38,2.01,
        0.24,2.13,0.24,2.38, 0.24,2.61,0.31,2.72, 0.33,2.78,0.24,2.78,
        0.17,2.75,0.18,2.45, 0.22,2.1,0,2.1
    [double[]]$jar=0,0, 0.2,0,0.50,0, 0.80,0.32,0.80,0.90, 0.80,1.32,0.48,1.56,
        0.35,1.65,0.40,1.80, 0.45,1.88,0.38,1.90, 0.29,1.91,0.29,1.77,
        0.29,1.5,0.43,1.38, 0.34,1.18,0,1.18
    [double[]]$bowl=0,0, 0.2,0,0.44,0, 0.84,0.32,1.0,0.87, 1.03,0.98,0.96,1.0,
        0.91,1.02,0.89,0.94, 0.72,0.23,0.38,0.16, 0.25,0.12,0,0.12
    [double[]]$plinth=0,0, 0.6,0,0.96,0, 1,0,1,0.045, 1,0.1,1,0.15,
        1,0.18,0.965,0.18, 0.51,0.18,0,0.18
    $glaze=$q.CreateTexture(128,128,(New-Glaze 0))
    $clay=$q.CreateTexture(128,128,(New-Glaze 1))
    $china=$q.CreateTexture(128,128,(New-Glaze 2))
    $stone=$q.CreateTexture(1,1,[byte[]](255,255,255,12))
    $shadow=$q.CreateTexture(1,256,(New-Stone 0.50))
    $shadowSmall=$q.CreateTexture(1,256,(New-Stone 0.44))
    $segments=if ($Million) { 1023 } else { 128 }
    $steps=if ($Million) { 128 } else { 12 }
    $clock=[Diagnostics.Stopwatch]::StartNew()
    $main=$q.Revolve($vase,$segments,$steps)
    $left=$q.Revolve($jar,96,10)
    $right=$q.Revolve($bowl,96,10)
    $stand=$q.Revolve($plinth,128,4)
    $clock.Stop()
    $prepare=$clock.Elapsed.TotalMilliseconds
    $vertices=0
    $upload=0.0
    $triangles=0
    foreach ($m in $main,$left,$right,$stand) {
        $vertices+=$m.VertexCount
        $upload+=$m.UploadMilliseconds
        $triangles+=$m.IndexCount/3
    }
    $objects=@(
        $q.Place($stand,$stone,0,-1.91,0,3.15,0.22,0.29,0.40)
        $q.Place($stand,$shadow,0,-1.343,-0.27,0.82,0.66,0.70,0.76)
        $q.Place($stand,$shadow,-1.51,-1.343,0.32,0.79,0.68,0.66,0.60)
        $q.Place($stand,$shadowSmall,1.46,-1.343,0.58,0.82,0.52,0.60,0.67)
        $q.Place($main,$glaze,0,-1.196,-0.27,1,1,1,1)
        $q.Place($left,$clay,-1.51,-1.201,0.32,0.9,1,1,1)
        $q.Place($right,$china,1.46,-1.196,0.58,0.85,1,1,1)
    )
    $targets=@(for ($i=0;$i -lt 3;$i++) { $q.CreateFrame($Width,$Height) })
    foreach ($target in $targets) { $ticket=$q.Draw($target,0,$Yaw,$Pitch,$objects) }
    $null=$q.Wait($ticket)
    $clock.Restart()
    for ($i=0;$i -lt $Frames;$i++) {
        $target=$targets[$i%3]
        if ($target.LastUse -gt $q.Completed -and $target.LastUse -gt $q.Poll()) { $null=$q.Wait($target.LastUse) }
        $angle=$Yaw+0.15*[Math]::Sin(2*[Math]::PI*($i+1)/$Frames)
        $ticket=$q.Draw($target,$target.LastUse,$angle,$Pitch,$objects)
    }
    $null=$q.Wait($ticket)
    $clock.Stop()
    $rate=$Frames/$clock.Elapsed.TotalSeconds
    $clock.Restart()
    $pixels=$q.ReadFrame($target)
    $clock.Stop()
    $process=[Diagnostics.Process]::GetCurrentProcess()
    try { $peak=$process.PeakWorkingSet64 } finally { $process.Dispose() }
    if ($Readback) { $Readback.Value=$pixels }
    if ($Png) { [CodelangFramePng]::Save($path,$Width,$Height,$pixels) }
    [pscustomobject]@{
        Backend=$Backend
        Device=$q.Name
        Width=$Width
        Height=$Height
        Objects=$objects.Length
        UniqueVertices=$vertices
        TrianglesPerFrame=$triangles+3*$stand.IndexCount/3
        SubmittedFrames=$Frames
        FrameSlots=3
        FramesPerSecond=[Math]::Round($rate,2)
        ResourceBytes=$q.AllocatedBytes
        ProcessPeakBytes=$peak
        MeshBytes=$vertices*32+$triangles*12
        GenerateAndUploadMs=[Math]::Round($prepare,2)
        UploadCallsMs=[Math]::Round($upload,2)
        ReadbackMs=[Math]::Round($clock.Elapsed.TotalMilliseconds,2)
    }
}
