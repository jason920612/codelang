# Compare the complete offscreen scene on two independent graphics paths.
# No screenshots, shader files or reference images are needed for the comparison.
param([Parameter(Mandatory)][string]$Compiler,
    [Alias('VulkanDevice')][int]$Device=0,
    [ValidateSet('Vulkan','DirectX12','Metal')][string]$Backend='Vulkan',
    [string[]]$MetalCommand)
$ErrorActionPreference='Stop'
$run=Join-Path $PSScriptRoot '../tools/Buffers.ps1'
$scene=Join-Path $PSScriptRoot '../tools/Scene.ps1'
$target=@{Backend=$Backend;Device=$Device}
if ($Backend -eq 'Metal') { $target.MetalCommand=$MetalCommand }
$options=$target+@{Compiler=$Compiler;Graphics=$true}
function Reject([scriptblock]$Action,[string]$Reason) {
    try { & $Action }
    catch {
        if (!$_.Exception.GetBaseException().Message.Contains($Reason)) { throw }
        return
    }
    throw "Expected rejection for $Reason"
}
Reject { & $run @options -Parallel -Run { throw 'Unexpected queue' } } 'requires one queue'
Reject { & $run @options -Source ignored -Kernel ignored -Run { throw 'Unexpected kernel' } } 'no compute kernel'
& $run @options -PreferParallel -Run {
    param($q)
    if ($q.QueueCount -ne 1 -or !$q.QueueFallback) { throw 'Missing graphics fallback' }
    # Interleave transfers with a render, then wait on just the first ticket.
    $t=$q.CreateTexture(1,1,[byte[]](255,220,20,255))
    $m=$q.CreateMesh([single[]]::new(24),[uint[]](0,1,2))
    $model=$q.Place($m,$t,0,0,0,1,1,1,1)
    $frame=$q.CreateFrame(19,31)
    $src=$q.Create(4,'Staging')
    $dst=$q.Create(4,'Staging')
    $q.Upload($src,0,[byte[]](1,2,3,4))
    $copy=$q.Copy($src,0,0,$dst,0,0,4)
    $draw=$q.Draw($frame,0,0,0,$model)
    $again=$q.Copy($dst,0,$copy,$src,0,$copy,4)
    if ($copy -ne 1 -or $draw -ne 2 -or $again -ne 3 -or $q.Submitted -ne 3 -or
        $frame.LastUse -ne $draw -or $m.LastUse -ne $draw -or $t.LastUse -ne $draw -or
        $q.Wait($copy) -ne 1) { throw 'Incorrect queue order' }
    Reject { $q.ReadFrame($frame) } 'GPU contract rejected'
    $null=$q.Wait($draw)
    $color=$q.ReadFrame($frame)
    if ($color.Length -ne 19*31*4 -or $color[3] -ne 255 -or $q.Completed -ne $draw) { throw 'Incorrect frame read' }
    if ($q.Wait($again) -ne 3 -or ($q.Read($src,0,4) -join ',') -ne '1,2,3,4') { throw 'Lost transfer' }
    $q.RetireFrame($frame)
    $q.RetireMesh($m)
    $q.RetireTexture($t)
    $q.Release($src)
    $q.Release($dst)
    if ($q.AllocatedBytes -or $q.PendingReleases -or $q.Submitted -ne 3 -or $q.Completed -ne 3) {
        throw 'Readback or retirement changed the queue state'
    }
}
# The optional SDK validator sees the exact words consumed by the driver.
if ($Backend -eq 'Vulkan') {
    $cli=(Resolve-Path -LiteralPath $Compiler).ProviderPath
    $root=(Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '../stdlib')).ProviderPath
    $shaders=[CodelangGpuBuild]::Prepare($cli,$root,'','','spirv-compute',@(),$false,$true)
    if (!$shaders.MeshHit -or $shaders.Compiled) { throw 'Lost mesh programs after graphics queue disposal' }
    $validator=Get-Command spirv-val -CommandType Application -ErrorAction SilentlyContinue
}
if ($Backend -eq 'Vulkan' -and $validator) {
    foreach ($stage in 'vertex','fragment') {
        $bytes=$shaders.Bytes($stage)
        $info=[Diagnostics.ProcessStartInfo]::new($validator.Source,'--target-env vulkan1.0 -')
        $info.UseShellExecute=$false
        $info.RedirectStandardInput=$true
        $info.CreateNoWindow=$true
        $child=[Diagnostics.Process]::Start($info)
        try {
            $child.StandardInput.BaseStream.Write($bytes)
            $child.StandardInput.Close()
            $child.WaitForExit()
            if ($child.ExitCode) { throw "Invalid $stage module" }
        } finally { $child.Dispose() }
        "$stage SPIR-V validated, $($bytes.Length) bytes"
    }
}
$size=320*224
foreach ($angle in 0.08,-0.59) {
    $settings=@{Compiler=$Compiler;Width=320;Height=224;Frames=3;Yaw=$angle;Pitch=0.23}
    $gl=$image=$null
    $first=& $scene @settings -Backend OpenGL -Readback ([ref]$gl)
    $second=& $scene @settings @target -Readback ([ref]$image)
    if ($gl.Length -ne 4*$size -or $image.Length -ne $gl.Length -or $first.Objects -ne 7 -or $second.Objects -ne 7) {
        throw 'Incomplete scene'
    }
    $total=$outliers=$lit=0
    for ($i=0;$i -lt $gl.Length;$i+=4) {
        if ($gl[$i+3] -ne 255 -or $image[$i+3] -ne 255) { throw "Invalid alpha at $i" }
        if ($image[$i] -gt 75) { $lit++ }
        $delta=0
        for ($c=0;$c -lt 3;$c++) {
            $d=[Math]::Abs([int]$gl[$i+$c]-[int]$image[$i+$c])
            $total+=$d
            if ($d -gt $delta) { $delta=$d }
        }
        if ($delta -gt 24) { $outliers++ }
    }
    # Permit minor interpolation/coverage differences at triangle edges.
    $mean=$total/($size*3)
    if ($lit -lt $size/12 -or $mean -gt 2 -or $outliers -gt $size/50) {
        throw "Scene mismatch at yaw $angle, lit=$lit mean=$mean outliers=$outliers"
    }
    "OpenGL/$Backend yaw=$angle lit=$lit meanAbsoluteChannelError=$([Math]::Round($mean,5)) outliers=$outliers/$size"
}
