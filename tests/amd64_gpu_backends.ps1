# Compare one kernel and one mixed command sequence across selected APIs.
param([Parameter(Mandatory)][string]$Compiler,[int]$VulkanDevice=0,[int]$DirectXDevice,
    [string[]]$MetalCommand,[int]$MetalDevice=0)
$ErrorActionPreference='Stop'
$bridge=Join-Path $PSScriptRoot '../tools/Buffers.ps1'
$source=Join-Path $PSScriptRoot '../examples/compute.cl'
$results=@{}
$devices=[ordered]@{ Vulkan=$VulkanDevice; OpenGL=0 }
if ($PSBoundParameters.ContainsKey('DirectXDevice')) { $devices.DirectX12=$DirectXDevice }
if ($MetalCommand) { $devices.Metal=$MetalDevice }
foreach ($api in $devices.Keys) {
    $index=$devices[$api]
    $options=if ($api -eq 'Metal') { @{MetalCommand=$MetalCommand} } else { @{} }
    & $bridge -Compiler $Compiler -Source $source -Kernel swapRB -Backend $api -Device $index @options -Run {
        param($q)
        if (!$q.Name.Contains($api)) { throw "Expected $api, got $($q.Name)" }
        # Both allocations outlive the active 129-word prefix. The second
        # dispatch consumes shader output, a transfer patch and a host tail.
        $pixels=[byte[]]::new(520)
        [Random]::new(342).NextBytes($pixels)
        $expected=[byte[]]$pixels.Clone()
        $a=$q.Create(520,'Storage')
        $b=$q.Create(520,'Storage')
        $patch=$q.Create(4,'Staging')
        $q.Upload($a,0,$pixels)
        $q.Upload($b,0,[byte[]]::new(516))
        $q.Upload($b,516,[byte[]](1,2,3,4))
        $q.Upload($patch,0,[byte[]](5,6,7,8))
        $first=$q.Dispatch($a,0,$b,0,129)
        $second=$q.Copy($patch,0,0,$b,28,$first,4)
        if ($q.LastHazards -ne 4) { throw 'Missing compute-to-copy WAW' }
        $third=$q.Dispatch($b,$second,$a,$first,130)
        if ($q.LastHazards -ne 3 -or $q.Completed -ne 0) { throw 'Missing RAW/WAR or implicit wait' }
        $null=$q.Wait($third)
        ([byte[]](7,6,5,8)).CopyTo($expected,28)
        ([byte[]](3,2,1,4)).CopyTo($expected,516)
        $actual=$q.Read($a,0,520)
        if (![Linq.Enumerable]::SequenceEqual[byte]($expected,$actual)) { throw "$api partial update mismatch" }
        # Reuse an allocation after a GPU write and overwrite a single word.
        $q.Upload($a,0,[byte[]](9,10,11,12))
        $next=$q.Dispatch($a,$third,$b,$third,1)
        $null=$q.Wait($next)
        if (($q.Read($b,0,4) -join ',') -cne '11,10,9,12') { throw "$api reuse mismatch" }
        $results[$api]=$actual
        "$($q.Name) mixed readback passed"
    }
}
foreach ($key in $devices.Keys) {
    if (![Linq.Enumerable]::SequenceEqual[byte]($results.Vulkan,$results[$key])) { throw "Backend disagreement $key" }
}
"$($devices.Keys -join ', ') returned identical bytes"
