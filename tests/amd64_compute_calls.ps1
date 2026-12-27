param([Parameter(Mandatory)][string]$Compiler,
    [ValidateSet('Replay','Vulkan','OpenGL','DirectX12','Metal')][string]$Backend='Replay',[int]$Device=0,
    [string[]]$MetalCommand)
$ErrorActionPreference='Stop'
$run=Join-Path $PSScriptRoot '../tools/Buffers.ps1'
$file=Join-Path $PSScriptRoot '../examples/compute_calls.cl'
& $run -Compiler $Compiler -Backend $Backend -Device $Device -MetalCommand $MetalCommand -Source $file -Kernel toneMap -Run {
    param($q)
    # Primary colors, either side of a rounding boundary, mixed RGB and alpha.
    [uint[]]$pixels=255,65280,16711680,127,128,0x7f804020,0,2147483648,4294967295
    [uint[]]$known=0x4d4d4d,0x959595,0x1d1d1d,0x262626,0x272727,0x7f3e3e3e,0,2147483648,4294967295
    if (![Linq.Enumerable]::SequenceEqual[uint]($known,$q.Reference($pixels))) { throw 'toneMap CPU result mismatch' }
    $random=[Random]::new(371)
    $total=0
    foreach ($n in 1,63,64,65,257) {
        $bytes=4*$n
        # Give both buffers an extra group so an unguarded lane can write a visible result.
        $inputBytes=[byte[]]::new($bytes+256)
        $random.NextBytes($inputBytes)
        [Buffer]::BlockCopy($pixels,0,$inputBytes,0,[Math]::Min($bytes,4*$pixels.Length))
        $words=[uint[]]::new($n)
        [Buffer]::BlockCopy($inputBytes,0,$words,0,$bytes)
        $sentinel=[byte[]]::new($bytes+256)
        $random.NextBytes($sentinel)
        $expected=$sentinel.Clone()
        [Buffer]::BlockCopy($q.Reference($words),0,$expected,0,$bytes)
        $a=$q.Create($inputBytes.Length,'Storage')
        $b=$q.Create($sentinel.Length,'Storage')
        $q.Upload($a,0,$inputBytes)
        $q.Upload($b,0,$sentinel)
        $ticket=$q.Dispatch($a,0,$b,0,$n)
        $null=$q.Wait($ticket)
        if (![Linq.Enumerable]::SequenceEqual[byte]($expected,$q.Read($b,0,$expected.Length))) {
            throw "toneMap result or untouched tail mismatch at $n lanes"
        }
        $q.Release($a)
        $q.Release($b)
        if ($q.AllocatedBytes -or $q.PendingReleases) { throw 'Unreleased allocations' }
        $total+=$n
    }
    "$($q.Name) toneMap checked=$total maxUnsignedError=0"
}
