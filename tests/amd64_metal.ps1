# Build a portable Metal validation bundle on an AMD64 host. No Apple SDK.
param([Parameter(Mandatory)][string]$Compiler,[Parameter(Mandatory)][string]$Output)
$ErrorActionPreference='Stop'
$root=Split-Path -Parent $PSScriptRoot
$folder=(New-Item -ItemType Directory -Path $Output).FullName
$snapshot=Join-Path $folder 'compute.cl'
Copy-Item -LiteralPath "$root/examples/compute.cl" -Destination $snapshot
$plan=Join-Path $folder $(if ($IsWindows) { 'groups.exe' } else { 'groups' })
& $Compiler build "$root/stdlib/gpu.clproj" gpuPair --strict --separate -o $plan
if ($LASTEXITCODE) { throw 'gpuPair verification failed' }
try {
    $sizes=1,63,64,65,1048579
    $groups=foreach ($n in $sizes) {
        $value=& $plan $n 2
        if ($LASTEXITCODE -or [int]$value -ne [Math]::Ceiling($n/64)) { throw "Invalid group count for $n" }
        [string]$value
    }
    [IO.File]::WriteAllText("$folder/groups.txt",($groups -join ' '))
} finally {
    Remove-Item -LiteralPath $plan
}
$pixels=[byte[]]::new(4*$sizes[-1])
[Random]::new(344).NextBytes($pixels)
[Buffer]::BlockCopy([uint[]](0,255,65280,16711680,4294967295,2147483648),0,$pixels,0,24)
[IO.File]::WriteAllBytes("$folder/input.bin",$pixels)
$words=[uint[]]::new($sizes[-1])
[Buffer]::BlockCopy($pixels,0,$words,0,$pixels.Length)
foreach ($functionName in 'luminance','swapRB','invertWord','gridCell','chromaKey') {
    & $Compiler build $snapshot $functionName --target metal-compute -o "$folder/$functionName.metal"
    if ($LASTEXITCODE) { throw "Cannot build $functionName for Metal" }
    & "$root/tools/Buffers.ps1" -Compiler $Compiler -Source $snapshot -Kernel $functionName -Backend Replay -Run {
        param($q)
        $first=$q.Reference($words)
        $second=$q.Reference($first)
        $bytes=[byte[]]::new($pixels.Length*2)
        [Buffer]::BlockCopy($first,0,$bytes,0,$pixels.Length)
        [Buffer]::BlockCopy($second,0,$bytes,$pixels.Length,$pixels.Length)
        [IO.File]::WriteAllBytes("$folder/$functionName.bin",$bytes)
    }
}
"Prepared $folder for Metal verification"
