param([Parameter(Mandatory)][string]$Compiler)
$ErrorActionPreference='Stop'
$root=Split-Path -Parent $PSScriptRoot
$src=@((Join-Path $root 'tools/Tcp.cs'),(Join-Path $PSScriptRoot 'amd64_network.cs'))
Add-Type -Path $src
$work=Join-Path ([IO.Path]::GetTempPath()) ('codelang-tcp-'+[guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $work | Out-Null
$dll=Join-Path $work $(if ($IsWindows) { 'stream.dll' } else { 'stream.so' })
$lib=[IntPtr]::Zero
try {
    & $Compiler build (Join-Path $root 'stdlib/network.clproj') socketEvent --strict --separate --library -o $dll
    if ($LASTEXITCODE) { throw 'socketEvent build failed' }
    $lib=[Runtime.InteropServices.NativeLibrary]::Load($dll)
    [LoopbackCheck]::Run([Runtime.InteropServices.NativeLibrary]::GetExport($lib,'socketEvent'))
} finally {
    if ($lib) { [Runtime.InteropServices.NativeLibrary]::Free($lib) }
    if (Test-Path -LiteralPath $dll) { Remove-Item -LiteralPath $dll }
    Remove-Item -LiteralPath $work
}
