# Exercise the Microsoft x64 callback convention from a Windows host.
param([Parameter(Mandatory)][string]$Compiler)
$ErrorActionPreference='Stop'
$work=Join-Path ([IO.Path]::GetTempPath()) ('codelang-provider-'+[guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $work | Out-Null
$path=Join-Path $work 'weighted.dll'
$lib=$frame=$provider=[IntPtr]::Zero
if (-not ('CodelangV2' -as [type])) {
    Add-Type -TypeDefinition @'
using System;
using System.Runtime.InteropServices;
[UnmanagedFunctionPointer(CallingConvention.Cdecl)]
public delegate int CodelangV2(ulong version, ulong count, IntPtr slots, IntPtr provider);
[UnmanagedFunctionPointer(CallingConvention.Cdecl)]
public delegate long ReadSlots(IntPtr request, ulong count, IntPtr reply, ulong capacity);
public static class TestWeights {
    public static int Calls;
    public static readonly ReadSlots Reader = Read;
    public static long Read(IntPtr request, ulong count, IntPtr reply, ulong capacity) {
        ++Calls;
        if (count != 2 || capacity != 2) return -1;
        double[] data = new double[2];
        Marshal.Copy(request, data, 0, 2);
        if (data[1] != 8) return -1;
        double[] weights = {0.25, data[0] == -4 ? Double.PositiveInfinity : 0.75};
        Marshal.Copy(weights, 0, reply, 2);
        return data[0] == -1 ? 1 : data[0] == -2 ? 3 : data[0] == -3 ? -1 : 2;
    }
}
'@
}
try {
    & $Compiler build examples/foreign.clproj weightedPoint --library --separate -o $path
    if ($LASTEXITCODE) { throw 'build foreign' }
    $lib=[Runtime.InteropServices.NativeLibrary]::Load($path)
    $entry=[Runtime.InteropServices.Marshal]::GetDelegateForFunctionPointer(
        [Runtime.InteropServices.NativeLibrary]::GetExport($lib,'weightedPoint'),[CodelangV2])
    $frame=[Runtime.InteropServices.Marshal]::AllocHGlobal(24)
    $provider=[Runtime.InteropServices.Marshal]::AllocHGlobal(88)
    [Runtime.InteropServices.Marshal]::Copy([byte[]]::new(88),0,$provider,88)
    [Runtime.InteropServices.Marshal]::WriteInt64($provider,0,2)
    [Runtime.InteropServices.Marshal]::WriteInt64($provider,8,1)
    $values=[double[]]@(4,8,123)
    [Runtime.InteropServices.Marshal]::Copy($values,0,$frame,3)
    if ($entry.Invoke(1,3,$frame,$provider) -ne 1) {throw 'version'}
    if ($entry.Invoke(2,3,$frame,$provider) -ne 7) {throw 'missing callback'}
    $read=[Runtime.InteropServices.Marshal]::GetFunctionPointerForDelegate([TestWeights]::Reader)
    [Runtime.InteropServices.Marshal]::WriteIntPtr($provider,80,$read)
    if ($entry.Invoke(2,3,$frame,$provider) -ne 7) {throw 'symbol mismatch'}
    $symbol=[Text.Encoding]::ASCII.GetBytes('readWeights')
    [Runtime.InteropServices.Marshal]::Copy($symbol,0,[IntPtr]::Add($provider,16),$symbol.Length)
    [TestWeights]::Calls=0
    foreach($pair in @(@(12,5),@(-1,9),@(-2,9),@(-3,10),@(-4,4),@(4,0))){
        $values[0]=$pair[0]
        [Runtime.InteropServices.Marshal]::Copy($values,0,$frame,3)
        $status=$entry.Invoke(2,3,$frame,$provider)
        if ($status -ne $pair[1]) {throw "input $($pair[0]), expected $($pair[1]), got $status"}
        [Runtime.InteropServices.Marshal]::Copy($frame,$values,0,3)
        if ($values[2] -ne $(if ($status) {123}else{7})) {throw 'writeback'}
    }
    [Runtime.InteropServices.Marshal]::WriteInt64($provider,8,0)
    if ($entry.Invoke(2,3,$frame,$provider) -ne 8 -or [TestWeights]::Calls -ne 5) {throw 'provider lifetime'}
    'Windows AMD64 callback, precondition, version, reply length, ranges and invalidation passed'
} finally {
    if ($provider) { [Runtime.InteropServices.Marshal]::FreeHGlobal($provider) }
    if ($frame) { [Runtime.InteropServices.Marshal]::FreeHGlobal($frame) }
    if ($lib) { [Runtime.InteropServices.NativeLibrary]::Free($lib) }
    if (Test-Path -LiteralPath $path) { Remove-Item -LiteralPath $path }
    Remove-Item -LiteralPath $work
}
