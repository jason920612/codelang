# Optional Windows AMD64 host smoke test. Build both DLLs in separate
# calls to clself, then use the system loader with the public v1 convention.
param([Parameter(Mandatory)][string]$Compiler)
$ErrorActionPreference = 'Stop'
$work = Join-Path ([IO.Path]::GetTempPath()) ('codelang-library-' + [guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $work | Out-Null
$point = Join-Path $work 'point.dll'
$scale = Join-Path $work 'scale.dll'
$pointLib = $scaleLib = $frame = [IntPtr]::Zero
if (-not ('CodelangV1' -as [type])) {
    Add-Type -TypeDefinition @'
[System.Runtime.InteropServices.UnmanagedFunctionPointer(System.Runtime.InteropServices.CallingConvention.Cdecl)]
public delegate int CodelangV1(ulong version, ulong count, System.IntPtr frame);
public static class CodelangRounding {
    [System.Runtime.InteropServices.DllImport("msvcrt.dll", CallingConvention=System.Runtime.InteropServices.CallingConvention.Cdecl)]
    private static extern uint _controlfp(uint value, uint mask);
    public static void Check(CodelangV1 entry, System.IntPtr frame) {
        const uint mask = 0x300, down = 0x100;
        uint saved = _controlfp(0, 0);
        try {
            if ((_controlfp(down, mask) & mask) != down) throw new System.Exception("Set rounding mode");
            if (entry(1, 6, frame) != 0) throw new System.Exception("Call failed");
            if ((_controlfp(0, 0) & mask) != down) throw new System.Exception("Lost caller rounding mode");
        } finally {
            _controlfp(saved, mask);
        }
    }
}
'@
}
function Confirm-CodelangCall($Entry, $Version, $Count, $Pointer, $Status) {
    $actual = $Entry.Invoke($Version,$Count,$Pointer)
    if ($actual -ne $Status) { throw "Expected $Status, received $actual" }
}
try {
    & $Compiler build examples/abi.clproj movePoint --separate --library -o $point
    if ($LASTEXITCODE) { throw 'movePoint build failed' }
    & $Compiler build examples/f32.cl vertexScale --library -o $scale
    if ($LASTEXITCODE) { throw 'vertexScale build failed' }
    $pointLib = [Runtime.InteropServices.NativeLibrary]::Load($point)
    $scaleLib = [Runtime.InteropServices.NativeLibrary]::Load($scale)
    $ptr = [IntPtr]::Zero
    if ([Runtime.InteropServices.NativeLibrary]::TryGetExport($pointLib,'undeclared',[ref]$ptr)) {
        throw 'Unexpected export'
    }
    $move = [Runtime.InteropServices.Marshal]::GetDelegateForFunctionPointer(
        [Runtime.InteropServices.NativeLibrary]::GetExport($pointLib,'movePoint'),[CodelangV1])
    $resize = [Runtime.InteropServices.Marshal]::GetDelegateForFunctionPointer(
        [Runtime.InteropServices.NativeLibrary]::GetExport($scaleLib,'vertexScale'),[CodelangV1])
    $frame = [Runtime.InteropServices.Marshal]::AllocHGlobal(48)
    $values = [double[]]@(-4,6,-1,1,0,123)
    [Runtime.InteropServices.Marshal]::Copy($values,0,$frame,6)
    [Runtime.InteropServices.Marshal]::WriteInt64($frame,32,1)
    Confirm-CodelangCall $move 2 6 $frame 1
    Confirm-CodelangCall $move 1 5 $frame 2
    Confirm-CodelangCall $move 1 6 ([IntPtr]::Zero) 3
    Confirm-CodelangCall $move 1 6 ([IntPtr]::Add($frame,1)) 3
    [Runtime.InteropServices.Marshal]::WriteInt64($frame,0,[BitConverter]::DoubleToInt64Bits([double]::NaN))
    Confirm-CodelangCall $move 1 6 $frame 4
    [Runtime.InteropServices.Marshal]::WriteInt64($frame,0,[BitConverter]::DoubleToInt64Bits(7))
    Confirm-CodelangCall $move 1 6 $frame 5
    [Runtime.InteropServices.Marshal]::Copy($frame,$values,0,6)
    if ($values[2] -ne -1 -or $values[3] -ne 1 -or $values[5] -ne 123) { throw 'Write on failed call' }
    [Runtime.InteropServices.Marshal]::WriteInt64($frame,0,[BitConverter]::DoubleToInt64Bits(-4))
    [CodelangRounding]::Check($move, $frame)
    [Runtime.InteropServices.Marshal]::Copy($frame,$values,0,6)
    if ($values[2] -ne -2.5 -or $values[3] -ne 3.5 -or $values[5] -ne 3.5) { throw 'Record result' }
    $values = [double[]]@(-32,64,0.1,0)
    [Runtime.InteropServices.Marshal]::Copy($values,0,$frame,4)
    Confirm-CodelangCall $resize 1 4 $frame 4
    [Runtime.InteropServices.Marshal]::WriteInt64($frame,16,[BitConverter]::DoubleToInt64Bits(0.5))
    Confirm-CodelangCall $resize 1 4 $frame 0
    [Runtime.InteropServices.Marshal]::Copy($frame,$values,0,4)
    if ($values[0] -ne -16 -or $values[1] -ne 32 -or $values[3] -ne -16) { throw 'f32 writeback' }
    'Windows AMD64 DLL, named exports, records, rounding mode, f32 and rejection passed'
} finally {
    if ($frame) { [Runtime.InteropServices.Marshal]::FreeHGlobal($frame) }
    if ($pointLib) { [Runtime.InteropServices.NativeLibrary]::Free($pointLib) }
    if ($scaleLib) { [Runtime.InteropServices.NativeLibrary]::Free($scaleLib) }
    foreach ($path in $point,$scale) {
        if (Test-Path -LiteralPath $path) { Remove-Item -LiteralPath $path }
    }
    Remove-Item -LiteralPath $work
}
