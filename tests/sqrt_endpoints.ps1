# Optional compiler audit. Test the two endpoints at each binary64
# exponent, including subnormals grouped by their leading bit.
param([Parameter(Mandatory)][string]$Compiler, [string]$Reference)
$ErrorActionPreference = 'Stop'
$compilers = @((Resolve-Path -LiteralPath $Compiler).Path)
if ($Reference) { $compilers += (Resolve-Path -LiteralPath $Reference).Path }
$unit = 1L -shl 52
$format = [Globalization.CultureInfo]::InvariantCulture
$rows = [Collections.Generic.List[string]]::new()
$count = 0

function Test-RootBatch {
    $source = "intent IntegerRoots<i64>() -> 0..0 { uses []; ensures result==0; }`n" +
        "proc integerRoots implements IntegerRoots {`n" + ($rows -join "`n") + "`n[] return 0;`n}`n"
    [IO.File]::WriteAllText($path, $source)
    foreach ($bin in $compilers) {
        & $bin check $path --strict | Out-Null
        if ($LASTEXITCODE) { throw "$bin failed in batch ending at $count" }
    }
    $rows.Clear()
}

$priorPath = $env:PATH
$path = Join-Path ([IO.Path]::GetTempPath()) ("codelang-root-" + [guid]::NewGuid() + ".cl")
try {
    $env:PATH = ''
    for ($biased = -51; $biased -le 2046; $biased++) {
        if ($biased -lt 1) {
            $low = 1L -shl ($biased + 51)
            $high = 2*$low - 1
        } else {
            $low = $unit*$biased
            $high = $low + $unit - 1
        }
        foreach ($bits in ($low, $high | Select-Object -Unique)) {
            $x = [BitConverter]::Int64BitsToDouble($bits)
            $y = [Math]::Sqrt($x)
            # Treat the host result as a candidate. Both squared half-ulp
            # boundaries must strictly enclose the exact scaled input.
            $mant = if ($biased -lt 1) { $bits -shl (1-$biased) } else { $unit + ($bits % $unit) }
            $fourN = [bigint]$mant -shl (54 + [int]($biased % 2 -eq 0))
            $power = ($biased + 1023) -shr 1
            $q = [bigint]([BitConverter]::DoubleToInt64Bits($y) - ($power-1)*$unit)
            if ($q -lt $unit -or $q -gt 2*$unit -or
                (2*$q-1)*(2*$q-1) -ge $fourN -or (2*$q+1)*(2*$q+1) -le $fourN) {
                throw "Invalid rounded root for input bits $bits"
            }
            $rows.Add("[] assert sqrt(" + $x.ToString('e16',$format) + ")==" + $y.ToString('e16',$format) + ";")
            $count++
            if ($rows.Count -eq 96) { Test-RootBatch }
        }
    }
    if ($rows.Count) { Test-RootBatch }
    if ($count -ne 4195) { throw "Unexpected endpoint count $count" }
    "Checked $count positive square-root endpoints per compiler"
} finally {
    $env:PATH = $priorPath
    if (Test-Path -LiteralPath $path) { Remove-Item -LiteralPath $path }
}
