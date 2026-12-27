param([Parameter(Mandatory)][string]$Compiler,[int]$Count=262147,[switch]$Plan)
$ErrorActionPreference='Stop'
if (-not ('CodelangJobs' -as [type])) { Add-Type -Path (Join-Path $PSScriptRoot 'Jobs.cs') }
$work=Join-Path ([IO.Path]::GetTempPath()) ('codelang-jobs-'+[guid]::NewGuid().ToString('N'))
$project=Join-Path (Split-Path -Parent $PSScriptRoot) 'stdlib/jobs.clproj'
$ext=if ($IsWindows) { '.dll' } else { '.so' }
$libs=@{}
$entry=@{}
New-Item -ItemType Directory -Path $work | Out-Null
try {
    foreach ($name in 'jobGate','jobVertex') {
        $lib=Join-Path $work "$name$ext"
        & $Compiler build $project $name --library --strict --separate -o $lib
        if ($LASTEXITCODE) { throw "Could not build $name" }
        $libs[$name]=[Runtime.InteropServices.NativeLibrary]::Load($lib)
        $entry[$name]=[Runtime.InteropServices.NativeLibrary]::GetExport($libs[$name],$name)
    }
    if ($Plan) {
        [CodelangJobs]::Partition($entry.jobGate,$entry.jobVertex,$Count,4).Describe()
    } else {
        [CodelangJobs]::Verify($entry.jobGate,$entry.jobVertex,$Count)
    }
} finally {
    foreach ($lib in $libs.Values) { [Runtime.InteropServices.NativeLibrary]::Free($lib) }
    foreach ($name in 'jobGate','jobVertex') {
        $lib=Join-Path $work "$name$ext"
        if (Test-Path -LiteralPath $lib) { Remove-Item -LiteralPath $lib }
    }
    Remove-Item -LiteralPath $work
}
