# Decode the map attached by clself build --symbols. Addresses are
# relative to the loaded image unless -Base is supplied.
[CmdletBinding()]
param(
    [Parameter(Mandatory,Position=0)][string]$Image,
    [Parameter(Position=1)][string[]]$Address,
    [string]$Base = '0',
    [string]$Expect,
    [switch]$IdOnly,
    [switch]$Stack,
    [switch]$Samples
)
$ErrorActionPreference = 'Stop'
function ConvertTo-ImageAddress([string]$Value) {
    if ($Value -cmatch '^0[xX][a-fA-F0-9]+$') { $number = [Convert]::ToInt64($Value.Substring(2),16) }
    elseif ($Value -cmatch '^[0-9]+$') { $number = [long]$Value }
    else { throw 'invalid address' }
    if ($number -lt 0 -or $number -gt 9007199254740991) { throw 'address too large' }
    return $number
}
function Read-MapText {
    $start = $reader.BaseStream.Position
    while ($reader.BaseStream.Position -lt $end) {
        if ($reader.ReadByte() -eq 0) {
            return [Text.Encoding]::UTF8.GetString($bytes,$start,$reader.BaseStream.Position-$start-1)
        }
    }
    throw 'unterminated name'
}
function Find-SourceRange([long]$Rva) {
    $left = 0
    $right = $rows.Count-1
    while ($left -le $right) {
        $mid = ($left+$right) -shr 1
        $row = $rows[$mid]
        if ($Rva -lt $row.Start) { $right=$mid-1 }
        elseif ($Rva -ge $row.End) { $left=$mid+1 }
        else { return $row }
    }
    return $null
}
$path = (Resolve-Path -LiteralPath $Image).ProviderPath
$stream = [IO.File]::OpenRead($path)
try {
    if ($stream.Length -lt 12 -or $stream.Length -gt 8388608) { throw 'invalid image size' }
    $reader = [IO.BinaryReader]::new($stream)
    $bytes = $reader.ReadBytes([int]$stream.Length)
    if ($Expect -or $IdOnly) {
        $stream.Position = 0
        $id = (Get-FileHash -InputStream $stream -Algorithm SHA256).Hash.ToLowerInvariant()
        if ($Expect -and $id -ne $Expect) { throw 'image ID mismatch' }
        if ($IdOnly) { return $id }
    }
    $end = $bytes.Length-12
    if ([Text.Encoding]::ASCII.GetString($bytes,$end+4,8) -cne 'CLMAP001') { throw 'no CLMAP001 symbols' }
    $stream.Position = [BitConverter]::ToUInt32($bytes,$end)
    if ($stream.Position -lt 1024 -or $stream.Position -ge $end) { throw 'invalid map offset' }
    $rows = [Collections.Generic.List[object]]::new()
    $active = $false
    $last = 0
    while ($stream.Position -lt $end) {
        if ($stream.Position+8 -gt $end) { throw 'incomplete map' }
        $at = $reader.ReadUInt32()
        $word = $reader.ReadUInt32()
        $tag = $word % 4
        if ($at -lt $last -or $at -gt 8395776 -or $word -gt 8388610 -or $tag -eq 3 -or (($tag -eq 1) -eq $active)) {
            throw 'invalid symbol record'
        }
        if ($active -and $at -gt $last) {
            $rows.Add([pscustomobject]@{ Start=$last; End=$at; Function=$owner; File=$source; Line=$line })
        }
        $last = $at
        $line = $word -shr 2
        if ($tag -eq 1) {
            $owner = Read-MapText
            $source = Read-MapText
            $moduleName = Read-MapText
            if (!$owner -or !$source) { throw 'empty source' }
            if ($moduleName) { $owner = "$moduleName.$owner" }
            $active = $true
        }
        if ($tag -eq 2) { $active = $false }
    }
    if ($active -or !$rows.Count) { throw 'incomplete map' }
} finally {
    $stream.Dispose()
}
if ($Samples -and $Stack) { throw 'choose samples or stack' }
if (!$Address) {
    if ($Samples -or $Stack) { throw 'missing PCs' }
    return $rows
}
$offset = ConvertTo-ImageAddress $Base
$counts = [Collections.Generic.Dictionary[string,int]]::new([StringComparer]::Ordinal)
for ($i=0; $i -lt $Address.Count; $i++) {
    $pc = (ConvertTo-ImageAddress $Address[$i]) - $offset
    if ($Stack -and $i) { $pc-- }
    $match = Find-SourceRange $pc
    if ($Samples) {
        $name = if ($match) { $match.Function } else { '<unmapped>' }
        $counts[$name] = $counts[$name]+1
    } elseif ($match) { $match }
    else { [pscustomobject]@{ Start=$null; End=$null; Function='<unmapped>'; File=$null; Line=$null } }
}
if ($Samples) { $counts.GetEnumerator() | Sort-Object -Property Value -Descending }
