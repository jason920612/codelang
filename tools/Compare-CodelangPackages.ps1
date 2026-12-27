#Requires -Version 7.2
# Review only. clself checks the lock and never invokes PowerShell.
[CmdletBinding()]
param(
    [Parameter(Mandatory,Position=0)][string] $Current,
    [Parameter(Mandatory,Position=1)][string] $Candidate
)
$ErrorActionPreference='Stop'
function Read-CodelangPackageRows([string] $Path) {
    $file=(Get-Item -LiteralPath $Path).FullName
    $json=[System.Text.Json.JsonDocument]::Parse([IO.File]::ReadAllText($file))
    try {
        $root=$json.RootElement
        if ($root.GetProperty('format').GetString() -cne 'packages-v1') {
            throw "Unknown package format in $Path"
        }
        $rows=[Collections.Generic.SortedDictionary[string,string]]::new([StringComparer]::Ordinal)
        foreach ($property in $root.EnumerateObject()) {
            if ($property.Name -cnotin 'modules','declarations') {
                $rows.Add("project/$($property.Name)",$property.Value.GetRawText())
            }
        }
        foreach ($declaration in $root.GetProperty('declarations').EnumerateArray()) {
            $kind=$declaration[0].GetString()
            $key=if ($kind -cin 'record','variant','enum') { "$kind/$($declaration[1].GetString())" } else { $kind }
            $rows.Add("declaration/$key",$declaration.GetRawText())
        }
        $order=[Collections.Generic.List[string]]::new()
        foreach ($unit in $root.GetProperty('modules').EnumerateArray()) {
            $name=$unit.GetProperty('name').GetString()
            $order.Add($name)
            foreach ($property in $unit.EnumerateObject()) {
                if ($property.Name -cne 'exports') {
                    $rows.Add("package/$name/$($property.Name)",$property.Value.GetRawText())
                }
            }
            $names=[Collections.Generic.List[string]]::new()
            foreach ($export in $unit.GetProperty('exports').EnumerateArray()) {
                $fn=$export.GetProperty('contract').GetProperty('fn').GetString()
                $names.Add($fn)
                foreach ($kind in 'contract','effects') {
                    $rows.Add("package/$name/$fn/$kind",$export.GetProperty($kind).GetRawText())
                }
            }
            $rows.Add("package/$name/exports",($names -join ','))
        }
        $rows.Add('project/modules',($order -join ','))
        return $rows
    } finally {
        $json.Dispose()
    }
}
$left=Read-CodelangPackageRows $Current
$right=Read-CodelangPackageRows $Candidate
$items=[Collections.Generic.SortedSet[string]]::new($left.Keys,[StringComparer]::Ordinal)
$items.UnionWith($right.Keys)
foreach ($item in $items) {
    if (!$left.ContainsKey($item) -or !$right.ContainsKey($item) -or
        ![string]::Equals($left[$item],$right[$item],[StringComparison]::Ordinal)) {
        [pscustomobject]@{Item=$item;Before=$left[$item];After=$right[$item]}
    }
}
