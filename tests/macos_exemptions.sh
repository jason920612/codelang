#!/bin/sh
# Run from the repository root. The trusted seed regenerates the actual
# ledger and contract report. Only the harness uses Git and POSIX tools.
set -eu
if [ "$#" -ne 2 ] || [ -z "$2" ]; then
    echo "Usage: $0 path/to/clself base-revision" >&2
    exit 2
fi
export LC_ALL=C
project=compiler/macos.clproj
base=$(git rev-parse --verify --end-of-options "$2^{commit}")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
git cat-file blob "$base:$project.limits.json" > "$work/base"
PATH='' "$1" exemptions "$project" > "$work/current"
cmp "$work/current" "$project.limits.json"
PATH='' "$1" contracts "$project" > "$work/contracts"
cmp "$work/contracts" compiler/macos_contracts.json
if grep -Eq '"unverified":true|"allows":' "$work/contracts"; then
    echo 'Mac contracted implementations must be strict' >&2
    exit 1
fi

# Accept only the canonical one-record-per-line format emitted by clself.
# No deletion or decrease can pay for an increase in a different cell.
awk '
function fail(reason) { print FILENAME ":" FNR ": " reason; bad=1; exit 1 }
FNR==1 {
    side++
    if ($0!="{\"procedures\":{") fail("invalid header")
    next
}
closed[side] { fail("trailing data") }
$0=="}}" {
    if (!rows[side] || comma) fail("invalid final row")
    closed[side]=1
    next
}
{
    if (rows[side] && !comma) fail("missing separator")
    if ($0 !~ /^"[A-Za-z_][A-Za-z_0-9]*":\{"statements":[0-9]+,"expressions":[0-9]+,"dependencySlots":[0-9]+\},?$/)
        fail("unexpected exemption format")
    comma=($0 ~ /,$/)
    split($0, field, /["{},:]+/)
    name=field[2]
    if (seen[side,name]++) fail(name " duplicate exemption")
    if (side==2 && !seen[1,name]) fail(name " new exemption")
    for (i=3;i<=7;i+=2) {
        value=field[i+1]+0
        if (side==1) limit[name,i]=value
        else if (value>limit[name,i]) fail(name " increased " field[i])
    }
    rows[side]++
}
END {
    if (bad) exit 1
    if (side!=2 || !closed[1] || !closed[2]) fail("incomplete ledger")
    print "Mac exemptions: " rows[1] " -> " rows[2] ", all individual limits respected"
}' "$work/base" "$work/current"
