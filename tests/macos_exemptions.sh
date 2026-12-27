#!/bin/sh
# Run from the repository root. The trusted seed regenerates the actual
# ledger and contract report. Only the harness uses Git and POSIX tools.
set -eu
if [ "$#" -ne 2 ] || [ -z "$2" ]; then
    echo "Usage: $0 path/to/clself base-revision" >&2
    exit 2
fi
export LC_ALL=C
seed=$1
base=$(git rev-parse --verify --end-of-options "$2^{commit}")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
for profile in macos arm64; do
project=compiler/$profile.clproj
PATH='' "$seed" exemptions "$project" > "$work/current"
cmp "$work/current" "$project.limits.json"
PATH='' "$seed" contracts "$project" > "$work/contracts"
cmp "$work/contracts" "compiler/${profile}_contracts.json"
if grep -Eq '"unverified":true|"allows":' "$work/contracts"; then
    echo 'Mac contracted implementations must be strict' >&2
    exit 1
fi

# All raw procedures come from two existing manifests. Verify their source
# membership as well as the complete per-procedure ledger rows.
if [ "$profile" = arm64 ]; then
    for parent in reference macos; do
        sed -n '/^    "/s/,$//p' "compiler/$parent.clproj"
    done > "$work/members"
    # The target-specific numeric templates must be independently strict.
    PATH='' "$seed" check compiler/macos/numeric.cl --strict > "$work/numeric"
    printf '%s\n' '    "macos/numeric.cl"' >> "$work/members"
    sed -n '/^    "/s/,$//p' "$project" > "$work/chosen"
    if grep -Fxvf "$work/members" "$work/chosen"; then
        echo 'ARM64 application compiler introduced a new source' >&2
        exit 1
    fi
    sed -n '/^"/s/,$//p' compiler/reference.clproj.limits.json compiler/macos.clproj.limits.json > "$work/parents"
    sed -n '/^"/s/,$//p' "$work/current" > "$work/rows"
    if grep -Fxvf "$work/parents" "$work/rows"; then
        echo 'Application compiler has an unshared exemption' >&2
        exit 1
    fi
fi
if [ "$profile" = arm64 ] && ! git cat-file -e "$base:$project.limits.json" 2>/dev/null; then
    # The first version must inherit each row from the same source as
    # the parent. Compare it against that parent's previous budget.
    for parent in reference macos; do
        git cat-file blob "$base:compiler/$parent.clproj.limits.json" > "$work/$parent.base"
    done
    awk -F '"' '
        FILENAME==ARGV[1] {sub(/,$/,""); ref[$0]=1; next}
        FILENAME==ARGV[2] {earlier[$2]=$0; next}
        FILENAME==ARGV[3] {mac[$2]=$0; next}
        FNR==1 {print;next}
        /^"/ {
            key=$2; comma=($0 ~ /,$/ ? "," : ""); sub(/,$/,"")
            row=($0 in ref ? earlier[key] : mac[key])
            if (!row) exit 1
            sub(/,$/,"",row); print row comma; next
        }
        {print}
    ' compiler/reference.clproj.limits.json "$work/reference.base" "$work/macos.base" "$work/current" > "$work/base"
else
    git cat-file blob "$base:$project.limits.json" > "$work/base"
fi

# Accept only the canonical one-record-per-line format emitted by clself.
# No deletion or decrease can pay for an increase in a different cell.
awk -v profile="$profile" '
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
    print profile " exemptions: " rows[1] " -> " rows[2] ", all individual limits respected"
}' "$work/base" "$work/current"
done
