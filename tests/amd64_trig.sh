#!/bin/sh
# Strict math library and numeric references. No host math library is needed.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
app=stdlib/trig.clproj
native "$seed" check "$app" --strict --separate > "$work/proofs"
test "$(grep -c '^VERIFIED ' "$work/proofs")" = 7
native "$seed" context "$app" direction radians --links > "$work/graph"
grep -Fq '"callee":"atan2"' "$work/graph"
printf '%s\n' "$work/direction" | native "$seed" build "$app" direction --strict --separate \
    --incremental -o "$work/cold" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
cmp "$work/cold" "$work/direction"
grep -Fq 'incremental verified=0 proof_hits=7' "$work/log"
grep -Fq 'native compiled=0 code_hits=7' "$work/log"
for entry in sin cos atan2; do
    native "$seed" build "$app" "$entry" --strict -o "$work/$entry"
done
cat > "$work/within.cl" <<'SOURCE'
intent Within<i64>(value:-4.0..4.0,expected:-4.0..4.0) -> 0..1 {
    uses [];
    ensures result==(value-expected>= -1.0e-12 && value-expected<=1.0e-12 ? 1 : 0);
}
fn within implements Within {
    let delta [value,expected] = value-expected;
    return [delta] = delta>= -1.0e-12 && delta<=1.0e-12 ? 1 : 0;
}
SOURCE
native "$seed" build "$work/within.cl" within --strict -o "$work/within"

# References from fixed-point series at 440 decimal places on the exact
# binary64 arguments, rounded to 17 significant digits for CLI input. See stdlib/TRIG.md for the independent procedure.
while read -r name expected a b; do
    if test -n "$b"; then
        actual=$(native "$work/$name" "$a" "$b")
    else
        actual=$(native "$work/$name" "$a")
    fi
    if test "$(native "$work/within" "$actual" "$expected")" != 1; then
        echo "$name $a $b returned $actual, expected $expected within 1e-12" >&2
        exit 1
    fi
done <<'REF'
sin 0.0000000000000000 0
cos 1.0000000000000000 0
sin 1.0000000000000000e-100 1e-100
cos 1.0000000000000000 1e-100
sin -1.0000000000000000e-100 -1e-100
cos 1.0000000000000000 -1e-100
sin -1.2246467991473532e-16 -3.141592653589793
cos -1.0000000000000000 -3.141592653589793
sin -1.0000000000000000 -1.5707963267948966
cos 6.1232339957367660e-17 -1.5707963267948966
sin -7.0710678118654746e-1 -0.7853981633974483
cos 7.0710678118654757e-1 -0.7853981633974483
sin 1.9866933079506122e-1 0.2
cos 9.8006657784124163e-1 0.2
sin 8.4147098480789650e-1 1.0
cos 5.4030230586813977e-1 1.0
sin 1.0000000000000000 1.5707963267948963
cos 2.8327694488239898e-16 1.5707963267948963
sin 1.0000000000000000 1.5707963267948966
cos 6.1232339957367660e-17 1.5707963267948966
sin 1.0000000000000000 1.5707963267948968
cos -1.6081226496766366e-16 1.5707963267948968
sin 3.3498815015590511e-1 2.8
cos -9.4222234066865806e-1 2.8
sin 1.2246467991473532e-16 3.141592653589793
cos -1.0000000000000000 3.141592653589793
atan2 0.0000000000000000 0 1
atan2 3.1415926535897931 0 -1
atan2 1.5707963267948966 1 0
atan2 -1.5707963267948966 -1 0
atan2 7.8539816339744828e-1 1 1
atan2 2.3561944901923448 1 -1
atan2 -2.3561944901923448 -1 -1
atan2 -7.8539816339744828e-1 -1 1
atan2 6.4350110879328437e-1 3 4
atan2 -9.2729521800161219e-1 -4 3
atan2 3.1415926535897931 1e-100 -1
atan2 -3.1415926535897931 -1e-100 -1
atan2 1.5707963267948966 1e-70 0
atan2 2.6779450445889870 1e-69 -2e-69
atan2 7.8539816339744828e-1 1e70 1e70
atan2 -1.5707963267948966 -1e70 1e-70
atan2 3.1415926535897931 1e-70 -1e70
atan2 9.9999999996666662e-6 1e65 1e70
atan2 1.5708063267948962 1e70 -1e65
REF
reject() {
    message=$1
    file=$2
    code=0
    native "$seed" check "$file" --strict > "$work/out" 2> "$work/err" || code=$?
    if [ "$code" != 1 ] || ! grep -Fq "$message" "$work/err"; then
        cat "$work/err" >&2
        echo "expected $message, exit $code" >&2
        exit 1
    fi
}
expect() {
    wanted=$1
    program=$2
    shift 2
    actual=$(native "$work/$program" "$@")
    test "$actual" = "$wanted" || { echo "$program $*: expected $wanted, got $actual" >&2; exit 1; }
}
refuse() {
    program=$1
    shift
    code=0
    native "$work/$program" "$@" > "$work/out" 2> "$work/error" || code=$?
    test "$code" = 2 && test ! -s "$work/out" || exit 1
}
expect 1 direction 3 -4
expect 1 direction 0 0
expect 1 direction -1e70 1e70
expect 0.0 sin 0
expect 1.0 cos 0
expect 0.0 atan2 0 0
expect 0.0 atan2 -1e-71 -1e-71
expect 3.141592653589793 atan2 -0 -1
refuse sin 3.1415926535897936
refuse cos -3.1415926535897936
refuse atan2 1.1e70 1
refuse atan2 0 nan

# Mutate just the implementation, leaving the declared formula unchanged.
sed 's/var z=x\*x;/var z=x;/' stdlib/trig.cl > "$work/wrong.cl"
reject 'proof-required Sin' "$work/wrong.cl"
sed 's/var sx=x<0.0 ? -1.0 : 1.0;/var sx=x<0.0 ? 1.0 : -1.0;/' stdlib/trig.cl > "$work/wrong.cl"
reject 'proof-required Atan2' "$work/wrong.cl"
cp stdlib/trig.cl "$work/trig.cl"
cp "$app" "$work/trig.clproj"
sed 's/sin(radians)/sin(radians+1.0)/' stdlib/direction.cl > "$work/direction.cl"
reject 'argument-range sin' "$work/trig.clproj"
echo 'AMD64 trig contracts, composition, 45 reference values and rejection cases passed'
