#!/bin/sh
# Compare compile-time key arithmetic with the AMD64 conversion instructions.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=examples/project_pixel.cl
source="$work/numbers.cl"
cat > "$source" <<'SOURCE'
intent Round<i64>(x:-9223372036854775808..9223372036854775807) -> f64 {
    uses [];
    ensures result==toF64(x);
}
fn round implements Round { return [x] = toF64(x); }

intent Cut<i64>(x:f64) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result==(x< -9.223372036854776e18 || x>=9.223372036854776e18 ? 42 : truncI64(x));
}
fn cut implements Cut {
    return [x] = x< -9.223372036854776e18 || x>=9.223372036854776e18 ? 42 : truncI64(x);
}

intent Exact<i64>(x:-9007199254740992..9007199254740992) -> -9007199254740992..9007199254740992 {
    uses [];
    ensures result==x;
}
proc exact implements Exact {
    [x] var y=toF64(x);
    [y] return truncI64(y);
}
intent Boundary<i64>(x:-9223372036854775808..9223372036854775295) -> -9223372036854775808..9223372036854774784 {
    uses [];
    ensures result==truncI64(toF64(x));
}
fn boundary implements Boundary { return [x] = truncI64(toF64(x)); }

intent Constants<i64>() -> 0..0 { uses []; ensures result==0; }
proc constants implements Constants {
    [] assert truncI64(-1.5)== -1 && truncI64(1.5)==1;
    [] assert truncI64(-5.0e-324)==0 && truncI64(5.0e-324)==0;
    [] assert truncI64(0.9999999999999999)==0 && truncI64(-1.9999999999999998)== -1;
    [] assert toF64(16777217)==16777217.0;
    [] assert toF64(9007199254740993)==9007199254740992.0;
    [] assert toF64(9007199254740995)==9007199254740996.0;
    [] assert toF64(-9007199254740995)== -9007199254740996.0;
    [] assert toF64(9223372036854775296)==9.223372036854776e18;
    [] assert toF64(9223372036854775807)==9.223372036854776e18;
    [] assert toF64(-9223372036854775808)== -9.223372036854776e18;
    [] assert truncI64(toF64(-9223372036854775296))== -9223372036854775808;
    [] assert truncI64(toF64(9223372036854775295))==9223372036854774784;
    [] return 0;
}
intent Guard<i64>(x:-10..10) -> 1..10 {
    uses [];
    requires truncI64(toF64(x))>=1;
    ensures result==x;
}
fn guard implements Guard { return [x] = x; }
SOURCE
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
native "$seed" graph "$project" > "$work/g.json"
native "$seed" source "$work/g.json" > "$work/reload.cl"
native "$seed" graph "$work/reload.cl" > "$work/reload.json"
cmp "$work/g.json" "$work/reload.json"
native "$seed" context "$project" pixel column --links > "$work/links"
grep -Fq '"op":"truncI64"' "$work/links"
grep -Fq '"op":"toF64"' "$work/links"
native "$seed" contracts "$project" > "$work/contract"
printf '%s\n' "$work/pixel" | native "$seed" build "$work/g.json" pixel --strict \
    --require-contracts "$work/contract" --incremental -o "$work/first" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
grep -Fq 'native compiled=0 code_hits=2' "$work/log"
grep -Fq 'incremental verified=0 proof_hits=3' "$work/log"
cmp "$work/first" "$work/pixel"
native "$seed" build "$project" tryPixel --strict -o "$work/tryPixel"
expect 540 pixel 1920 1080 0.5
expect 1919 pixel 1920 1080 2
expect 0 pixel 1 16384 16384
expect 0 tryPixel 0 1
expect 1919 tryPixel 1919.999 1920
expect -1 tryPixel 1920 1920
expect -1 tryPixel -5e-324 1920
expect -1 tryPixel 1.7976931348623157e308 1920
refuse tryPixel nan 100
refuse tryPixel inf 100
refuse tryPixel -1.8e308 100

for entry in round cut boundary guard exact; do
    native "$seed" build "$source" "$entry" --strict -o "$work/$entry"
done
expect 16777217.0 round 16777217
expect 9007199254740992.0 round 9007199254740993
expect -9007199254740996.0 round -9007199254740995
expect 9.223372036854776e18 round 9223372036854775807
expect -9.223372036854776e18 round -9223372036854775808
expect 9007199254740992 exact 9007199254740992
expect -9007199254740992 exact -9007199254740992
expect 9223372036854774784 boundary 9223372036854775295
expect -9223372036854775808 boundary -9223372036854775296
expect -1 cut -1.5
expect 1 cut 1.5
expect 0 cut 5e-324
expect 0 cut -5e-324
expect 0 cut 0.9999999999999999
expect -1 cut -1.9999999999999998
expect 4503599627370495 cut 4503599627370495.5
expect 9223372036854774784 cut 9.223372036854775e18
expect -9223372036854775808 cut -9.223372036854776e18
expect 42 cut -9.223372036854778e18
expect 42 cut 9.223372036854776e18
expect 3 guard 3
refuse guard -1

# Compare folded conversions with native code at every leading bit.
# Exact powers in units of the least subnormal cover all 52 possible
# leading positions there. Above 2^53 probe a tie and the next integer.
{
    echo 'intent Positions<i64>() -> 0..0 { uses []; ensures result==0; }'
    echo 'proc positions implements Positions {'
    echo '    [] var missed:0..0=0;'
    bit=0
    p=1
    while [ "$bit" -lt 63 ]; do
        echo "    [missed] missed=missed+(truncI64(toF64($p))==$p ? 0 : 1);"
        if [ "$bit" -lt 52 ]; then
            echo "    [missed] missed=missed+(truncI64(toF64($p)*5.0e-324/5.0e-324)==$p ? 0 : 1);"
        elif [ "$bit" -ge 53 ]; then
            spacing=$((p / 4503599627370496))
            tie=$((p + spacing / 2))
            echo "    [missed] missed=missed+(truncI64(toF64($tie))==$p ? 0 : 1);"
            echo "    [missed] missed=missed+(truncI64(toF64($((tie+1))))==$((p+spacing)) ? 0 : 1);"
        fi
        bit=$((bit+1))
        if [ "$bit" -lt 63 ]; then p=$((p*2)); fi
    done
    echo '    [missed] return missed;'
    echo '}'
} > "$work/positions.cl"
native "$seed" build "$work/positions.cl" positions --strict -o "$work/positions"
expect 0 positions
# Above a midpoint, even a single discarded nonzero bit rounds up.
sed "s/toF64($((tie+1))))==$((p+spacing))/toF64($((tie+1))))==$p/" "$work/positions.cl" > "$work/down.cl"
reject 'local-range missed' "$work/down.cl"

bad="$work/bad.cl"
sed 's/\.\.9223372036854775295)/..9223372036854775296)/' "$source" > "$bad"
reject 'overflow truncI64' "$bad"
sed 's/\.\.9007199254740992/..9007199254740993/g' "$source" > "$bad"
reject 'proof-required Exact' "$bad"
sed 's/return \[x\] = toF64(x);/return [x] = toF64(toF64(x));/' "$source" > "$bad"
reject 'type toF64' "$bad"
sed 's/var y=toF64(x);/var y=truncI64(x);/' "$source" > "$bad"
reject 'type truncI64' "$bad"
sed 's/toF64(x);/toF64(x,x);/' "$source" > "$bad"
reject 'arity toF64' "$bad"
sed 's/fn round implements/fn toF64 implements/' "$source" > "$bad"
reject 'reserved toF64' "$bad"
sed 's/ @Pixel=truncI64/ @Meter=truncI64/' "$project" > "$bad"
reject 'unit-mismatch' "$bad"
sed 's/\["toF64","width"\]/["call","toF64","width"]/g' "$work/g.json" > "$work/bad.json"
reject 'contract toF64' "$work/bad.json"
echo 'AMD64 signed integer and binary64 conversions, checked bounds and projection passed'
