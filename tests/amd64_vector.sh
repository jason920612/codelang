#!/bin/sh
# Vector formulas and the bounded binary64 quotient rule.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
app=stdlib/vector.cl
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
native "$seed" graph "$app" > "$work/g.json"
native "$seed" source "$work/g.json" > "$work/reloaded.cl"
native "$seed" graph "$work/reloaded.cl" > "$work/reloaded.json"
cmp "$work/g.json" "$work/reloaded.json"
printf '%s\n' "$work/normalize4" | native "$seed" build "$work/g.json" normalize4 --strict \
    --incremental -o "$work/cold" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
cmp "$work/cold" "$work/normalize4"
grep -Fq 'incremental verified=0 proof_hits=20' "$work/log"
grep -Fq 'native compiled=0 code_hits=2' "$work/log"
for entry in normalize2 normalize3 cross2 cross3 length2 dot3 dot4 scale3 add4 sub2; do
    native "$seed" build "$app" "$entry" --strict -o "$work/$entry"
done
expect '1 0.6 0.8' normalize2 3 4 0 0
expect '0 0.0 0.0' normalize2 2.65e-162 0 1 1
expect '0 0.0 0.0 0.0' normalize3 0 0 0 1 -1 1
expect '1 0.0 0.0 -1.0' normalize3 0 0 -1e70 0 0 0
expect '1 0.5 -0.5 0.5 -0.5' normalize4 1 -1 1 -1 0 0 0 0
expect '1 0.0 0.0 0.0 1.0' normalize4 0 0 0 1e-70 0 0 0 0
expect '0 0.0 0.0 0.0 0.0' normalize4 0 0 0 9.999999999999998e-71 1 1 1 1
expect 5.0 length2 3 4
expect 0.0 dot3 1 0 0 0 1 0
expect 20.0 dot4 1 2 3 4 4 3 2 1
expect -1.0 cross2 0 1 1 0
expect '0 0.0 0.0 1.0' cross3 1 0 0 0 1 0 0 0 0
expect '0 0.0 0.0 -1.0' cross3 0 1 0 1 0 0 0 0 0
expect '0 2.0 4.0 6.0' scale3 1 2 3 2 0 0 0
expect '0 5.0 5.0 5.0 5.0' add4 1 2 3 4 4 3 2 1 0 0 0 0
expect '0 -1.0 2.0' sub2 1 3 2 1 0 0
refuse normalize2 1.1e70 0 0 0

# Test the rule independently of array updates. The square must have
# two matching factors, and the skipped prefix or suffix must be >= 0.
source="$work/component.cl"
cat > "$source" <<'SOURCE'
intent Component<i64>(x:-1.0e70..1.0e70,y:-1.0e70..1.0e70) -> -1.0..1.0 {
    uses [];
    ensures result==(sqrt(x*x+y*y)<1.0e-70 ? 0.0 : x/sqrt(x*x+y*y));
}
proc component implements Component {
    [x,y] var length=sqrt(x*x+y*y);
    [length] if (length<1.0e-70) { [] return 0.0; }
    [x,length] return x/length;
}
SOURCE
native "$seed" check "$source" --strict > "$work/ok"
bad="$work/bad.cl"
for sum in 'x*x+y' 'y+x*x'; do
    sed -e 's/x:-1.0e70..1.0e70,y:-1.0e70..1.0e70/x:2.0..3.0,y:-1.0..-0.5/' \
        -e "s/x\\*x+y\\*y/$sum/g" "$source" > "$bad"
    reject 'output-range component' "$bad"
done
sed 's/x\*x+y\*y/y*y+0.0*x/g' "$source" > "$bad"
reject 'output-range component' "$bad"
sed -e 's/-1.0e70..1.0e70/1.0..3.0/g' -e 's/x\*x+y\*y/x*y+y*y/g' "$source" > "$bad"
reject 'output-range component' "$bad"
# At and above 2^-511 the square of any larger magnitude is normal.
sed -e 's/1.0e70/1.0e-150/g' -e 's/1.0e-70/1.4916681462400413e-154/g' "$source" > "$bad"
native "$seed" check "$bad" --strict > "$work/ok"
# Below the cutoff, RN(x*x) can round down to the least subnormal,
# making the ratio exceed 1. Do not trust a rounded length there.
sed -e 's/1.0e70/1.0e-150/g' -e 's/1.0e-70/1.0e-170/g' "$source" > "$bad"
reject 'output-range component' "$bad"
echo 'AMD64 vector arithmetic, normalization proofs and lower-bound cases passed'
