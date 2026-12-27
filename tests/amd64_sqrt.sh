#!/bin/sh
# Check integer folding and native square roots on AMD64 and standalone ARM64.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=examples/root.cl
source="$work/numbers.cl"
cat > "$source" <<'SOURCE'
// Offline reference: write the input as m*2^p, and find the integer
// sqrt of m shifted to give 100 extra fraction bits. Check that
// (a-1/2)^2 < input/ulp^2 < (a+1/2)^2 for the chosen significand a.
// Decimal strings below name the corresponding exact floating point keys.
intent Facts<i64>() -> 0..0 { uses []; ensures result==0; }
proc facts implements Facts {
    [] assert sqrt(0.0)==0.0;
    [] assert sqrt(2.0)==1.4142135623730951;
    [] assert sqrt(5.0e-324)==2.2227587494850775e-162;
    [] assert sqrt(1.0e-323)==3.1434555694052576e-162;
    [] assert sqrt(2.2250738585072014e-308)==1.4916681462400413e-154;
    [] assert sqrt(1.7976931348623157e308)==1.3407807929942596e154;
    [] assert sqrt(1.0000000000000002)==1.0;
    [] assert sqrt(1.0000000000000004)==1.0000000000000002;
    [] assert sqrt(0.9999999999999999)==0.9999999999999999;
    [] assert sqrt(3.9999999999999996)==1.9999999999999998;
    [] assert sqrt(9.0)==3.0;
    [] assert sqrt(1.0e300)==1.0e150;
    [] assert toF64(sqrt(toF32(0.0)))==0.0;
    [] assert toF64(sqrt(toF32(2.0)))==1.4142135381698608;
    [] assert toF64(sqrt(toF32(1.401298464324817e-45)))==3.743392066509216e-23;
    [] assert toF64(sqrt(toF32(1.1754943508222875e-38)))==1.0842021724855044e-19;
    [] assert toF64(sqrt(toF32(3.4028234663852886e38)))==1.8446742974197924e19;
    [] assert toF64(sqrt(toF32(1.0000001192092896)))==1.0;
    [] assert toF64(sqrt(toF32(1.000000238418579)))==1.0000001192092896;
    [] assert toF64(sqrt(toF32(3.999999761581421)))==1.9999998807907104;
    [] assert toF64(sqrt(toF32(9.0)))==3.0;
    [] return 0;
}
intent Speed<i64>(x:0.0..100.0 @Meter*Meter/Second/Second) -> 0.0..10.0 @Meter/Second {
    uses [];
    ensures result==sqrt(x);
}
fn speed implements Speed { return [x] = sqrt(x); }
intent Guard<i64>(x:0.0..9.0) -> 0.0..3.0 {
    uses [];
    requires sqrt(x)>0.0;
    ensures result==sqrt(x);
}
fn guard implements Guard { return [x] = sqrt(x); }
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
# Check the actual folding primitives on both sides of the digit
# decision and at the last possible input to the 53rd iteration.
digits="$work/digits.cl"
sed -n '/^intent RealRootSource</,/^\/\/ After 53 digits/p' compiler/machine/real.cl > "$digits"
for entry in realRootSource realRootPair realRootDigit; do
    native "$seed" build "$digits" "$entry" --strict -o "$work/$entry"
done
expect 4503599627370496 realRootSource 4503599627370496 -51
expect 9007199254740992 realRootSource 4503599627370496 -50
expect 9007199254740991 realRootSource 9007199254740991 2045
expect 18014398509481982 realRootSource 9007199254740991 2046
expect 1 realRootPair 4503599627370496 4503599627370496
expect 3 realRootPair 18014398509481982 4503599627370496
expect 2 realRootPair 18014398509481982 1
expect 0 realRootPair 18014398509481982 0
expect 0 realRootDigit 0 0 0
expect -3 realRootDigit 0 0 3
q=4503599627370495
expect "$((4*q))" realRootDigit "$q" "$q" 0
expect -1 realRootDigit "$q" "$q" 1
expect "$((-4*q-3))" realRootDigit "$q" "$((2*q))" 3
# For every pair the new guard admits exactly r<=2*q.
for pair in 0 1 2 3; do
    expect "$((-4*17-pair))" realRootDigit 17 34 "$pair"
    refuse realRootDigit 17 35 "$pair"
done
sed '/^fn realRootSource /,/^}/s/biased%2==0/biased%2==1/' "$digits" > "$work/wrong.cl"
reject 'proof-required RealRootSource' "$work/wrong.cl"
sed '/^proc realRootPair /,/^}/s/weight%4/weight%3/' "$digits" > "$work/wrong.cl"
reject 'proof-required RealRootPair' "$work/wrong.cl"
sed '/^proc realRootDigit /,/^}/s/tail>4/tail>=4/' "$digits" > "$work/wrong.cl"
reject 'proof-required RealRootDigit' "$work/wrong.cl"
native "$seed" graph "$project" > "$work/g.json"
native "$seed" source "$work/g.json" > "$work/reload.cl"
native "$seed" graph "$work/reload.cl" > "$work/reload.json"
cmp "$work/g.json" "$work/reload.json"
if [ "${2-}" != --standalone ]; then
    native "$seed" context "$project" normalX radius --links > "$work/links"
fi
grep -Fq '["sqrt",' "$work/g.json"
native "$seed" contracts "$project" > "$work/contract"
printf '%s\n' "$work/normalX" | native "$seed" build "$work/g.json" normalX --strict \
    --require-contracts "$work/contract" --incremental -o "$work/first" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
if [ "${2-}" != --standalone ]; then
    grep -Fq 'native compiled=0 code_hits=2' "$work/log"
fi
grep -Fq 'incremental verified=0 proof_hits=4' "$work/log"
cmp "$work/first" "$work/normalX"
for entry in root64 root32 length; do
    native "$seed" build "$project" "$entry" --strict -o "$work/$entry"
done
for entry in facts speed guard; do
    native "$seed" build "$source" "$entry" --strict -o "$work/$entry"
done
expect 0 facts
expect 0.0 normalX 0 0
expect 0.6 normalX 3 4
expect -1.0 normalX -1000000 0
expect 5.0 length 3 -4
expect 3.0 speed 9
expect 2.0 guard 4
refuse guard 0
expect -1.0 root64 -5e-324
expect 0.0 root64 -0
expect 1.4142135623730951 root64 2
expect 2.2227587494850775e-162 root64 5e-324
expect 1.3407807929942595e154 root64 1.7976931348623157e308
expect -1.0 root32 -1
expect 1.4142135381698608 root32 2
expect 3.743392066509216e-23 root32 1.401298464324817e-45
expect 1.8446742974197923e19 root32 3.4028234663852886e38
refuse root64 nan
refuse root32 inf
bad="$work/bad.cl"
sed 's/x<0.0 ? -1.0 : sqrt(x)/sqrt(x)/g' "$project" > "$bad"
reject 'sqrt-domain' "$bad"
sed 's/x<toF32(0) ? toF32(-1) : sqrt(x)/sqrt(x)/g' "$project" > "$bad"
reject 'sqrt-domain' "$bad"
sed 's/@Meter\*Meter\//@Meter\//' "$source" > "$bad"
reject 'sqrt-unit' "$bad"
sed 's/@Meter\/Second {/@Meter {/' "$source" > "$bad"
reject 'unit-mismatch' "$bad"
sed 's/sqrt(2.0)/sqrt(2)/' "$source" > "$bad"
reject 'type sqrt' "$bad"
sed 's/sqrt(2.0)/sqrt(2.0,2.0)/' "$source" > "$bad"
reject 'arity sqrt' "$bad"
sed 's/fn speed implements/fn sqrt implements/' "$source" > "$bad"
reject 'reserved sqrt' "$bad"
sed 's/\["sqrt",/["s:sqrt",/g' "$work/g.json" > "$work/bad.json"
reject 'type s:sqrt' "$work/bad.json"
echo 'Square roots, units and guarded normalization passed'
