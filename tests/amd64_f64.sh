#!/bin/sh
# Binary64 and ordered lanes on AMD64 and standalone ARM64. Expectations are the
# IEEE 754 results of the same expressions, rounded to nearest, ties to even.
# Compiler invocations and generated programs have no PATH.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
count=0
build() {
    count=$((count+1))
    program=$work/program$count
    native "$seed" build "$@" --strict -o "$program" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
}
expect() {
    wanted=$1
    shift
    actual=$(native "$program" "$@" | tr '\n' ' ')
    if [ "$actual" != "$wanted " ]; then
        echo "Expected '$wanted' but got '$actual' for $*" >&2
        exit 1
    fi
}
refuse() {
    status=0
    native "$program" "$@" > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != 2 ] || [ -s "$work/out" ]; then
        echo "Expected status 2 without output for $*, got $status" >&2
        exit 1
    fi
}
reject_file() {
    error=$1
    shift
    status=0
    native "$seed" check "$@" --strict > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$error" "$work/err"; then
        cat "$work/err" >&2
        echo "Expected $error, status $status" >&2
        exit 1
    fi
}
reject() {
    count=$((count+1))
    cat > "$work/case$count.cl"
    reject_file "$1" "$work/case$count.cl"
}

# Scalar arithmetic, comparison and the two output spellings.
build examples/f64.cl tenths
expect 0.30000000000000004
build examples/f64.cl mix
expect 1.5 1.0 3.0 0.25
expect 0.2 0.1 0.2 1.0
expect -10.0 -10 10 0
refuse 1.0 3.0 1.5
refuse 1.0 3.0
refuse 1.0 3.0 x
refuse 1.0 3.0 0x1p-1
refuse 1.0 3.0 nan
build examples/f64.cl clamp
expect 0.0 -2.5
expect 0.0 -0.0
expect 1.0 1.7976931348623157e308
expect 0.75 0.75
expect 5.0e-324 4.9e-324
refuse 1.8e308
refuse 1.7976931348623159e308
build examples/f64.cl speed
expect 10.438413361169102 100 9.58
expect 1000000000.0 1e6 0.001
refuse 100 0.0009

# Decimal input is correctly rounded and output is the shortest spelling
# that reads back as the same value.
cat > "$work/same.cl" <<'SOURCE'
intent Same<i64>(x: f64) -> f64 { uses []; ensures result == x; }
fn same implements Same { return [x] = x; }
intent Round<i64>(a: -1.0e150..1.0e150, b: -1.0e150..1.0e150, c: -1.0e150..1.0e150) -> f64 {
    uses [];
    ensures result == a * b + c;
}
fn round implements Round { return [a,b,c] = a * b + c; }
intent Ratio<i64>(a: -1.0e150..1.0e150, b: 1.0e-150..1.0e150) -> f64 {
    uses [];
    ensures result == -a / b;
}
fn ratio implements Ratio { return [a,b] = -a / b; }
SOURCE
build "$work/same.cl" same
expect 9007199254740992.0 9007199254740993
expect 9007199254740996.0 9007199254740995
expect 1.0e-323 0.1e-322
expect 2.225073858507201e-308 2.2250738585072011e-308
expect 1.2345678901234568e17 123456789012345678
expect 1.0e16 10000000000000000
expect 0.00001 1e-5
expect -0.1 -0.100000000000000006
expect 1.0e21 1000000000000000000000
expect 123456.789 123456.789
expect 1.0e-7 0.0000001
# The 10000th fractional digit exactly cancels a decimal exponent of 10000.
tiny=$(printf '0.%09999d1' 0)
expect 1.0 "${tiny}e10000"
refuse "${tiny}e100000"
# Source constants must use the same exponent rule as the runtime.
reject 'f64-literal' <<SOURCE
intent Huge<i64>() -> f64 { uses []; ensures result==1.0; }
fn huge implements Huge { return [] = ${tiny}e100000; }
SOURCE
# An overflowing run of digits may still be the prefix of a finite
# decimal. A range delimiter and an integer-only field cannot make it real.
huge=$(printf '1%010000d' 0)
cat > "$work/prefix.cl" <<SOURCE
intent Prefix<i64>() -> -${huge}.0e-10000..${huge}.0e-10000 { uses []; ensures result== -1.0; }
fn prefix implements Prefix { return [] = -${huge}.0e-10000; }
intent Limit<i64>() -> -9223372036854775808..9223372036854775807 {
    uses []; ensures result== -9223372036854775808;
}
fn limitValue implements Limit { return [] = -9223372036854775808; }
intent Fraction<i64>() -> -0.5..0.5 { uses []; ensures result== -0.25; }
fn fraction implements Fraction { return [] = -0.25; }
SOURCE
native "$seed" graph "$work/prefix.cl" > "$work/prefix.json"
native "$seed" graph "$work/prefix.json" | cmp - "$work/prefix.json"
build "$work/prefix.json" prefix
expect -1.0
build "$work/prefix.json" limitValue
expect -9223372036854775808
build "$work/prefix.json" fraction
expect -0.25
sed 's/"-9223372036854775808"/"-9223372036854775809"/g' "$work/prefix.json" > "$work/outside.json"
reject_file 'range' "$work/outside.json"
sed 's/"-0.25"/"-.25"/g' "$work/prefix.json" > "$work/missing.json"
reject_file 'range' "$work/missing.json"
reject 'range' <<'SOURCE'
intent Invalid<i64>(v[2.0]:0..1) -> 0..0 { uses []; ensures result==0; }
fn invalid implements Invalid { return [] = 0; }
SOURCE
raw_error=':2: type f64 in unverified definition'
if [ "${2-}" = --standalone ]; then raw_error='reference-checked-only unverified'; fi
reject "$raw_error" <<'SOURCE'
unverified proc bad() uses [] {
    [] return -
        1.0e999;
}
SOURCE
# Graph integers require quotes exactly outside the 53-bit safe interval.
# A decimal exponent needs a digit even after an explicit sign.
cat > "$work/number.cl" <<'SOURCE'
intent Quoted<i64>() -> -9007199254740991..9007199254740992 { uses []; ensures result==9007199254740992; }
fn quoted implements Quoted { return [] = 9007199254740992; }
intent Hundreds<i64>() -> f64 { uses []; ensures result==100.0; }
fn hundreds implements Hundreds { return [] = 1.0e+00002; }
SOURCE
native "$seed" graph "$work/number.cl" > "$work/number.json"
native "$seed" graph "$work/number.json" | cmp - "$work/number.json"
build "$work/number.json" hundreds
expect 100.0
for edit in 's/"9007199254740992"/9007199254740992/g' 's/-9007199254740991/"-9007199254740991"/' 's/-9007199254740991/-0/' 's/-9007199254740991/01/'; do
    sed "$edit" "$work/number.json" > "$work/noncanonical.json"
    reject_file 'range' "$work/noncanonical.json"
done
for exp in e e+ E- e1000000000000000000000 e-1000000000000000000000; do
    sed "s/1[.]0e+00002/1.0$exp/" "$work/number.json" > "$work/exponent.json"
    reject_file 'f64-literal' "$work/exponent.json"
done
# A long, valid source decimal still fits the quoted graph representation.
cat > "$work/long.cl" <<SOURCE
intent Long<i64>() -> -${tiny}e10000..${tiny}e10000 { uses []; ensures result==-1.0; }
fn long implements Long { return [] = -${tiny}e10000; }
intent Significant<i64>() -> 0.0..2.0 { uses []; ensures result==1.23456789012345678; }
fn significant implements Significant { return [] = 1.2345678901234567800000; }
SOURCE
native "$seed" graph "$work/long.cl" > "$work/long.json"
native "$seed" source "$work/long.json" > "$work/roundtrip.cl"
native "$seed" graph "$work/roundtrip.cl" > "$work/roundtrip.json"
cmp "$work/long.json" "$work/roundtrip.json"
build "$work/long.json" long
expect -1.0
reject 'f64-literal' <<'SOURCE'
intent TooPrecise<i64>() -> f64 { uses []; ensures result==1.0; }
fn tooPrecise implements TooPrecise { return [] = 1.23456789012345678001; }
SOURCE
# A nonzero decimal stays finite and nonzero, with at most 18 significant digits.
refuse 1e-400
refuse 2.4e-324
refuse 1234567890123456789
build "$work/same.cl" round
expect 1.0 0.1 3.0 0.7
expect 434.99999999999994 4.35 100 0
expect -0.9100000000000001 -1.1 1.1 0.3
expect 0.0 5e-324 0.5 0
build "$work/same.cl" ratio
expect -0.8333333333333334 2.5 3.0
expect 0.0 0 3.0
expect 9.999999999999999e299 -1e150 1e-150

# Exact singleton contracts exercise the compiler's rounding and the
# generated SSE2 instructions independently at the same boundaries.
cat > "$work/boundary.cl" <<'SOURCE'
// Half-way cases spanning zero, subnormals, normal bins, and carry.
intent EvenDown<i64>() -> 1.0..1.0 { uses []; ensures result==1.0; }
fn evenDown implements EvenDown { return [] = 1.0+1.1102230246251565e-16; }
intent EvenUp<i64>() -> 1.0000000000000004..1.0000000000000004 { uses []; ensures result==1.0000000000000004; }
fn evenUp implements EvenUp { return [] = 1.0000000000000002+1.1102230246251565e-16; }
intent Carry<i64>() -> 2.0..2.0 { uses []; ensures result==2.0; }
fn carry implements Carry { return [] = 1.9999999999999998+1.1102230246251565e-16; }
intent Under<i64>() -> 0.0..0.0 { uses []; ensures result==0.0; }
fn under implements Under { return [] = 5.0e-324/2.0; }
intent Tiny<i64>() -> 1.0e-323..1.0e-323 { uses []; ensures result==1.0e-323; }
fn tiny implements Tiny { return [] = 1.5e-323/2.0; }
intent Normal<i64>() -> 2.2250738585072014e-308..2.2250738585072014e-308 {
    uses []; ensures result==2.2250738585072014e-308;
}
fn normal implements Normal { return [] = 2.225073858507201e-308+5.0e-324; }
// Keep the discarded bit on a negative addend and on a smaller
// left operand. Adjacent values across the normal boundary cancel
// down to the least negative subnormal. The last gap is 2045.
intent NegativeTail<i64>() -> f64 { uses []; ensures result== -1.0000000000000002; }
fn negativeTail implements NegativeTail { return [] = -1.0-1.1102230246251568e-16; }
intent ReverseGap<i64>() -> f64 { uses []; ensures result== -0.9999999999999999; }
fn reverseGap implements ReverseGap { return [] = 5.551115123125784e-17-1.0; }
intent CancelLow<i64>() -> f64 { uses []; ensures result== -5.0e-324; }
fn cancelLow implements CancelLow { return [] = -2.2250738585072014e-308+2.225073858507201e-308; }
intent MaxGap<i64>() -> f64 { uses []; ensures result== -1.7976931348623157e308; }
fn maxGap implements MaxGap { return [] = 5.0e-324-1.7976931348623157e308; }
// Ties of opposite parity, then just above the second midpoint.
intent ProductUp<i64>() -> 1.5000000000000004..1.5000000000000004 {
    uses []; ensures result==1.5000000000000004;
}
fn productUp implements ProductUp { return [] = 1.0000000000000002*1.5; }
intent ProductDown<i64>() -> 1.5000000000000009..1.5000000000000009 {
    uses []; ensures result==1.5000000000000009;
}
fn productDown implements ProductDown { return [] = 1.0000000000000007*1.5; }
intent ProductTail<i64>() -> 1.5000000000000013..1.5000000000000013 {
    uses []; ensures result==1.5000000000000013;
}
fn productTail implements ProductTail { return [] = 1.0000000000000007*1.5000000000000002; }
// The least subnormal needs all 52 normalizing shifts. The last
// quotient is just above the midpoint between zero and that value.
intent MixedProduct<i64>() -> f64 { uses []; ensures result== -8.881784197001251e-16; }
fn mixedProduct implements MixedProduct { return [] = -5.0e-324*1.7976931348623157e308; }
intent TinyRatio<i64>() -> f64 { uses []; ensures result==0.3333333333333333; }
fn tinyRatio implements TinyRatio { return [] = 5.0e-324/1.5e-323; }
intent WideRatio<i64>() -> f64 { uses []; ensures result== -5.562684646268003e-309; }
fn wideRatio implements WideRatio { return [] = -1.0000000000000002/1.7976931348623157e308; }
intent QuotientTail<i64>() -> f64 { uses []; ensures result==5.0e-324; }
fn quotientTail implements QuotientTail { return [] = 5.0e-324/1.9999999999999998; }
SOURCE
# Both ...08 and ...09 denote the even result. The CLI prints the lower spelling.
for pair in evenDown:1.0 evenUp:1.0000000000000004 carry:2.0 under:0.0 tiny:1.0e-323 normal:2.2250738585072014e-308 \
    negativeTail:-1.0000000000000002 reverseGap:-0.9999999999999999 \
    cancelLow:-5.0e-324 maxGap:-1.7976931348623157e308 \
    productUp:1.5000000000000004 productDown:1.5000000000000008 productTail:1.5000000000000013 \
    mixedProduct:-8.881784197001251e-16 tinyRatio:0.3333333333333333 \
    wideRatio:-5.562684646268003e-309 quotientTail:5.0e-324; do
    build "$work/boundary.cl" "${pair%:*}"
    expect "${pair#*:}"
done

# Identical values can form squares. Equal ranges alone cannot.
build examples/float_bounds.cl lengthSquared
expect 25.0 -3 4 0
expect 300.0 10 -10 10
expect 0.0 5.0e-324 -5.0e-324 0
build examples/float_bounds.cl within
expect 1 5.0e-324 0 5.0e-324
expect 0 5.0e-324 0 0
expect 1 0.30000000000000004 0.3 6.0e-17
expect 0 0.30000000000000004 0.3 5.0e-17
build examples/float_bounds.cl shift
expect 1.01 1
expect -0.99 -1
native "$seed" check examples/float_tolerance.cl > "$work/out"
grep -Fq 'RELATION approx' "$work/out"
reject_file 'unique-intent-required Approx' examples/float_tolerance.cl
sed 's/0\.001/0.0008/g' examples/float_tolerance.cl > "$work/narrow.cl"
status=0
native "$seed" check "$work/narrow.cl" > "$work/out" 2> "$work/err" || status=$?
test "$status" = 1
grep -Fq 'postcondition Approx' "$work/err"
cat > "$work/cancel.cl" <<'SOURCE'
intent Cancel<i64>(x:f64) -> 0.0..0.0 { uses []; ensures result==0.0; }
fn cancel implements Cancel { return [x] = x-x; }
intent TinyStep<i64>(x:-1.0e-323..1.0e-323) -> -1.0e-323..1.5e-323 {
    uses []; ensures result==x+5.0e-324 && result-x==5.0e-324;
}
fn tinyStep implements TinyStep { return [x] = x+5.0e-324; }
// The rounded difference loses the -1.0 endpoint at t=1.
intent Beyond<i64>(t:0.0..1.0) -> -1.0e16..0.0 {
    uses []; ensures result==-1.0e16+(-1.0-(-1.0e16))*t;
}
fn beyond implements Beyond { return [t] = -1.0e16+(-1.0-(-1.0e16))*t; }
SOURCE
build "$work/cancel.cl" cancel
expect 0.0 1.7976931348623157e308
build "$work/cancel.cl" tinyStep
expect 0.0 -5.0e-324
expect 1.5e-323 1.0e-323
build "$work/cancel.cl" beyond
expect 0.0 1
sed 's/-1\.0e16\.\.0\.0/-1.0e16..-1.0/' "$work/cancel.cl" > "$work/too-tight.cl"
reject_file 'output-range beyond' "$work/too-tight.cl"
reject 'output-range product' <<'SOURCE'
intent Product<i64>(x:-1.0..1.0,y:-1.0..1.0) -> 0.0..1.0 { uses []; ensures result==x*y; }
fn product implements Product { return [x,y] = x*y; }
SOURCE
reject 'output-range extrapolate' <<'SOURCE'
intent Extrapolate<i64>(a:0.0..1.0,b:0.0..1.0,t:0.0..2.0) -> -0.1..1.1 {
    uses []; ensures result==a+(b-a)*t;
}
fn extrapolate implements Extrapolate { return [a,b,t] = a+(b-a)*t; }
SOURCE
reject 'output-range unrelated' <<'SOURCE'
intent Unrelated<i64>(a:0.0..1.0,b:0.0..1.0,c:0.0..1.0,t:0.0..1.0) -> -0.1..1.1 {
    uses []; ensures result==a+(b-c)*t;
}
fn unrelated implements Unrelated { return [a,b,c,t] = a+(b-c)*t; }
SOURCE
reject 'proof-required Wrong' <<'SOURCE'
intent Wrong<i64>(x:1.0..2.0) -> -4.0..4.0 { uses []; ensures result==x; }
fn wrong implements Wrong { return [x] = (x+1.0e16)-1.0e16; }
SOURCE
reject 'overflow cannot prove finite f64 result' <<'SOURCE'
intent A<i64>(x:f64) -> f64 { uses []; ensures result==0.0; }
fn a implements A { return [x] = (x*x)-(x*x); }
SOURCE
reject 'overflow cannot prove finite f64 result' <<'SOURCE'
intent A<i64>(x:f64,y:f64) -> f64 { uses []; ensures result==x; }
fn a implements A { return [x,y] = x+(y-x)*0.0; }
SOURCE
# An off-diagonal product alone can overflow.
reject 'overflow cannot prove finite f64 result' <<'SOURCE'
intent A<i64>(x:-1.0e308..1.0, y:-1.0..2.0) -> f64 { uses []; ensures result==x*y; }
fn a implements A { return [x,y] = x*y; }
SOURCE

# Vector statements expand into separate checked lanes. On AMD64 pairs
# of binary64 lanes use packed instructions with identical results.
build examples/vectors.cl axpy
expect '0 10.990000000000002 0.43000000000000005 1.275 2.117582368135751e-22' \
    0.1 99.9 3.3 -7.25 1e-5 1.0 0.1 2.0 -1e-6 0 0 0 0
build examples/vectors.cl dot
expect 9.375 1 2 3 4 0.5 0.25 0.125 2
build examples/vectors.cl halve
expect '0 4 -3 500 -500' 9 -7 1000 -1000
build examples/vectors.cl decay
expect '0 0.1 0.25 -0.30000000000000004 102.4' 1 2.5 -3 1024 0.1

# The first store changes the second lane's destination, repeated source,
# or source slice base. Each must be recomputed after the write to v[0].
cat > "$work/ordered.cl" <<'SOURCE'
intent Destination<i64>() -> 1.0..1.0 { uses []; ensures result == 1.0; }
proc destination implements Destination {
    [] var v[3]: 0.0..1.0 = 0.0;
    [v] v[(v[0] == 0.0 ? 0 : 1),2] = 1.0;
    [v] return v[2];
}
intent Broadcast<i64>(x[2]: 1.0..2.0) -> 1.0..2.0 { uses []; ensures result == x[1]; }
proc broadcast implements Broadcast {
    [] var v[2]: 0.0..2.0 = 0.0;
    [v,x] v[0,2] = x[v[0] == 0.0 ? 0 : 1];
    [v] return v[1];
}
intent Source<i64>(x[3]: 1.0..3.0) -> 1.0..3.0 { uses []; ensures result == x[2]; }
proc source implements Source {
    [] var v[2]: 0.0..3.0 = 0.0;
    [v,x] v[0,2] = x[(v[0] == 0.0 ? 0 : 1),2];
    [v] return v[1];
}
SOURCE
build "$work/ordered.cl" destination
expect 1.0
build "$work/ordered.cl" broadcast
expect 2.0 1 2
build "$work/ordered.cl" source
expect 3.0 1 2 3

if [ "${2-}" = --standalone ]; then
    echo 'Standalone binary64, decimal rounding and ordered lanes passed'
    exit 0
fi

# These bodies reuse the same expression ID in a separate compilation.
# The floating spelling from A must neither reject nor retype B's integer.
cat > "$work/pair.clproj" <<'SOURCE'
project modules [A "a.cl" uses [] exports [a], B "b.cl" uses [] exports [b]];
SOURCE
cat > "$work/a.cl" <<'SOURCE'
intent A<i64>() -> 1.0..1.0 { uses []; ensures result == 1.0; }
fn a implements A { return [] = 1.0; }
SOURCE
cat > "$work/b.cl" <<'SOURCE'
intent B() -> 0..0 { uses []; ensures result == 0; }
fn b implements B { return [] = 0; }
SOURCE
build "$work/pair.clproj" b
expect 0
build "$work/pair.clproj" b --separate
expect 0
cat > "$work/b.cl" <<'SOURCE'
intent B<i64>() -> 0.0..0.0 { uses []; ensures result == 0.0; }
fn b implements B { return [] = 0; }
SOURCE
reject_file 'type f64 value' "$work/pair.clproj"
reject_file 'type f64 value' "$work/pair.clproj" --separate

# The temporary record signature shares row one with the string parameter.
printf '%s\n' 'project ["rate.cl"]; record Rate(x:f64);' > "$work/rate.clproj"
cat > "$work/rate.cl" <<'SOURCE'
intent Echo(s:string) -> string { uses []; ensures result == s; }
fn echo implements Echo { return [s] = s; }
intent Value<i64>(r:Rate) -> f64 { uses []; ensures result == r.x; }
fn value implements Value { return [r.x] = r.x; }
SOURCE
build "$work/rate.clproj" value
expect 0.25 0.25
echo 'record f64(t:0..1);' >> "$work/rate.clproj"
reject_file 'record-name f64' "$work/rate.clproj"

# State kept between events is binary64 as well.
build examples/smooth.clproj smooth
actual=$(printf '8.0\n8\n-1000\n1e3\n0.1\n' | native "$program" 0.0 | tr '\n' ' ')
test "$actual" = '2.0 3.5 -247.375 64.46875 48.3765625 '
status=0
printf '4.0\n1e4\n' | native "$program" 0.0 > "$work/out" || status=$?
test "$status" = 2
test "$(cat "$work/out")" = 1.0

# Source and graph keep every spelling, and the expansion is a fixed point.
for name in f64 vectors smooth; do
    native "$seed" source "examples/$name.cl" > "$work/$name.cl"
    native "$seed" source "$work/$name.cl" > "$work/$name.again"
    cmp "$work/$name.cl" "$work/$name.again"
    native "$seed" graph "examples/$name.cl" > "$work/$name.json"
    native "$seed" graph "$work/$name.json" > "$work/$name.back"
    cmp "$work/$name.json" "$work/$name.back"
    native "$seed" graph "$work/$name.cl" | cmp - "$work/$name.json"
    native "$seed" check "$work/$name.json" --strict > /dev/null
done
grep -Fq 'out[3] = ((k * x[3]) + y[3]);' "$work/vectors.cl"
grep -Fq '"0.30000000000000004"' "$work/f64.json"

# Kinds never mix, and every result is proved finite and in range.
reject 'type f64 operand' <<'SOURCE'
intent A<i64>(x: 0.0..1.0, n: 0..3) -> 0.0..4.0 { uses []; ensures result == x + n; }
fn a implements A { return [x,n] = x + n; }
SOURCE
reject 'type %' <<'SOURCE'
intent A<i64>(x: 1.0..2.0) -> 0.0..4.0 { uses []; ensures result == x % x; }
fn a implements A { return [x] = x % x; }
SOURCE
reject 'type f64 index' <<'SOURCE'
intent A<i64>(v[4]: 0..9, x: 0.0..3.0) -> 0..9 { uses []; ensures result == v[x]; }
fn a implements A { return [v,x] = v[x]; }
SOURCE
# These subnormal keys are 1 and 2. They are not integer lengths.
reject 'type f64 length' <<'SOURCE'
intent Check<i64>(n: 5.0e-324..1.0e-323) -> 0..0 {
    uses [];
    ensures result==0;
}
proc checkSize implements Check {
    [n] var a[n]: 0..1 = 0;
    [a] return a[0];
}
SOURCE
# Subnormal encodings 1, 2 and 5 must not act as integer metadata.
reject 'slice-length v' <<'SOURCE'
intent Store<i64>() -> 0..9 { uses []; ensures result==3; }
proc store implements Store {
    [] var v[2]:0..9 = 0;
    [v] v[0,5.0e-324] = 3;
    [v] return v[0];
}
SOURCE
reject 'slice-length v' <<'SOURCE'
intent Sum<i64>() -> 0..9 { uses []; ensures result==0; }
proc sum implements Sum {
    [] var v[2]:0..9 = 0;
    [] var s:0..9 = 0;
    [s,v] s = s + v[0,1.0e-323];
    [s] return s;
}
SOURCE
cat > "$work/borrow.cl" <<'SOURCE'
intent First(v[1]:0..9) -> 0..9 { uses []; ensures result==v[0]; }
fn first implements First { return [v] = v[0]; }
intent Pass<i64>(a[2]:0..9) -> 0..9 { uses [First]; ensures result==a[0]; }
fn pass implements Pass { return [first,a] = first(a[0,1]); }
SOURCE
native "$seed" graph "$work/borrow.cl" > "$work/borrow.json"
sed 's/\["slice","a",0,1\]/["slice","a",0,"5.0e-324"]/' "$work/borrow.json" > "$work/bad.json"
reject_file 'slice-length a' "$work/bad.json"
sed 's/a\[0,1\]/a[0,5.0e-324]/' "$work/borrow.cl" > "$work/bad.cl"
reject_file 'slice-length a' "$work/bad.cl"

printf '%s\n' 'project ["ordinal.cl"]; enum Phase [A, B];' > "$work/ordinal.clproj"
cat > "$work/ordinal.cl" <<'SOURCE'
intent Echo<i64>(input:0.0..5.0e-324 @Phase) -> 0.0..5.0e-324 @Phase { uses []; ensures result==input; }
fn echo implements Echo { return [input] = input; }
SOURCE
reject_file 'enum-range Phase' "$work/ordinal.clproj"
cat > "$work/ordinal.cl" <<'SOURCE'
intent Code<i64>() -> 0.0..5.0e-324 @Phase { uses []; ensures result==0.0; }
fn code implements Code { return [] = 0.0; }
SOURCE
reject_file 'enum-range Phase' "$work/ordinal.clproj"
cat > "$work/ordinal.cl" <<'SOURCE'
intent Code<i64>() -> 0..0 { uses []; ensures result==0; }
fn code implements Code { let a @Phase [] = 0.0; return [a] = a==0.0 ? 0 : 0; }
SOURCE
reject_file 'enum-range Phase' "$work/ordinal.clproj"
cat > "$work/ordinal.cl" <<'SOURCE'
intent Code<i64>() -> 0..0 { uses []; ensures result==0; }
proc code implements Code { [] var a:0.0..5.0e-324 @Phase = 0.0; [] return 0; }
SOURCE
reject_file 'enum-range Phase' "$work/ordinal.clproj"
sed 's/@Phase/@Distance/g' "$work/ordinal.cl" > "$work/units.cl"
printf '%s\n' 'project ["units.cl"]; enum Phase [A, B];' > "$work/ordinal.clproj"
native "$seed" check "$work/ordinal.clproj" --strict > "$work/out"
echo 'record Entry(state:0.0..5.0e-324 @Phase);' >> "$work/ordinal.clproj"
reject_file 'enum-range Phase' "$work/ordinal.clproj"
printf '%s\n' 'project ["ordinal.cl"]; events amount(line, status) reads [stdin] writes [stdout] invariant [];' > "$work/ordinal.clproj"
cat > "$work/ordinal.cl" <<'SOURCE'
intent Amount<i64>(line:string, status:0.0..2.5e-323 @InputStatus) -> 0..0 { uses []; ensures result==0; }
fn amount implements Amount { return [] = 0; }
SOURCE
reject_file 'event-parameter status' "$work/ordinal.clproj"
reject 'type split f64' <<'SOURCE'
intent Echo<i64>(input:-1.0..1.0) -> -1.0..1.0 { uses []; ensures result==input; }
fn echo implements Echo { return [input] = input; proof { split input at 1; } }
SOURCE
reject 'lane-width slices differ' <<'SOURCE'
intent A<i64>() -> 0..9 { uses []; ensures result==3; }
proc a implements A {
    [] var v[2]:0..9 = 0;
    [] var idx[2]:0..0 = 0;
    [v,idx] v[idx[0,1],2] = 3;
    [v] return v[0];
}
SOURCE
reject 'index-range v' <<'SOURCE'
intent A<i64>() -> 0..9 { uses []; ensures result==3; }
proc a implements A {
    [] var v[2]:0..9 = 0;
    [v] v[9223372036854775807,2] = 3;
    [v] return v[0];
}
SOURCE
reject 'type f64 argument' <<'SOURCE'
intent B<i64>(x: 0.0..1.0) -> 0.0..1.0 { uses []; ensures result == x; }
fn b implements B { return [x] = x; }
intent A<i64>(n: 0..1) -> 0.0..1.0 { uses [B]; ensures result == 0.5; }
fn a implements A { return [n,b] = b(n); }
SOURCE
reject 'f64-width' <<'SOURCE'
intent A(x: 0.0..1.0) -> 0.0..1.0 { uses []; ensures result == x; }
fn a implements A { return [x] = x; }
SOURCE
reject 'range' <<'SOURCE'
intent A<i64>(x: 0..1.0) -> 0.0..1.0 { uses []; ensures result == x; }
fn a implements A { return [x] = x; }
SOURCE
reject 'f64-literal 1.0e999' <<'SOURCE'
intent A<i64>() -> f64 { uses []; ensures result == 1.0e999; }
fn a implements A { return [] = 1.0e999; }
SOURCE
reject 'f64-literal 0.1234567890123456789' <<'SOURCE'
intent A<i64>() -> f64 { uses []; ensures result == 0.1234567890123456789; }
fn a implements A { return [] = 0.1234567890123456789; }
SOURCE
reject 'overflow cannot prove finite f64 result' <<'SOURCE'
intent A<i64>(x: f64) -> f64 { uses []; ensures result == x * 2.0; }
fn a implements A { return [x] = x * 2.0; }
SOURCE
reject 'division-by-zero f64 divisor may be zero' <<'SOURCE'
intent A<i64>(x: -1.0..1.0) -> f64 { uses []; ensures result == 1.0 / x; }
fn a implements A { return [x] = 1.0 / x; }
SOURCE
reject 'output-range' <<'SOURCE'
intent A<i64>(x: 0.0..1.0) -> 0.0..1.0 { uses []; ensures result == x + 0.5; }
fn a implements A { return [x] = x + 0.5; }
SOURCE
reject 'intent-uniqueness-unproved' <<'SOURCE'
intent A<i64>(x: 0.0..1.0) -> 0.0..2.0 { uses []; ensures result + 1.0 == x + 1.0; }
fn a implements A { return [x] = x; }
SOURCE
reject 'lane-width slices differ' <<'SOURCE'
intent A<i64>(v[4]: 0..9, w[4]: 0..9) -> 0..0 {
    uses []; updates w[0] = v[0]; updates w[1] = v[1]; ensures result == 0;
}
proc a implements A { [w,v] w[0, 2] = v[0, 3]; [] return 0; }
SOURCE
reject 'update-value' <<'SOURCE'
intent A<i64>(v[2]: -1.0..1.0) -> 0..0 {
    uses []; updates v[0] = v[0] + 1.0; updates v[1] = v[1] + 1.0; ensures result == 0;
}
proc a implements A { [v] v[0, 2] = v[0, 2] + 1.0; [] return 0; }
SOURCE

# An exempt body has no kinds to check a binary64 value against.
printf '%s\n' 'unverified proc raw() uses [] { [] var x = 1.5; [] return 0; }' > "$work/raw.cl"
status=0
native "$seed" build "$work/raw.cl" raw --allow-procedures -o "$work/raw" 2> "$work/err" || status=$?
test "$status" = 1
grep -Fq 'type f64 in unverified definition' "$work/err"
test ! -e "$work/raw"
# The same rejection is required inside a nested expression, before
# lowering a numeric key as an unchecked integer.
reject 'type f64 in unverified definition' <<'SOURCE'
unverified proc raw() uses [] { [] if (1) { [] return 1+(2*3.5); } [] return 0; }
SOURCE

# Both spellings prove the same statements. The vector form allocates
# four extra nodes, moving the old "ok" offset onto the assertion's "NO".
save_source() {
    cat > "$work/save.cl" <<SOURCE
intent Save(a[2]:0..1) -> string {
    uses [];
    updates a[0] = 1;
    updates a[1] = 1;
    ensures result == "ok";
}
proc save implements Save {
    [] var z = 1;
    $1
    [] assert !("NO" != "NO");
    [] return "ok";
}
SOURCE
}
save_round() {
    program=$work/$1
    if [ "$1" != first ]; then printf '%s\n' "$program" >&3; fi
    counts=
    while IFS= read -r line <&4; do
        case "$line" in
            native*) counts=$line ;;
            "incremental verified=$3 proof_hits=$((1-$3)) "*)
                if [ "$counts" != "native compiled=$2 code_hits=$((1-$2))" ]; then
                    echo "$1 unexpected native counts '$counts'" >&2
                    return 1
                fi
                expect 'ok 1 1' 0 0
                return ;;
            incremental*) echo "$line" >&2; return 1 ;;
        esac
    done
    return 1
}
explicit='[a,z] a[0] = z; [a,z] a[1] = z;'
save_source "$explicit"
mkfifo "$work/request" "$work/reply"
native "$seed" build "$work/save.cl" save --strict --incremental -o "$work/first" \
    <"$work/request" 2>"$work/reply" &
pid=$!
exec 3>"$work/request" 4<"$work/reply"
save_round first 1 1
save_source '[a,z] a[0,2] = z;'
save_round packed 1 0
save_round unchanged 0 0
save_source "$explicit"
save_round restored 1 0
exec 3>&-
wait "$pid"
exec 4<&-
echo "AMD64 binary64 and vector statements passed"
