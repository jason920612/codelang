#!/bin/sh
# Binary32 arithmetic, array storage and proof boundaries on AMD64 and standalone ARM64.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=examples/f32.cl
source="$work/numbers.cl"
cat > "$source" <<'SOURCE'
intent Echo<i64>(x:f32) -> f32 { uses []; ensures result==x; }
fn echo implements Echo { return [x] = x; }
intent Checked<i64>(x:f64) -> f32 {
    uses [];
    ensures result==(x< -3.4028234663852886e38 || x>3.4028234663852886e38 ? toF32(0) : toF32(x));
}
fn checked implements Checked {
    return [x] = x< -3.4028234663852886e38 || x>3.4028234663852886e38 ? toF32(0) : toF32(x);
}
intent Weigh<i64>(a:f32 -1.0e18..1.0e18,b:f32 -1.0e18..1.0e18,c:f32 -1.0e18..1.0e18) -> f32 {
    uses [];
    ensures result==a*b+c;
}
fn weigh implements Weigh { return [a,b,c] = a*b+c; }
intent Cancel<i64>(a:f32 0.0..16777216.0) -> f32 {
    uses [];
    ensures result==(a+toF32(1))-a;
}
fn cancel implements Cancel { return [a] = (a+toF32(1))-a; }
intent Sign<i64>(x:f32) -> f32 { uses []; ensures result== -x; }
fn flip implements Sign { return [x] = -x; }
intent Once<i64>(x:-9223372036854775808..9223372036854775807) -> f32 {
    uses [];
    ensures result==toF32(toF64(x));
}
fn twice implements Once { return [x] = toF32(toF64(x)); }
intent Store<i64>(x:f32, slot:0..2) -> f32 {
    uses [];
    ensures result==x;
}
proc store implements Store {
    [] var data[3]:f32=0.0;
    [data,slot,x] data[slot]=x;
    [data,slot] return data[slot];
}
intent Exact<i64>(x:-16777216..16777216) -> -16777216..16777216 {
    uses [];
    ensures result==x;
}
fn exact implements Exact { return [x] = truncI64(toF32(x)); }
intent Widen<i64>(x:f32) -> f32 { uses []; ensures result==x; }
fn widen implements Widen { return [x] = toF32(toF64(x)); }
intent Facts<i64>() -> 0..0 { uses []; ensures result==0; }
proc facts implements Facts {
    [] assert toF64(toF32(0.1))==0.10000000149011612;
    [] assert toF64(toF32(16777217))==16777216.0;
    [] assert toF64(toF32(16777219))==16777220.0;
    [] assert toF64(toF32(-16777219))== -16777220.0;
    [] assert toF64(toF32(9007199791611905))==9007200328482816.0;
    [] assert toF64(toF32(toF64(9007199791611905)))==9007199254740992.0;
    [] assert toF64(toF32(7.006492321624085e-46))==0.0;
    [] assert toF64(toF32(7.006492321624087e-46))==1.401298464324817e-45;
    [] assert toF64(toF32(1.1754943508222875e-38))==1.1754943508222875e-38;
    [] assert toF64(toF32(3.4028234663852886e38))==3.4028234663852886e38;
    [] assert toF64(toF32(16777216)+toF32(1)-toF32(16777216))==0.0;
    [] assert truncI64(toF32(-1.5))== -1;
    [] return 0;
}
intent Halve<i64>(n:1..1048576, data[n]:f32) -> 1..1048576 {
    uses [];
    updates data[each]=data[each]*toF32(0.5);
    ensures result==n;
}
proc halve implements Halve {
    [] var each:0..1048576=0;
    [each,n] while (each<n)
        invariant [each,n] each<=n;
        decreases [n,each] n-each;
    {
        [data,each] data[each]=data[each]*toF32(0.5);
        [each] each=each+1;
    }
    [each] return each;
}
intent Window<i64>(n:1..1048576, x:f32) -> f32 {
    uses [Halve];
    ensures result==x*toF32(0.5);
}
proc window implements Window {
    [n] var cells[heap n]:f32=0.0;
    [cells,n,x] cells[n-1]=x;
    [halve,n,cells] var used=halve(n,cells[0,n]);
    [cells,used] return cells[used-1];
}
intent Count<i64>(n:0..2) -> 0..0 { uses []; ensures result==0; }
proc count implements Count {
    [] var i:0..2=0;
    [] var x=toF32(0);
    [i,n] while (i<n)
        invariant [i,n] i<=n;
        decreases [n,i] n-i;
    {
        [] x=toF32(1);
        [i] i=i+1;
    }
    [x] assert x>=toF32(-3.4028234663852886e38) && x<=toF32(3.4028234663852886e38);
    [] return 0;
}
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

# Check the verifier's integer conversion rules independently of the
# decimal parser. Cross every subnormal width and the normal boundary.
sed -n '/^intent SinglePattern</,/^\/\/ Unary real builtins/p' compiler/machine/real.cl > "$work/grid.cl"
for entry in singlePattern singleImage singleAdjacent; do
    native "$seed" build "$work/grid.cl" "$entry" --strict -o "$work/$entry"
done
bad="$work/bad.cl"
# Inspect both pieces of classification state. An integer result
# keeps any earlier floating use, even if it clears an old f32 tag.
sed -n '/^intent Classify(/,/^\/\/ The integer interval is exact/p' compiler/machine/real.cl > "$work/kinds.cl"
for entry in classify realConversion realCastName; do
    native "$seed" build "$work/kinds.cl" "$entry" --strict -o "$work/$entry"
done
expect '0 0 1' classify 2 1 0 0
expect '2 2 1' classify 0 0 2 1
expect '1 1 1' classify 2 0 1 1
expect '-1 2 0' classify 2 0 1 0
expect '-1 1 1' classify 1 1 2 0
# Include the normalized aliases used on a second classification pass.
# Unassigned codes and invalid operand types both return -1.
for code in $(seq 1 20); do
    for operand in 0 1 2; do
        case "$code.$operand" in
            6.0|6.2|10.2|17.1) answer=1 ;;
            7.1|7.2|19.2) answer=0 ;;
            8.0|8.1|9.0|17.2|18.2|20.0) answer=2 ;;
            *) answer=-1 ;;
        esac
        expect "$answer" realConversion "$code" "$operand"
    done
done
sed 's/floating\[0\]=kind==0 ? floating\[0\] : 1/floating[0]=kind==0 ? 0 : 1/' "$work/kinds.cl" > "$bad"
reject 'update-value floating' "$bad"
expect i:f32 realCastName toF32 0
expect toF32 realCastName toF32 1
expect s:f64 realCastName toF64 2
expect toF64 realCastName toF64 0
expect s:sqrt realCastName sqrt 2
expect sqrt realCastName sqrt 1
expect i:f32 realCastName i:f32 0
expect s:sqrt realCastName s:sqrt 2
expect s:f64 realCastName s:f64 2
sed '/^proc realConversion /,/^}/s/code==7 || code==19/code==7/' "$work/kinds.cl" > "$bad"
reject 'proof-required RealConversion' "$bad"
sed '/^proc realCastName /,/^}/s/"s:sqrt"/"sqrt"/' "$work/kinds.cl" > "$bad"
reject 'proof-required RealCastName' "$bad"

sed 's/half-1+s\/(2\*half)%2/half-1/' "$work/grid.cl" > "$bad"
reject 'proof-required SinglePattern' "$bad"
sed '/^fn singleImage /,$s/1-2\*(word\/2147483648)/1-1*(word\/2147483648)/' "$work/grid.cl" > "$bad"
reject 'proof-required SingleImage' "$bad"
sed 's/word+step : word-step/word+step : word+step/' "$work/grid.cl" > "$bad"
reject 'proof-required SingleAdjacent' "$bad"
none=9223372036854775807
for raw in -1 2139095040 2147483647 4286578688 4294967295 4294967296 "$none"; do
    expect "$none" singleImage "$raw"
done
expect 0 singleImage 0
expect 0 singleImage 2147483648
expect 0 singlePattern -3931642474694443008
expect 1 singlePattern 3931642474694443009
expect "$none" singlePattern -9223372036854775808
expect "$none" singlePattern "$none"
n=0
while [ "$n" -le 23 ]; do
    raw=$((1<<n))
    key=$(((874+n)<<52))
    mid=$((key+(1<<(51-n))))
    expect "$key" singleImage "$raw"
    expect "$((-key))" singleImage "$((2147483648+raw))"
    expect "$raw" singlePattern "$((mid-1))"
    expect "$((raw+raw%2))" singlePattern "$mid"
    expect "$((2147483648+raw+raw%2))" singlePattern "$((-mid))"
    expect "$((raw+1))" singlePattern "$((mid+1))"
    expect "$raw" singleAdjacent "$key" "$key" "$raw"
    expect "$((raw+1))" singleAdjacent "$((mid-1))" "$key" "$raw"
    expect "$((2147483648+raw+1))" singleAdjacent "$((1-mid))" "$((-key))" "$((2147483648+raw))"
    expect "$raw" singleAdjacent "$((mid+1))" "$((2*(mid-key)+key))" "$((raw+1))"
    n=$((n+1))
done
expect 2147483649 singleAdjacent -1 0 0
expect 1 singleAdjacent 1 0 0
expect "$none" singleAdjacent 0 "$none" "$none"
carry=$(((897<<52)-(1<<29)))
expect 8388607 singlePattern "$((carry-1))"
expect 8388608 singlePattern "$carry"
expect 2139095039 singlePattern 5183643170835005439
expect 4286578687 singlePattern -5183643170835005439
expect "$none" singlePattern 5183643170835005440
expect "$none" singlePattern -5183643170835005440
expect -5183643170566569984 singleImage 4286578687
echo 'Binary32 encoder, decoder, signed midpoints, neighbours and overflow checks passed'

for file in "$source" "$project"; do
    native "$seed" graph "$file" > "$work/graph.json"
    native "$seed" source "$work/graph.json" > "$work/reload.cl"
    native "$seed" graph "$work/reload.cl" > "$work/reload.json"
    cmp "$work/graph.json" "$work/reload.json"
done
grep -Fq '"output":["f32","-3.4028234663852886e38","3.4028234663852886e38"]' "$work/graph.json"
native "$seed" contracts "$project" > "$work/types"
grep -Fq '["data",["f32","-64.0","64.0","Pixel"],[2]]' "$work/types"
for entry in single address32 ratio32 vertexScale; do
    native "$seed" build "$work/graph.json" "$entry" --require-contracts "$work/types" --strict -o "$work/$entry"
done
for entry in echo checked weigh cancel flip twice store window exact widen; do
    native "$seed" build "$source" "$entry" --strict -o "$work/$entry"
done
expect 16777216 exact 16777216
expect -16777216 exact -16777216
expect -1.401298464324817e-45 widen -1.4e-45
expect 16777216.0 single 16777217
expect 16777220.0 single 16777219
expect -16777220.0 single -16777219
expect 9007200328482816.0 single 9007199791611905
expect 9007199254740992.0 twice 9007199791611905
expect -9.223372036854776e18 single -9223372036854775808
expect 9.223372036854776e18 single 9223372036854775807
expect 0.0 cancel 16777216
expect 1.0 cancel 16777215
expect 0.10999999940395355 weigh 0.1 0.1 0.1
expect 0.125 flip -0.125
expect 0.0 flip 0.0
expect -1.5 store -1.5 2
expect 0.550000011920929 window 1048576 1.1
expect '0.550000011920929 0.550000011920929 1.100000023841858' vertexScale 1.1 2.2 0.5
expect 1.7777777910232544 ratio32 1920 1080
expect 540 address32 1920 1080 0.5
expect 1919 address32 1920 1080 2.0
expect 0 address32 1 16384 16384
expect 0.0 echo -5e-324
expect 0.0 echo 7.006492321624085e-46
expect 1.401298464324817e-45 echo 7.006492321624087e-46
expect -1.401298464324817e-45 echo -1.4e-45
expect 1.1754943508222875e-38 echo 1.1754943508222875e-38
expect 3.4028234663852886e38 echo 3.4028234663852886e38
# Text is read as binary64 and narrowed. This is an exact binary64 midpoint.
expect 1.0 echo 1.0000000596046448
expect 0.0 checked 1.0e300
expect -1.5 checked -1.5
for invalid in 3.5e38 -3.5e38 NaN inf -inf 1.8e308; do refuse echo "$invalid"; done
refuse vertexScale 100 1.0 0.5

sed 's/-16777216\.\.16777216/-16777216..16777217/g' "$source" > "$bad"
reject 'proof-required Exact' "$bad"
cat > "$bad" <<'SOURCE'
intent Large<i64>(x:f64) -> f32 { uses []; ensures result==toF32(x); }
fn large implements Large { return [x] = toF32(x); }
SOURCE
reject 'overflow cannot prove finite f32 result' "$bad"
cat > "$bad" <<'SOURCE'
intent Large<i64>(x:f32) -> f32 { uses []; ensures result==x+x; }
fn large implements Large { return [x] = x+x; }
SOURCE
reject 'overflow cannot prove finite f32 result' "$bad"
cat > "$bad" <<'SOURCE'
intent Tiny<i64>(x:f32 -1.0..1.0) -> f32 { uses []; ensures result==x/toF32(1.0e-46); }
fn tiny implements Tiny { return [x] = x/toF32(1.0e-46); }
SOURCE
reject 'division-by-zero f32 divisor' "$bad"
cat > "$bad" <<'SOURCE'
intent Mixed<i64>(x:f32) -> f32 { uses []; ensures result==x; }
fn mixed implements Mixed { return [x] = x+0.0; }
SOURCE
reject 'type ' "$bad"
sed 's/scale:f32/scale:/' "$project" > "$bad"
reject 'type ' "$bad"
sed 's/0.0\.\.1.0/0.0..3.5e38/' "$project" > "$bad"
reject 'f32-range' "$bad"
sed 's/var cells\[heap n\]:f32/var cells[heap n]:-3.4028234663852886e38..3.4028234663852886e38/' "$source" > "$bad"
reject 'type ' "$bad"
sed 's/var x=toF32(0);/var x:f32=toF32(0);/' "$source" > "$work/explicit.cl"
native "$seed" graph "$work/explicit.cl" > "$work/a"
native "$seed" graph "$source" > "$work/b"
cmp "$work/a" "$work/b"

# A widened key between adjacent binary32 values is not a valid witness.
cat > "$work/gap.cl" <<'SOURCE'
intent Gap<i64>(x:f32 1.0..2.0) -> f32 {
    uses [];
    requires x>toF32(1) && x<toF32(1.0000001192092896);
    ensures result==x;
}
fn gap implements Gap { return [x] = x; }
SOURCE
reject 'domain-unproved Gap' "$work/gap.cl"
sed 's/toF32(1.0000001192092896)/toF32(2)/' "$work/gap.cl" > "$work/open.cl"
native "$seed" build "$work/open.cl" gap --strict -o "$work/gap"
expect 1.5 gap 1.5
refuse gap 1
refuse gap 2
sed 's/x:f32/x[1]:f32/;s/x>/x[0]>/;s/x</x[0]</;s/==x;/==x[0];/;s/= x;/= x[0];/' "$work/gap.cl" > "$bad"
reject 'domain-unproved Gap' "$bad"
profile=${2-amd64}
# Changing only the signature switches the operation and invalidates both
# caches. No source spelling in the body distinguishes the two additions.
write_input() {
    cat > "$work/change.cl" <<SOURCE
intent Add<i64>(x:$1 0.0..16777216.0, y:$1 0.0..1.0) -> $1 0.0..16777218.0 {
    uses [];
    ensures result==x+y;
}
fn add implements Add { return [x,y] = x+y; }
SOURCE
}
round() {
    prefix=$1
    changed=$2
    expected=$3
    if [ "$prefix" != first ]; then printf '%s\n' "$work/$prefix" >&3; fi
    counts=
    while IFS= read -r line <&4; do
        case "$line" in
            native*) counts=$line ;;
            "incremental verified=$changed proof_hits=$((1-changed)) "*)
                # The standalone Apple Silicon driver caches proofs only.
                if [ "$profile" != --standalone ]; then
                    test "$counts" = "native compiled=$changed code_hits=$((1-changed))"
                fi
                expect "$expected" "$prefix" 16777216 1
                return ;;
            incremental*) echo "$line" >&2; exit 1 ;;
        esac
    done
    exit 1
}
write_input f32
mkfifo "$work/request" "$work/reply"
native "$seed" build "$work/change.cl" add --strict --incremental -o "$work/first" \
    < "$work/request" 2> "$work/reply" &
pid=$!
exec 3>"$work/request" 4<"$work/reply"
round first 1 16777216.0
round hit 0 16777216.0
write_input ''
round wide 1 16777217.0
write_input f32
round again 1 16777216.0
exec 3>&-
wait "$pid"
exec 4<&-
echo 'Binary32 rounding, arrays, conversion boundaries, domain and incremental checks passed'
