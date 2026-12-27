#!/bin/sh
# Checked unsigned words and binary32 representations.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
app=examples/word.cl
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
native "$seed" source "$work/g.json" > "$work/words.cl"
native "$seed" graph "$work/words.cl" > "$work/back.json"
cmp "$work/g.json" "$work/back.json"
grep -Fq '0..4294967295' "$work/words.cl"
grep -Fq '0..65535' "$work/words.cl"
grep -Fq '0..255' "$work/words.cl"
native "$seed" contracts "$app" > "$work/contract"
printf '%s\n' "$work/roundWord" | native "$seed" build "$work/g.json" roundWord --strict \
    --require-contracts "$work/contract" --incremental -o "$work/cold" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
cmp "$work/cold" "$work/roundWord"
grep -Fq 'incremental verified=0 proof_hits=6' "$work/log"
grep -Fq 'native compiled=0 code_hits=1' "$work/log"
for entry in decode encode canonical roundFloat little16; do
    native "$seed" build "$app" "$entry" --strict -o "$work/$entry"
done
expect 65535 little16 255 255
expect 4660 little16 52 18
refuse little16 256 255
refuse little16 -1 255
for word in 2139095040 2139095041 2143289344 2147483647 4286578688 4290772992 4294967295; do
    expect 0 canonical "$word"
    refuse decode "$word"
    refuse roundWord "$word"
done
refuse decode -1
refuse decode 4294967296
refuse roundWord 2147483648
expect 0 canonical 2147483648
expect 0.0 decode 2147483648
expect 0 encode -0.0
expect -1.0 roundFloat -1
expect 1.401298464324817e-45 roundFloat 1e-45

# Compare finite bit fields and their widened values in the verifier
# as well as the generated executable. Do not compare decimal formats.
cat > "$work/keys.cl" <<'SOURCE'
intent Keys<i64>() -> 1..1 { uses []; ensures result==1; }
proc keys implements Keys {
    [] assert toF64(fromBitsF32(0))==0.0 && f32Bits(toF32(0.0))==0;
    [] assert toF64(fromBitsF32(2147483648))==0.0 && f32Bits(toF32(0.0))==0;
    [] assert toF64(fromBitsF32(1))==1.401298464324817e-45 && f32Bits(toF32(1.401298464324817e-45))==1;
    [] assert toF64(fromBitsF32(2147483649))==-1.401298464324817e-45 && f32Bits(toF32(-1.401298464324817e-45))==2147483649;
    [] assert toF64(fromBitsF32(2))==2.802596928649634e-45 && f32Bits(toF32(2.802596928649634e-45))==2;
    [] assert toF64(fromBitsF32(2147483650))==-2.802596928649634e-45 && f32Bits(toF32(-2.802596928649634e-45))==2147483650;
    [] assert toF64(fromBitsF32(3))==4.203895392974451e-45 && f32Bits(toF32(4.203895392974451e-45))==3;
    [] assert toF64(fromBitsF32(2147483651))==-4.203895392974451e-45 && f32Bits(toF32(-4.203895392974451e-45))==2147483651;
    [] assert toF64(fromBitsF32(4194303))==5.877470352812973e-39 && f32Bits(toF32(5.877470352812973e-39))==4194303;
    [] assert toF64(fromBitsF32(2151677951))==-5.877470352812973e-39 && f32Bits(toF32(-5.877470352812973e-39))==2151677951;
    [] assert toF64(fromBitsF32(4194304))==5.877471754111438e-39 && f32Bits(toF32(5.877471754111438e-39))==4194304;
    [] assert toF64(fromBitsF32(2151677952))==-5.877471754111438e-39 && f32Bits(toF32(-5.877471754111438e-39))==2151677952;
    [] assert toF64(fromBitsF32(8388607))==1.1754942106924411e-38 && f32Bits(toF32(1.1754942106924411e-38))==8388607;
    [] assert toF64(fromBitsF32(2155872255))==-1.1754942106924411e-38 && f32Bits(toF32(-1.1754942106924411e-38))==2155872255;
    [] assert toF64(fromBitsF32(8388608))==1.1754943508222875e-38 && f32Bits(toF32(1.1754943508222875e-38))==8388608;
    [] assert toF64(fromBitsF32(2155872256))==-1.1754943508222875e-38 && f32Bits(toF32(-1.1754943508222875e-38))==2155872256;
    [] assert toF64(fromBitsF32(8388609))==1.175494490952134e-38 && f32Bits(toF32(1.175494490952134e-38))==8388609;
    [] assert toF64(fromBitsF32(2155872257))==-1.175494490952134e-38 && f32Bits(toF32(-1.175494490952134e-38))==2155872257;
    [] assert toF64(fromBitsF32(1036831949))==0.10000000149011612 && f32Bits(toF32(0.10000000149011612))==1036831949;
    [] assert toF64(fromBitsF32(3184315597))==-0.10000000149011612 && f32Bits(toF32(-0.10000000149011612))==3184315597;
    [] assert toF64(fromBitsF32(1065353215))==0.9999999403953552 && f32Bits(toF32(0.9999999403953552))==1065353215;
    [] assert toF64(fromBitsF32(3212836863))==-0.9999999403953552 && f32Bits(toF32(-0.9999999403953552))==3212836863;
    [] assert toF64(fromBitsF32(1065353216))==1.0 && f32Bits(toF32(1.0))==1065353216;
    [] assert toF64(fromBitsF32(3212836864))==-1.0 && f32Bits(toF32(-1.0))==3212836864;
    [] assert toF64(fromBitsF32(1065353217))==1.0000001192092896 && f32Bits(toF32(1.0000001192092896))==1065353217;
    [] assert toF64(fromBitsF32(3212836865))==-1.0000001192092896 && f32Bits(toF32(-1.0000001192092896))==3212836865;
    [] assert toF64(fromBitsF32(1075838976))==2.5 && f32Bits(toF32(2.5))==1075838976;
    [] assert toF64(fromBitsF32(3223322624))==-2.5 && f32Bits(toF32(-2.5))==3223322624;
    [] assert toF64(fromBitsF32(2139095038))==3.4028232635611926e38 && f32Bits(toF32(3.4028232635611926e38))==2139095038;
    [] assert toF64(fromBitsF32(4286578686))==-3.4028232635611926e38 && f32Bits(toF32(-3.4028232635611926e38))==4286578686;
    [] assert toF64(fromBitsF32(2139095039))==3.4028234663852886e38 && f32Bits(toF32(3.4028234663852886e38))==2139095039;
    [] assert toF64(fromBitsF32(4286578687))==-3.4028234663852886e38 && f32Bits(toF32(-3.4028234663852886e38))==4286578687;
    [] return 1;
}
intent Negative<i64>(x:f32 -1.0..-0.5) -> 3204448256..3212836864 {
    uses [];
    ensures result==f32Bits(x);
}
fn negative implements Negative { return [x] = f32Bits(x); }
intent Both<i64>(x:f32 -1.0..1.0) -> 0..3212836864 {
    uses [];
    ensures result==f32Bits(x);
}
fn both implements Both { return [x] = f32Bits(x); }
intent Guard<i64>(x:u32) -> f32 0.0..1.0 {
    uses [];
    requires x<=1065353216 && fromBitsF32(x)>=toF32(0);
    ensures result==fromBitsF32(x);
}
fn guard implements Guard { return [x] = fromBitsF32(x); }
SOURCE
native "$seed" build "$work/keys.cl" keys --strict -o "$work/keys"
expect 1 keys
native "$seed" build "$work/keys.cl" guard --strict -o "$work/guard"
expect 1.0 guard 1065353216
refuse guard 4294967295
for word in 1 8388607 8388608 1036831949 1065353216 2139095039 2147483649 3212836864 4286578687; do
    expect 1 canonical "$word"
    expect "$word" roundWord "$word"
    expect "$word" encode "$(native "$work/decode" "$word")"
done

cat > "$work/schema.clproj" <<'SOURCE'
project modules [ Pixels "schema.cl" uses [] exports [channel] ];
record Entry(index:u16, red:u8, raw:u32);
SOURCE
cat > "$work/schema.cl" <<'SOURCE'
intent Channel<i64>(item:Entry) -> u8 { uses []; ensures result==item.red; }
proc channel implements Channel {
    [item.red] var shade:u8=item.red;
    [shade] return shade;
}
SOURCE
native "$seed" build "$work/schema.clproj" channel --strict --separate -o "$work/channel"
expect 255 channel 65535 255 4294967295
refuse channel 65536 255 0
sed 's/record Entry/record u16/' "$work/schema.clproj" > "$work/bad.clproj"
reject 'record-name u16' "$work/bad.clproj"

bad="$work/bad.cl"
sed 's/ -> u16 {/ -> u8 {/' "$app" > "$bad"
reject 'output-range little16' "$bad"
sed 's/word>2147483648/word>=2147483648/g' "$app" > "$bad"
reject 'proof-required RoundWord' "$bad"
sed '/requires word<=2139095039 || word>=2147483648/d' "$app" > "$bad"
reject 'f32-encoding' "$bad"
sed 's/word<=2139095039/word<=2139095040/g' "$app" > "$bad"
reject 'f32-encoding' "$bad"
sed 's/..4286578687/<=4286578688/g' "$app" > "$bad"
reject 'f32-encoding' "$bad"
sed 's/x:f32/x:f64/g' "$app" > "$bad"
reject 'type f32Bits' "$bad"
sed 's/return \[word\] = fromBitsF32(word);/return [word] = fromBitsF32(toF64(word));/' "$app" > "$bad"
reject 'type fromBitsF32' "$bad"
echo 'AMD64 unsigned ranges, binary32 key conversions and invalid encodings passed'
