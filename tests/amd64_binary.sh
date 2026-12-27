#!/bin/sh
# Binary layouts, masks, complete vertex/index bytes and invalid inputs.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
app=stdlib/binary.clproj
reject() {
    message=$1
    file=$2
    code=0
    native "$seed" check "$file" --strict --separate > "$work/out" 2> "$work/err" || code=$?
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
printf '%s\n' "$work/triangleLE" | native "$seed" build "$app" triangleLE --strict --separate --incremental -o "$work/cold" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
cmp "$work/cold" "$work/triangleLE"
grep -Fq 'incremental verified=0 proof_hits=39' "$work/log"
grep -Fq 'native compiled=0 code_hits=9' "$work/log"
for f in triangleBE vertexAt recordAt fieldOffset; do
    native "$seed" build "$app" "$f" --strict --separate -o "$work/$f"
done
expect 1 triangleLE
expect 1 triangleBE
expect 36 vertexAt 4 16 4 16 0 3 2 58
expect 4 vertexAt 4 16 4 16 1 3 0 52
expect -1 vertexAt 4 16 4 16 0 3 0 51
expect -1 vertexAt 2 16 4 16 0 3 0 58
expect -1 vertexAt 4 12 4 16 0 3 0 58
expect -1 vertexAt 4 16 2 16 0 3 0 58
expect -1 vertexAt 4 16 4 12 0 3 0 58
expect -1 vertexAt 4 16 4 16 2 3 0 58
expect -1 vertexAt 4 16 4 16 0 3 3 80
expect 1048560 vertexAt 0 16 4 16 0 65536 65535 1048576
# The last record needs 12 bytes but does not require a gap at the end.
expect 36 recordAt 4 12 4 16 0 3 2 48
expect -1 recordAt 4 12 4 16 0 3 2 47
expect -1 recordAt 4 12 0 16 0 3 2 48
expect -1 recordAt 4 12 4 14 0 3 2 48
expect -1 recordAt 4 12 4 8 0 3 2 48
expect -1 recordAt 4 12 4 16 0 0 0 48
expect 8 fieldOffset 4 12 4 16 0 8 4 0
expect -1 fieldOffset 4 12 4 16 0 8 4 1
expect -1 fieldOffset 4 12 4 16 0 6 4 0
expect -1 fieldOffset 4 12 4 16 0 12 4 0
expect -1 fieldOffset 4 12 4 16 0 0 3 0
for width in 8 16 32; do
    for op in and or not xor shl shr; do
        native "$seed" build stdlib/bits.cl "$op$width" --strict -o "$work/$op$width"
    done
    top=$((1 << (width-1)))
    full=$((top*2-1))
    expect "$top" "and$width" "$full" "$top"
    expect "$full" "or$width" "$top" "$((top-1))"
    expect "$((top-1))" "not$width" "$top"
    expect "$((full-15))" "xor$width" "$full" 15
    expect "$top" "shl$width" "$full" "$((width-1))"
    expect 1 "shr$width" "$top" "$((width-1))"
    expect "$full" "shr$width" "$full" 0
    expect 0 "shl$width" "$top" 1
    refuse "shr$width" 1 "$width"
    refuse "shl$width" 1 -1
    refuse "not$width" "$((full+1))"
done
expect 1 or8 1 1
expect 305419896 and32 305419896 4294967295
expect 2863311530 xor32 1431655765 4294967295
for type in U16 U32 F32; do
    for order in LE BE; do
        for op in load store; do
            f=$op$type$order
            native "$seed" build stdlib/bytes.cl "$f" --strict -o "$work/$f"
        done
    done
done
expect 4660 loadU16LE 52 18
expect 4660 loadU16BE 18 52
expect 305419896 loadU32LE 120 86 52 18
expect 305419896 loadU32BE 18 52 86 120
expect '0 52 18' storeU16LE 4660 255 255
expect '0 18 52' storeU16BE 4660 255 255
expect '0 120 86 52 18' storeU32LE 305419896 0 0 0 0
expect '0 18 52 86 120' storeU32BE 305419896 0 0 0 0
expect '0 0 0 128 191' storeF32LE -1 0 0 0 0
expect '0 191 128 0 0' storeF32BE -1 0 0 0 0
expect '1 -1.0' loadF32LE 0 0 128 191 9
expect '1 -1.0' loadF32BE 191 128 0 0 9
expect '0 9.0' loadF32LE 0 0 0 128 9
expect '0 9.0' loadF32BE 127 128 0 0 9
expect '0 9.0' loadF32LE 1 0 192 255 9
refuse storeU16LE 65536 0 0
refuse loadU32BE 1 2 3
refuse loadU16BE 1 256
# A failed third field cannot expose a partial update to the caller.
cp stdlib/bytes.cl stdlib/layout.cl "$work"
sed -e '/    Bits /d' -e '/    Triangle /c\    Probe "probe.cl" uses [Layout] exports [probe]' "$app" > "$work/probe.clproj"
cat > "$work/probe.cl" <<'EOF'
intent Probe<i64>() -> 1..1 {
    uses [LoadVertexLE];
    ensures result==1;
}
proc probe implements Probe {
    [] var n=18;
    [] var b[18]:u8=0;
    [b] b[11]=128;
    [] var dst[3]:f32=0.0;
    [dst] dst[0]=toF32(1);
    [dst] dst[1]=toF32(2);
    [dst] dst[2]=toF32(3);
    [loadVertexLE,b,n,dst] var ok=loadVertexLE(n,b[0,n],0,dst);
    [ok,dst] assert ok==0 && dst[0]==toF32(1) && dst[1]==toF32(2) && dst[2]==toF32(3);
    [] return 1;
}
EOF
native "$seed" build "$work/probe.clproj" probe --strict --separate -o "$work/probe"
expect 1 probe
cp "$work/probe.cl" "$work/good"
for start in 1 4; do
    sed "s/,0,dst)/,$start,dst)/" "$work/good" > "$work/probe.cl"
    reject 'precondition' "$work/probe.clproj"
done
echo 'AMD64 binary layouts passed'
