#!/bin/sh
# Geometry composition and strict proof/code reuse on AMD64.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
app=stdlib/geometry.clproj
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
printf '%s\n' "$work/frame" | native "$seed" build "$app" frameExample --strict --separate \
    --incremental -o "$work/cold" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
cmp "$work/cold" "$work/frame"
grep -Fq 'incremental verified=0 proof_hits=55' "$work/log"
grep -Fq 'native compiled=0 code_hits=8' "$work/log"
expect 1 frame
for entry in identity4 mul2 mul4Row apply4 transpose3 transformPoint transformDirection composeAffine perspectiveDivide; do
    native "$seed" build stdlib/matrix.cl "$entry" --strict -o "$work/$entry"
done
for entry in inverse2 inverse3 inverseAffine; do
    native "$seed" build stdlib/inverse.cl "$entry" --strict -o "$work/$entry"
done
for entry in quatMultiply quatConjugate quatFromHalf rotate3 rigidTransform; do
    native "$seed" build "$app" "$entry" --strict --separate -o "$work/$entry"
done
expect '0 1.0 0.0 0.0 0.0 0.0 1.0 0.0 0.0 0.0 0.0 1.0 0.0 0.0 0.0 0.0 1.0' identity4 \
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
expect '0 19.0 22.0 43.0 50.0' mul2 1 2 3 4 5 6 7 8 0 0 0 0
expect '0 1.0 4.0 7.0 2.0 5.0 8.0 3.0 6.0 9.0' transpose3 1 2 3 4 5 6 7 8 9 0 0 0 0 0 0 0 0 0
expect '0 4.0 3.0 2.0 1.0' mul4Row 4 3 2 1 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0
expect '0 4.0 6.0 8.0 1.0' apply4 1 0 0 3 0 1 0 4 0 0 1 5 0 0 0 1 1 2 3 1 0 0 0 0
expect '0 0.0 -1.0 0.0 3.0 1.0 0.0 0.0 4.0 0.0 0.0 1.0 5.0' composeAffine \
    1 0 0 3 0 1 0 4 0 0 1 5 0 -1 0 0 1 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0
expect '0 3.0 5.0 5.0' transformPoint 0 -1 0 3 1 0 0 4 0 0 1 5 1 0 0 0 0 0
expect '0 0.0 1.0 0.0' transformDirection 0 -1 0 3 1 0 0 4 0 0 1 5 1 0 0 0 0 0
expect '1 1.0 -2.0 3.0' perspectiveDivide -2 4 -6 -2 0 0 0
expect '0 0.0 0.0 0.0' perspectiveDivide 1 2 3 0 1 1 1
expect '0 0.0 0.0 0.0' perspectiveDivide 1 2 3 -1e-80 1 1 1
expect '1 0.0 1.0 1.0 0.0' inverse2 0 1 1 0 0 0 0 0
expect '0 0.0 0.0 0.0 0.0' inverse2 1 2 2 4 1 1 1 1
expect '1 -24.0 18.0 5.0 20.0 -15.0 -4.0 -5.0 4.0 1.0' inverse3 1 2 3 0 1 4 5 6 0 0 0 0 0 0 0 0 0 0
expect '1 -24.0 18.0 5.0 -29.0 20.0 -15.0 -4.0 23.0 -5.0 4.0 1.0 -7.0' inverseAffine \
    1 2 3 4 0 1 4 5 5 6 0 7 0 0 0 0 0 0 0 0 0 0 0 0
expect '0 0.0 0.0 0.0 0.0 0.0 0.0 0.0 0.0 0.0 0.0 0.0 0.0' inverseAffine \
    1 0 0 3 0 1 0 4 0 0 1e-13 5 1 1 1 1 1 1 1 1 1 1 1 1
expect '0 0.0 0.0 1.0 0.0' quatMultiply 1 0 0 0 0 1 0 0 0 0 0 0
expect '0 0.0 0.0 -1.0 0.0' quatMultiply 0 1 0 0 1 0 0 0 0 0 0 0
expect '0 -1.0 2.0 -3.0 4.0' quatConjugate 1 -2 3 4 0 0 0 0
expect '0 0.0 0.0 1.0 0.0' quatFromHalf 0 0 1 1 0 0 0 0 0
expect '1 0.0 1.0 0.0' rotate3 0 0 1 1 1 0 0 0 0 0
expect '1 1.0 0.0 0.0' rotate3 0 0 -1 1 0 1 0 0 0 0
expect '0 1.0 2.0 3.0' rotate3 0 0 0 0 1 2 3 0 0 0
expect '0 1.0 0.0 0.0 3.0 0.0 1.0 0.0 4.0 0.0 0.0 1.0 5.0' rigidTransform \
    0 0 0 0 3 4 5 0 0 0 0 0 0 0 0 0 0 0 0
# The half-angle is 15 degrees. Compare a 30-degree turn of +X with
# (sqrt(3)/2, 1/2, 0). Only the test driver compares decimal text.
native "$work/rotate3" 0 0 0.25881904510252074 0.9659258262890683 1 0 0 0 0 0 > "$work/turn"
LC_ALL=C awk 'NF!=4 || $1!=1 || ($2-0.8660254037844386)^2>1e-24 || ($3-0.5)^2>1e-24 || $4!=0 {exit 1}
    END {if (NR!=1) exit 1}' "$work/turn"
refuse rotate3 0 0 0 9 1 0 0 0 0 0
sed 's/\[a,v,out\] out\[0\]=a\[0\]/[a,v,out] out[0]=a[1]/' stdlib/matrix.cl > "$work/wrong.cl"
reject 'update-value out' "$work/wrong.cl"
sed 's/\[a,out\] out\[3\]=-/[a,out] out[3]=/' stdlib/inverse.cl > "$work/wrong.cl"
reject 'update-value out' "$work/wrong.cl"

# Fill the last row in each size class. The 3 by 3 product fits
# in 8190 bytes. Larger projects keep its proof even on a code miss.
padded="$work/padded.cl"
pad() {
    i=1
    : > "$padded"
    while test "$i" -lt "$1"; do
        printf 'intent P%s() -> 0..0 { uses []; ensures result==0; }\nfn p%s implements P%s { return [] = 0; }\n' "$i" "$i" "$i" >> "$padded"
        i=$((i+1))
    done
    sed -n '/^intent Mul3/,/^intent Apply3/{ /^intent Apply3/!p; }' stdlib/matrix.cl >> "$padded"
}
for total in 64 65 128 129; do
    pad "$total"
    printf '%s\n' "$work/replay$total" | native "$seed" build "$padded" mul3 --strict \
        --incremental -o "$work/start$total" 2> "$work/stats"
    cmp "$work/start$total" "$work/replay$total"
    grep -Fq "incremental verified=0 proof_hits=$total " "$work/stats"
    if test "$total" -le 128; then
        grep -Fq 'native compiled=0 code_hits=1' "$work/stats"
    else
        grep -Fq 'native compiled=1 code_hits=0' "$work/stats"
    fi
done
echo 'AMD64 geometry, affine reversal, quaternion order and code cache widths passed'
