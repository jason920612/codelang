#!/bin/sh
# Native emission and rejection. No driver, SDK or shader compiler needed.
set -eu
seed=${1:-./clself}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
sample=examples/compute.cl
reject() {
    expected=$1 marker=$2
    shift 2
    status=0
    native "$seed" build "$@" --target spirv-compute -o "$work/bad" >"$work/out" 2>"$work/log" || status=$?
    if [ "$status" != "$expected" ] || [ -e "$work/bad" ] || [ -s "$work/out" ] || ! grep -Fq "$marker" "$work/log"; then
        cat "$work/log" >&2
        echo "Expected $expected $marker from $*, got $status" >&2
        exit 1
    fi
}
for flag in --allow-procedures --self --library --symbols --events --separate; do
    reject 2 'clself build FILE' "$sample" luminance "$flag"
done
reject 1 unique-intent-required examples/guarantees.cl gap
sed 's/let red \[pixel\]/let red []/' "$sample" > "$work/missing.cl"
reject 1 'missing-dependency pixel' "$work/missing.cl" luminance
sed 's/weighted\/256;/weighted\/257;/' "$sample" > "$work/false.cl"
reject 1 'Luminance' "$work/false.cl" luminance
casefile="$work/case.cl"
example() {
    cat > "$casefile" <<EOF
intent Kernel<i64>(x:$1) -> $2 {
    uses [];
    $3
    ensures result==($4);
}
fn kernel implements Kernel {
    $5
}
EOF
}
word=0..4294967295
example 0..256 "$word" '' x 'return [x] = x;'
reject 1 spirv-entry "$casefile" kernel
example "$word" 0..4294967296 '' 'x+1' 'return [x] = x+1;'
reject 1 spirv-entry "$casefile" kernel
example "$word" "$word" 'requires x>0;' x 'return [x] = x;'
reject 1 spirv-entry "$casefile" kernel
example "$word" "$word" '' 'x>0 ? x : 0' 'return [x] = x>0 ? x : 0;'
reject 1 spirv-expression "$casefile" kernel
example "$word" "$word" '' 'x/2' 'let divisor [] = 2; return [x,divisor] = x/divisor;'
reject 1 spirv-division "$casefile" kernel
# Dividing the low word would turn 4294967296/2 into zero.
example "$word" "$word" '' '(x+1)/2' 'return [x] = (x+1)/2;'
reject 1 spirv-division "$casefile" kernel
example "$word" "$word" '' '(x+1)%3' 'return [x] = (x+1)%3;'
reject 1 spirv-division "$casefile" kernel
example "$word" "$word" '' 'x' 'return [x] = x+1-1;'
native "$seed" build "$casefile" kernel --target spirv-compute -o "$work/low.spv"
for name in luminance swapRB invertWord; do
    native "$seed" build "$sample" "$name" --target spirv-compute -o "$work/$name.spv"
    native "$seed" build "$sample" "$name" --strict --target spirv-compute -o - > "$work/stdout"
    cmp "$work/$name.spv" "$work/stdout"
    test "$(od -An -tx1 -N8 "$work/stdout" | tr -d ' ')" = 0302230700000100
done
printf '%s\n' "$work/hot" | native "$seed" build "$sample" luminance --target spirv-compute --incremental -o "$work/cold" 2>"$work/stats"
grep -Fq 'incremental verified=0 proof_hits=3' "$work/stats"
cmp "$work/luminance.spv" "$work/cold"
cmp "$work/cold" "$work/hot"
if [ -n "${SPIRV_VAL:-}" ]; then
    for module in "$work"/*.spv; do
        "$SPIRV_VAL" --target-env vulkan1.0 "$module"
        "$SPIRV_VAL" --target-env opengl4.5 "$module"
    done
fi
if [ -n "${SPIRV_DIS:-}" ]; then
    "$SPIRV_DIS" --raw-id "$work/luminance.spv" > "$work/assembly"
    for record in 'OpExecutionMode %1 LocalSize 64 1 1' 'OpDecorate %5 Binding 0' \
        'OpDecorate %6 Binding 1' 'OpDecorate %5 NonWritable' 'OpDecorate %6 NonReadable' \
        '%4 = OpTypeStruct %3' '%29 = OpTypeStruct %3' \
        '%12 = OpTypePointer Uniform %4' '%30 = OpTypePointer Uniform %29' \
        '%5 = OpVariable %12 Uniform' '%6 = OpVariable %30 Uniform' \
        '%19 = OpArrayLength %9 %5 0' '%26 = OpArrayLength %9 %6 0' \
        '%20 = OpULessThan %14 %18 %19' '%27 = OpULessThan %14 %18 %26' \
        '%28 = OpLogicalAnd %14 %20 %27' 'OpBranchConditional %28 %22 %21'; do
        grep -Fq "$record" "$work/assembly"
    done
fi
echo 'Strict compute target, dataflow, arithmetic range guards and incremental emission passed'
