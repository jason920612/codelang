#!/bin/sh
# Native emission and rejection. No driver, SDK or shader compiler needed.
set -eu
seed=${1:-./clself}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
# Check the emitter contracts independently of the project's frozen
# baselines. Only the implementation changes in each negative example.
cat compiler/machine/spirv.cl compiler/machine/mesh.cl > "$work/emit.cl"
sed -n '/^\/\/ Fixed-width spelling/,/^\/\/ Arguments are pushed/p' compiler/machine/entry.cl >> "$work/emit.cl"
native "$seed" check "$work/emit.cl" --strict > "$work/out"
reject_emitter() {
    sed "$1" "$work/emit.cl" > "$work/changed.cl"
    status=0
    native "$seed" check "$work/changed.cl" --strict >"$work/out" 2>"$work/log" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$2" "$work/log"; then
        cat "$work/log" >&2
        echo "Expected compiler proof failure for $2, got $status" >&2
        exit 1
    fi
}
reject_emitter '/^fn mSpvHeader /,/^}/s/+code/+65535-code/' 'proof-required MachineSpvHeader'
reject_emitter '/^proc mSpvMesh /,/^}/s/mode==0 ? 0 : 1/mode==0 ? 0 : 0/' 'update-value prefix'
reject_emitter '/^fn mShaderLine /,/^}/s/" - v"/" + v"/' 'proof-required MachineShaderLine'
reject_emitter '/^fn mSpvPhase /,/^}/s/pass==1/pass==0/' 'proof-required MachineSpvPhase'
reject_emitter '/^proc mSpvLeft /,/^}/s/return producers\[source-1\]/return producers[32-source]/' 'proof-required MachineSpvLeft'
reject_emitter '/^fn mSpvDomain /,/^}/s/guard==0/guard==1/' 'proof-required MachineSpvDomain'
reject_emitter '/^fn mSpvRange /,/^}/s/b-1/b/' 'proof-required MachineSpvRange'
reject_emitter '/^proc mSpvWords /,/^}/s/left+32/left+33/' 'update-value words'
reject_emitter '/^fn mSpvIdPacket /,/^}/s/rowId+32+bound/rowId+32+(1-bound)/' 'proof-required MachineSpvIdPacket'
# Exercise allocation and the three prefix shapes without a driver or SDK.
native "$seed" build compiler/machine/mesh.clproj mSpvMesh --strict -o "$work/mesh"
packet() {
    expected=$1
    shift
    status=0
    native "$work/mesh" 0 0 0 0 "$@" > "$work/out" || status=$?
    if [ "$expected" = reject ]; then
        test "$status" = 2 && test ! -s "$work/out" || { echo "Expected rejection for $*" >&2; exit 1; }
    else
        test "$status" = 0
        test "$(cat "$work/out")" = "$expected"
    fi
}
packet '2 2 131091 1 0' 1 19 1 0 0
packet '3 4194303 327809 4194301 4194302' 4194302 129 2 4194301 2
packet '1 4194303 65592 0 0' 4194303 56 0 0 0
packet reject 4194303 248 1 0 0
packet reject 1 19 0 0 1
packet reject 2 43 2 2 1
packet reject 2 43 2 0 1
packet reject 2 43 2 1 2
packet reject 2 15 0 0 10
packet reject 2 65535 1 0 0
sample=examples/compute.cl
reject() {
    expected=$1 marker=$2
    shift 2
    for api in spirv metal hlsl; do
        tag=$marker
        case "$marker" in spirv-*) tag="$api-${marker#spirv-}";; esac
        status=0
        native "$seed" build "$@" --target "$api-compute" -o "$work/bad" >"$work/out" 2>"$work/log" || status=$?
        if [ "$status" != "$expected" ] || [ -e "$work/bad" ] || [ -s "$work/out" ] || ! grep -Fq "$tag" "$work/log"; then
            cat "$work/log" >&2
            echo "Expected $expected $tag from $api $*, got $status" >&2
            exit 1
        fi
    done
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
for api in metal hlsl; do
    native "$seed" build "$casefile" kernel --target "$api-compute" -o "$work/low.$api"
    grep -Fq ' + v' "$work/low.$api"
    grep -Fq ' - v' "$work/low.$api"
done
example "$word" "$word" '' '4294967295' 'return [] = 4294967295;'
for api in metal hlsl; do
    native "$seed" build "$casefile" kernel --target "$api-compute" -o "$work/constant.$api"
    grep -Fq ' = 0xffffffffu;' "$work/constant.$api"
    grep -Fq 'dst[lane] = v' "$work/constant.$api"
done
for api in spirv metal hlsl; do
    ext=$api
    if [ "$api" = spirv ]; then ext=spv; fi
    for name in luminance swapRB invertWord; do
        native "$seed" build "$sample" "$name" --target "$api-compute" -o "$work/$name.$ext"
        native "$seed" build "$sample" "$name" --strict --target "$api-compute" -o - > "$work/stdout"
        cmp "$work/$name.$ext" "$work/stdout"
        if [ "$api" = spirv ]; then
            test "$(od -An -tx1 -N8 "$work/stdout" | tr -d ' ')" = 0302230700000100
        else
            if [ "$api" = hlsl ]; then
                grep -Fxq 'StructuredBuffer<uint> src : register(t0);' "$work/stdout"
                grep -Fxq 'RWStructuredBuffer<uint> dst : register(u0);' "$work/stdout"
                grep -Fxq 'cbuffer Limits : register(b0) { uint4 bounds; };' "$work/stdout"
                grep -Fxq '[numthreads(64, 1, 1)]' "$work/stdout"
                grep -Fxq 'void codelang_compute(uint3 tid : SV_DispatchThreadID) {' "$work/stdout"
                sed -n '/^    if (lane/,$p' "$work/$name.metal" > "$work/msl"
                sed -n '/^    if (lane/,$p' "$work/stdout" | cmp "$work/msl" -
            else
                grep -Fxq 'kernel void codelang_compute(' "$work/stdout"
                grep -Fq 'constant uint4& bounds [[buffer(2)]]' "$work/stdout"
            fi
            grep -Fxq '    if (lane >= bounds.x || lane >= bounds.y / 4u || lane >= bounds.z / 4u) return;' "$work/stdout"
            test "$(tail -1 "$work/stdout")" = '}'
        fi
    done
    printf '%s\n' "$work/hot.$ext" | native "$seed" build "$sample" luminance --target "$api-compute" --incremental -o "$work/cold.$ext" 2>"$work/stats"
    grep -Fq 'incremental verified=0 proof_hits=3' "$work/stats"
    cmp "$work/luminance.$ext" "$work/cold.$ext"
    cmp "$work/cold.$ext" "$work/hot.$ext"
done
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
echo 'Strict emitter contracts, compute dataflow, arithmetic guards and incremental emission passed'
