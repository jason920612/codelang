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
sed -n '/^intent MachineTextPacket/,/^buffer mWords/{ /^buffer mWords/!p; }' compiler/machine/images.cl >> "$work/emit.cl"
sed -n '/^\/\/ SPIR-V 1.0\./,/^\/\/ Arguments are pushed/p' compiler/machine/entry.cl >> "$work/emit.cl"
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
reject_emitter '/^fn mShaderOpen /,/^}/s/lane >= bounds.x/lane > bounds.x/' 'postcondition MachineShaderOpen'
reject_emitter '/^fn mShaderOp /,/^}/s/" - v"/" + v"/' 'proof-required MachineShaderOp'
reject_emitter '/^fn mShaderLine /,/^}/s/" : v"+c/" : v"+b+c/' 'proof-required MachineShaderLine'
reject_emitter '/^fn mTextPacket /,/^}/s/>8388608/>=8388608/' 'proof-required MachineTextPacket'
reject_emitter '/^fn mTextPacket /,/^}/s/platform<2/platform<4/' 'proof-required MachineTextPacket'
reject_emitter '/^fn mTextPacket /,/^}/s/text\[first+3\]/text[first+2]/' 'proof-required MachineTextPacket'
reject_emitter '/^proc mSpvRange /,/^}/s/b\[0\]<c\[0\]/b[0]>c[0]/' 'update-value spanPair'
reject_emitter '/^proc mSpvRange /,/^}/s/code>=170/code>170/' 'proof-required MachineSpvRange'
reject_emitter '/^proc mSpvRange /,/^}/s/a\[1\]>=4294967296/a[1]>4294967296/' 'proof-required MachineSpvRange'
reject_emitter '/^proc mSpvWords /,/^}/s/4+5\*resultType/4+4*resultType/' 'update-value words'
reject_emitter '/^proc mSpvWords /,/^}/s/third+32/third+33/' 'update-value words'
reject_emitter '/^fn mSpvPhase /,/^}/s/pass==1/pass==0/' 'proof-required MachineSpvPhase'
reject_emitter '/^proc mSpvLeft /,/^}/s/return producers\[source-params\]/return producers[31-(source-params)]/' 'proof-required MachineSpvLeft'
reject_emitter '/^fn mSpvDomain /,/^}/s/guard==0/guard==1/' 'proof-required MachineSpvDomain'
reject_emitter '/^fn mSpvDomain /,/^}/s/arguments<4/arguments<3/' 'proof-required MachineSpvDomain'
reject_emitter '/^fn mSpvDomain /,/^}/s/outMin> -1/outMin>0/' 'proof-required MachineSpvDomain'
reject_emitter '/^fn mSpvDomain /,/^}/s/outMax<4294967296/outMax<=4294967296/' 'proof-required MachineSpvDomain'
reject_emitter '/^proc mSpvRange /,/^}/s/b\[1\]-1/b[1]/' 'update-value spanPair'
reject_emitter '/^proc mSpvRange /,/^}/s/b\[0\]==0/b[1]==0/' 'proof-required MachineSpvRange'
reject_emitter '/^proc mSpvRange /,/^}/s/a\[0\]\/65536/a[0]\/65537/' 'update-value spanPair'
reject_emitter '/^proc mSpvWords /,/^}/s/left+32/left+33/' 'update-value words'
reject_emitter '/^proc mSpvWords /,/^}/s/143361 ? 18/143361 ? 24/' 'update-value words'
reject_emitter '/^proc mSpvWords /,/^}/s/143362 ? 19/143362 ? 26/' 'update-value words'
reject_emitter '/^fn mShaderLine /,/^}/s/"lane"/"v00000000"/' 'proof-required MachineShaderLine'
reject_emitter '/^fn mShaderLine /,/^}/s/"bounds.x"/"bounds.y"/' 'proof-required MachineShaderLine'
reject_emitter '/^fn mShaderBase /,/^}/s/143359/143358/' 'proof-required MachineShaderBase'
reject_emitter '/^fn mShaderBase /,/^}/s/10\*routine/9*routine/' 'postcondition MachineShaderBase'
reject_emitter '/^fn mShaderBound /,/^}/s/256+9/256+8/' 'proof-required MachineShaderBound'
reject_emitter '/^match mSpvSection /,/^}/s/b0000500/b2000500/' 'proof-required MachineSpvSection'
reject_emitter '/^fn mSpvStart /,/^}/s/21000b00/21000a00/' 'proof-required MachineSpvStart'
reject_emitter '/^fn mSpvTail /,/^}/s/fe000200/fd000200/' 'proof-required MachineSpvTail'
reject_emitter '/^proc mSpvRoutine /,/^}/s/65536+57/65536+56/' 'update-value words'
reject_emitter '/^proc mSpvRoutine /,/^}/s/limit-9+n/limit-8+n/' 'update-value words'
reject_emitter '/^proc mSpvLeft /,/^}/s/base+1+source/base+2+source/' 'proof-required MachineSpvLeft'
reject_emitter '/^proc mShaderParameter /,/^}/s/spanPair\[1\]=maxWord/spanPair[1]=maxWord==0 ? 1 : maxWord/' 'update-value spanPair'
reject_emitter '/^proc mShaderParameter /,/^}/s/ordinal==2 ? 1/ordinal==2 ? 0/' 'proof-required MachineShaderParameter'
reject_emitter '/^fn mShaderArgument /,/^}/s/actual\[1\]<=formal/actual[0]<=formal/' 'proof-required MachineShaderArgument'
reject_emitter '/^fn mShaderPart /,/^}/s/k<n/k<=n/' 'proof-required MachineShaderPart'
reject_emitter '/^fn mShaderText /,/^}/s/ = f/ = g/' 'proof-required MachineShaderText'
# Inclusive bounds, with 2^32 as the unknown upper bound. The output
# pair is discarded on rejection. Check endpoints independently of a GPU.
native "$seed" build "$work/emit.cl" mSpvRange --strict -o "$work/interval"
interval() {
    expected=$1
    shift
    actual=$(native "$work/interval" 0 0 "$@" 0 0)
    [ "$expected" = "$actual" ] || { echo "Interval $*, got $actual" >&2; exit 1; }
}
interval '1 0 4294967295' 83 143360 0 4294967295 0 0
interval '1 0 4294967295' 83 143361 0 4294967295 0 0
interval '1 1 4294967295' 83 143362 1 4294967295 0 0
interval '1 12 15' 83 17 12 15 0 0
interval '1 13 24' 128 0 12 15 1 9
interval '1 4294967295 4294967295' 128 0 4294967294 4294967294 1 1
interval '1 0 4294967296' 128 0 4294967295 4294967295 1 1
interval '1 3 14' 130 0 12 15 1 9
interval '1 0 4294967296' 130 0 0 15 1 9
interval '1 1 15' 134 0 12 15 1 9
interval '1 0 8' 137 0 12 15 1 9
interval '1 0 15' 137 0 12 15 21 30
interval '1 4294967295 4294967295' 132 0 65537 65537 65535 65535
interval '1 4294967295 4294967295' 132 0 65535 65535 65537 65537
interval '1 0 4294967296' 132 0 65536 65536 65536 65536
interval '1 0 4294967296' 132 0 0 4294967295 0 4294967295
# A comparison needs two exact words. The value just above the
# unknown upper bound tags a boolean, including nested selections.
interval '2 0 4294967297' 176 0 0 4294967295 7 7
interval '2 0 4294967297' 170 0 0 0 0 0
for op in 170 171 172 174 176 178; do
    interval '0 0 4294967297' "$op" 0 0 4294967296 4 5
    interval '0 0 4294967297' "$op" 0 0 1 0 4294967296
done
test "$(native "$work/interval" 0 0 169 0 0 4294967297 3 9 1 7)" = '1 1 9'
test "$(native "$work/interval" 0 0 169 0 0 4294967297 1 7 3 9)" = '1 1 9'
test "$(native "$work/interval" 0 0 169 0 0 4294967297 0 4294967297 0 4294967297)" = '2 0 4294967297'
for op in 134 137; do
    for pair in '1 10 0 1' '1 10 1 4294967296' '0 4294967296 1 1'; do
        case "$(native "$work/interval" 0 0 "$op" 0 $pair 0 0)" in
            '0 '*) ;;
            *) echo "Expected division rejection for $op $pair" >&2; exit 1 ;;
        esac
    done
done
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
# The index is a full-width second parameter. Only the active length is
# positive. The host's group limit cannot justify a narrower type.
indexed=examples/compute_index.cl
sed 's/\[checker,index\]/[checker]/' "$indexed" > "$casefile"
reject 1 'missing-dependency index' "$casefile" checkerTint
example "$word, i:0..4194239" "$word" '' i 'return [i] = i;'
reject 1 spirv-entry "$casefile" kernel
example "$word, i:$word, j:$word" "$word" '' j 'return [j] = j;'
reject 1 spirv-entry "$casefile" kernel
example "$word, i:$word, n:1..4194240" "$word" '' n 'return [n] = n;'
reject 1 spirv-entry "$casefile" kernel
example "$word, i:$word, n[2]:1..4294967295" "$word" '' x 'return [x] = x;'
reject 1 spirv-entry "$casefile" kernel
example "$word, i:$word, n:1..4294967295, j:$word" "$word" '' j 'return [j] = j;'
reject 1 spirv-entry "$casefile" kernel
example "$word, i:$word" "$word" '' 'i==0 ? 0 : x/i' 'return [x,i] = i==0 ? 0 : x/i;'
reject 1 spirv-division "$casefile" kernel
native "$seed" build "$indexed" checkerTint --strict -o "$work/checker"
test "$(native "$work/checker" 4294967295 8)" = 4278190080
test "$(native "$work/checker" 0 512)" = 16777215
test "$(native "$work/checker" 4294967295 4294967295)" = 4294967295
for api in spirv metal hlsl; do
    ext=$api
    if [ "$api" = spirv ]; then ext=spv; fi
    printf '%s\n' "$work/again.$ext" | native "$seed" build "$indexed" checkerTint --target "$api-compute" --incremental -o "$work/index.$ext" 2>"$work/stats"
    grep -Fq 'incremental verified=0 proof_hits=2' "$work/stats"
    cmp "$work/index.$ext" "$work/again.$ext"
    if [ "$api" != spirv ]; then
        grep -Fq ' = lane;' "$work/index.$ext"
        grep -Fq ' = v00000000;' "$work/index.$ext"
    fi
done
share=examples/compute_share.cl
sed 's/\[budget,lanes\]/[budget]/' "$share" > "$casefile"
reject 1 'missing-dependency lanes' "$casefile" share
native "$seed" build "$share" share --strict -o "$work/share"
test "$(native "$work/share" 101 0 4)" = 26
test "$(native "$work/share" 101 1 4)" = 25
test "$(native "$work/share" 4294967295 0 1)" = 4294967295
status=0
native "$work/share" 101 0 0 >"$work/out" 2>"$work/log" || status=$?
test "$status" = 2 && test ! -s "$work/out" || exit 1
for api in spirv metal hlsl; do
    ext=$api
    if [ "$api" = spirv ]; then ext=spv; fi
    printf '%s\n' "$work/reshare.$ext" | native "$seed" build "$share" share --target "$api-compute" --incremental -o "$work/share.$ext" 2>"$work/stats"
    grep -Fq 'incremental verified=0 proof_hits=1' "$work/stats"
    cmp "$work/share.$ext" "$work/reshare.$ext"
    if [ "$api" != spirv ]; then
        grep -Fq ' = bounds.x;' "$work/share.$ext"
    fi
done
example 0..256 "$word" '' x 'return [x] = x;'
reject 1 spirv-entry "$casefile" kernel
example "$word" 0..4294967296 '' 'x+1' 'return [x] = x+1;'
reject 1 spirv-entry "$casefile" kernel
example "$word" "$word" 'requires x>0;' x 'return [x] = x;'
reject 1 spirv-entry "$casefile" kernel
# A shared copy, a nullary constant and a chain of two through eight
# parameters. Even a CPU-only helper may coexist outside the closure.
cat > "$casefile" <<'EOF'
intent Unused<i64>(x:0..255) -> 0..255 { uses []; requires x>0; ensures result==x; }
fn unused implements Unused { return [x] = x; }
intent One<i64>() -> 1..1 { uses []; ensures result==1; }
fn one implements One { return [] = 1; }
intent CopyWord<i64>(x:0..4294967295) -> 0..4294967295 { uses []; ensures result==x; }
fn copyWord implements CopyWord { return [x] = x; }
EOF
callee=copyWord contract=CopyWord params=x1:1..256 args=x1 sum=x1
for n in 2 3 4 5 6 7 8; do
    params="$params,x$n:$n..$n"
    sum="$sum+x$n"
    cat >> "$casefile" <<EOF
intent Sum$n<i64>($params) -> 1..291 { uses [$contract]; ensures result==$sum; }
fn sum$n implements Sum$n { return [$callee,$args,x$n] = $callee($args)+x$n; }
EOF
    callee=sum$n contract=Sum$n args="$args,x$n"
done
cat >> "$casefile" <<'EOF'
intent Kernel<i64>(x:0..4294967295) -> 36..291 {
    uses [CopyWord,One,Sum8];
    ensures result==x%256+36;
}
fn kernel implements Kernel {
    return [sum8,copyWord,x,one] = sum8(copyWord(x)%256+one(),2,3,4,5,6,7,8);
}
EOF
native "$seed" build "$casefile" kernel --strict -o "$work/cpu"
test "$(native "$work/cpu" 4294967295)" = 291
native "$seed" build "$casefile" kernel --target spirv-compute -o "$work/calls.spv"
# Walk instruction headers after the five-word SPIR-V header. Count
# OpFunction, OpFunctionParameter and OpFunctionCall without an SDK.
od -An -v -tu4 "$work/calls.spv" | awk '
    { for (i=1; i<=NF; ++i) {
        if (++word<=5 || word<nextWord) continue
        size=int($i/65536); op=$i%65536; nextWord=word+size
        if (size==0) exit 1
        if (op==54) ++functions
        if (op==55) ++params
        if (op==57) { ++calls; ++arity[size-4] }
    } }
    END {
        if (nextWord!=word+1 || functions!=10 || params!=36 || calls!=10) exit 1
        for (i=0; i<=8; ++i) if (arity[i]!=(i==1 ? 2 : 1)) exit 1
    }'
for api in metal hlsl; do
    native "$seed" build "$casefile" kernel --target "$api-compute" -o "$work/calls.$api"
    helper='f[0-9a-f]{8}'
    param='uint v[0-9a-f]{8}'
    test "$(grep -Ec "uint $helper\\(" "$work/calls.$api")" = 9
    test "$(grep -Ec " = $helper\\(" "$work/calls.$api")" = 10
    grep -Eq "uint $helper\\($param(, *$param){7}\\)" "$work/calls.$api"
done
# Keep the contract and callers intact. A change inside the shared
# helper must reach the shader even when both callers reuse their proofs.
sed '/^fn copyWord /s/= x;/= x+0;/' "$casefile" > "$work/changed.cl"
mkfifo "$work/request" "$work/reply"
for api in spirv metal hlsl; do
    cp "$casefile" "$work/input.cl"
    native "$seed" build "$work/input.cl" kernel --target "$api-compute" --incremental \
        -o "$work/initial" <"$work/request" 2>"$work/reply" &
    pid=$!
    exec 3>"$work/request" 4<"$work/reply"
    while IFS= read -r line <&4; do
        case "$line" in incremental*) break ;; esac
    done
    cp "$work/changed.cl" "$work/input.cl"
    printf '%s\n' "$work/updated" >&3
    exec 3>&-
    cat <&4 > "$work/stats"
    wait "$pid"
    exec 4<&-
    grep -Fq 'incremental verified=1 proof_hits=10 ' "$work/stats"
    native "$seed" build "$work/input.cl" kernel --target "$api-compute" -o - > "$work/expected"
    cmp "$work/updated" "$work/expected"
    if cmp -s "$work/initial" "$work/updated"; then echo "Stale $api helper" >&2; exit 1; fi
    rm "$work/initial" "$work/updated"
done
# Doubling the number of calls at every level would give a million
# copies if the generator expanded implementations at each call site.
cat > "$work/shared.cl" <<'EOF'
intent Base<i64>(x:0..4294967295) -> 0..4294967295 { uses []; ensures result==x; }
fn base implements Base { return [x] = x; }
EOF
prev=base spec=Base depth=1
while [ "$depth" -le 20 ]; do
    cat >> "$work/shared.cl" <<EOF
intent Layer$depth<i64>(x:$word) -> $word { uses [$spec]; ensures result==x; }
fn layer$depth implements Layer$depth { return [$prev,x] = $prev($prev(x)); }
EOF
    prev=layer$depth spec=Layer$depth depth=$((depth+1))
done
for api in spirv metal hlsl; do
    ext=$api
    if [ "$api" = spirv ]; then ext=spv; fi
    native "$seed" build "$work/shared.cl" "$prev" --target "$api-compute" -o "$work/shared.$ext"
    test "$(wc -c < "$work/shared.$ext")" -lt 8192
done
# Each caller is legal with short-circuit CPU evaluation. Shader calls
# need an admissible signature and an in-range argument in both arms.
reject_call() {
    cat > "$casefile" <<EOF
intent Small<i64>(x:$1) -> $2 { uses []; $3 ensures result==x; }
fn small implements Small { return [x] = x; }
intent Kernel<i64>(x:$word) -> $word { uses [Small]; ensures result==($4); }
fn kernel implements Kernel { return [small,x] = $5; }
EOF
    reject 1 "$6" "$casefile" kernel
}
reject_call "$word" "$word" 'requires x>0;' 'x==0 ? 0 : x' 'x==0 ? 0 : small(x)' spirv-function
reject_call '0..4294967296' '0..4294967296' '' x 'small(x)' spirv-function
reject_call "$word" '-1..4294967295' '' x 'small(x)' spirv-function
reject_call '0..255' '0..255' '' 'x<256 ? x : 0' 'x<256 ? small(x) : 0' spirv-argument
reject_call '1..4294967295' "$word" '' 'x==0 ? 0 : x' 'x==0 ? 0 : small(x)' spirv-argument
# The GPU evaluates both arms. The CPU may skip a zero divisor.
example "$word" "$word" '' 'x==0 ? 0 : 100/x' 'return [x] = x==0 ? 0 : 100/x;'
reject 1 spirv-division "$casefile" kernel
example "$word" "$word" '' 'x==0 ? 200 : 50%x' 'return [x] = x==0 ? 200 : 50%x;'
reject 1 spirv-division "$casefile" kernel
# The low 32 bits cannot determine the original order or equality.
example "$word" "$word" '' 'x+1>x ? x : 0' 'return [x] = x+1>x ? x : 0;'
reject 1 spirv-comparison "$casefile" kernel
example "$word" "$word" '' 'x<x+1 ? x : 0' 'return [x] = x<x+1 ? x : 0;'
reject 1 spirv-comparison "$casefile" kernel
example "$word" "$word" '' 'x-1<0 ? 0 : x' 'return [x] = x-1<0 ? 0 : x;'
reject 1 spirv-comparison "$casefile" kernel
example "$word" "$word" '' 'x+1==0 ? 0 : x' 'return [x] = x+1==0 ? 0 : x;'
reject 1 spirv-comparison "$casefile" kernel
# The same range analysis serves all three emitters. Exercise topological
# aliases, subtraction, multiplication, quotient and remainder as divisors.
accept() {
    for api in spirv metal hlsl; do
        native "$seed" build "$casefile" kernel --target "$api-compute" -o - > "$work/shader"
        test -s "$work/shader"
        if [ "$api" = spirv ] && [ -n "${SPIRV_VAL:-}" ]; then
            "$SPIRV_VAL" --target-env vulkan1.0 "$work/shader"
            "$SPIRV_VAL" --target-env opengl4.5 "$work/shader"
        fi
    done
}
# Numeric arms merge their intervals. Boolean arms preserve their type.
example "$word" "$word" '' 'x>0 ? x : 0' 'return [x] = x>0 ? x : 0;'
accept
example "$word" "$word" '' 'x/(x>32 ? 2 : 1)' 'return [x] = x/(x>32 ? 2 : 1);'
accept
mixed='(x<=2147483647 ? !(x==0 || x==1) : x!=4294967295) ? x : 0'
example "$word" "$word" '' "$mixed" "return [x] = $mixed;"
accept
native "$seed" build "$casefile" kernel --target spirv-compute -o "$work/mixed.spv"
for api in metal hlsl; do
    native "$seed" build "$casefile" kernel --target "$api-compute" -o - > "$work/mixed.$api"
    for token in '    bool v' ' = !v' ' || v' ' == v' ' != v' ' <= v' ' ? v' ' : v'; do
        grep -Fq "$token" "$work/mixed.$api"
    done
done
example "$word" "$word" '' 'x/2' 'let divisor [] = 2; return [x,divisor] = x/divisor;'
accept
example "$word" "$word" '' '(4294967295-x)/(x%256+1)' 'return [x] = (4294967295-x)/(x%256+1);'
accept
example "$word" "$word" '' 'x%((x%255+1)*257)' 'return [x] = x%((x%255+1)*257);'
accept
example "$word" "$word" '' 'x/(65535/(x%255+1))' 'return [x] = x/(65535/(x%255+1));'
accept
# A divisor can be positive in i64 but wrap to zero in a shader.
example "$word" "$word" '' 'x/(x+1)' 'return [x] = x/(x+1);'
reject 1 spirv-division "$casefile" kernel
example "$word" "$word" '' 'x%(x+1)' 'return [x] = x%(x+1);'
reject 1 spirv-division "$casefile" kernel
example "$word" "$word" '' 'x/((x%65536+1)*65536)' 'return [x] = x/((x%65536+1)*65536);'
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
    for name in luminance swapRB invertWord gridCell chromaKey; do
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
    grep -Fq 'incremental verified=0 proof_hits=5' "$work/stats"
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
    "$SPIRV_DIS" --raw-id "$work/share.spv" > "$work/assembly"
    grep -Eq 'OpCopyObject %9 %19$' "$work/assembly"
    grep -Fq 'OpUDiv' "$work/assembly"
    grep -Fq 'OpUMod' "$work/assembly"
    "$SPIRV_DIS" --raw-id "$work/index.spv" > "$work/assembly"
    grep -Eq 'OpCopyObject %9 %18$' "$work/assembly"
    grep -Eq 'OpCopyObject %9 %24$' "$work/assembly"
    "$SPIRV_DIS" --raw-id "$work/mixed.spv" > "$work/assembly"
    for record in 'OpULessThanEqual %14' 'OpLogicalNot %14' 'OpLogicalOr %14' \
        'OpIEqual %14' 'OpINotEqual %14' 'OpSelect %14' 'OpSelect %9'; do
        grep -Fq "$record" "$work/assembly"
    done
    "$SPIRV_DIS" --raw-id "$work/chromaKey.spv" > "$work/assembly"
    for record in 'OpUGreaterThanEqual %14' 'OpUGreaterThan %14' 'OpLogicalAnd %14' 'OpSelect %9'; do
        grep -Fq "$record" "$work/assembly"
    done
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
