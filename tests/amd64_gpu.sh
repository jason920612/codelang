#!/bin/sh
# Strict Codelang contract checks without a display, GL driver or .NET.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=stdlib/gpu.clproj
native "$seed" check "$project" --strict --separate
native "$seed" context "$project" gpuVkBarrier plan --links > "$work/links"
grep -Fq '"variable":"plan","unverified":false' "$work/links"
grep -Fq '"kind":"updates"' "$work/links"
grep -Fq '"kind":"set"' "$work/links"
native "$seed" context "$project" gpuDxFootprint row --links > "$work/links"
grep -Fq '"variable":"row","unverified":false' "$work/links"
grep -Fq '"depends":["width"]' "$work/links"
grep -Fq '"depends":["pitch","row"]' "$work/links"
grep -Fq '"depends":["row","height"]' "$work/links"
native "$seed" context "$project" gpuMetalDraw offset --links > "$work/links"
grep -Fq '"variable":"offset","unverified":false' "$work/links"
grep -Fq '"depends":["offset","index"]' "$work/links"
grep -Fq '"depends":["offset","remaining"]' "$work/links"
native "$seed" context "$project" gpuStep vertex --links > "$work/links"
grep -Fq '"kind":"requires"' "$work/links"
native "$seed" context "$project" gpuSchedule written --links > "$work/links"
grep -Fq '"variable":"written","unverified":false' "$work/links"
grep -Fq '"kind":"requires"' "$work/links"
native "$seed" context "$project" gpuTransfer after --links > "$work/links"
grep -Fq '"variable":"after","unverified":false' "$work/links"
grep -Fq '"kind":"requires"' "$work/links"
dx_entries='gpuDxPlan gpuDxFootprint gpuDxSampler gpuDxImage'
metal_entries='gpuMetalPlan gpuMetalSampler gpuMetalDraw'
for entry in gpuStep gpuCamera gpuAllocate gpuBudget gpuHost gpuTransfer gpuQueuePlan gpuSchedule gpuDispatch gpuGlPlan $dx_entries $metal_entries gpuMeshRange gpuSurface gpuImageBytes gpuTexelRegion gpuSampler gpuVkVertices gpuVkBarrier gpuVkSampler gpuQuad gpuCurve gpuRevolve; do
    for target in windows-amd64 linux-amd64; do
        native "$seed" build "$project" "$entry" --strict --library --separate --target "$target" -o "$work/$entry-$target"
    done
done
native "$seed" build "$project" gpuStep --strict --separate -o "$work/step"
layout='576 24 144 36 23 64 12'
state='0 0 0'
step() {
    actual=$(native "$work/step" $state "$1" $layout "$2" "$3")
    if [ "$actual" != "$4" ]; then
        echo "$state op $1 -> $actual, expected $4" >&2
        exit 1
    fi
    state=${actual#* }
}
reject() {
    status=0
    native "$work/step" $state "$1" $2 "$3" "$4" > "$work/out" || status=$?
    if [ "$status" != 2 ] || [ -s "$work/out" ]; then
        echo "Expected rejection before writeback for $state $*" >&2
        exit 1
    fi
}
reject 2 "$layout" 640 480
for bad in '552 24 144 36 23 64 12' '576 12 144 36 23 64 12' \
    '576 24 140 36 23 64 12' '576 24 144 35 23 64 12' \
    '576 24 144 0 23 64 12' '576 24 144 36 4294967295 64 12' \
    '576 24 144 36 23 60 12' '576 24 144 36 23 64 16'; do
    reject 0 "$bad" 0 0
done
step 0 0 0 '1 1 0 0'
reject 2 "$layout" 0 0
reject 3 "$layout" 0 0
step 1 640 480 '1 1 640 480'
reject 2 "$layout" 480 640
reject 2 '576 24 144 36 24 64 12' 640 480
step 2 640 480 '2 2 640 480'
for op in 0 1 2 5; do reject "$op" "$layout" 640 480; done
step 3 0 0 '1 1 640 480'
step 1 0 0 '1 1 0 0'
step 1 128 128 '1 1 128 128'
step 2 128 128 '2 2 128 128'
step 4 0 0 '3 3 0 0'
for op in 0 1 2 3; do reject "$op" "$layout" 128 128; done
step 5 0 0 '4 4 0 0'
reject 0 "$layout" 0 0
step 5 0 0 '4 4 0 0'
echo 'GPU layout, exclusive submission, completion, resize, device loss and close passed'

# Run the actual queue contracts without PowerShell, a loader or a GPU.
for entry in gpuAllocate gpuBudget gpuHost gpuTransfer gpuQueuePlan gpuSchedule gpuDispatch gpuGlPlan $dx_entries $metal_entries gpuMeshRange gpuSurface gpuImageBytes gpuTexelRegion gpuSampler gpuVkVertices gpuVkBarrier gpuVkSampler gpuQuad; do
    native "$seed" build "$project" "$entry" --strict --separate -o "$work/$entry"
done
check_access() {
    expected=$1
    entry=$2
    shift 2
    status=0
    native "$work/$entry" "$@" > "$work/out" || status=$?
    if [ "$expected" = reject ]; then
        [ "$status" = 2 ] && [ ! -s "$work/out" ] || {
            echo "Expected rejection for $entry $*" >&2; exit 1
        }
    elif [ "$status" != 0 ] || [ "$(cat "$work/out")" != "$expected" ]; then
        echo "Expected $expected for $entry $*" >&2; exit 1
    fi
}
# A preference permits a single queue. A requirement must fail without
# both queues and synchronization. Zero capacity always rejects the request.
for minimum in 1 2; do
    for sync in 0 1; do
        check_access 0 gpuQueuePlan 0 "$sync" "$minimum"
    done
done
check_access 1 gpuQueuePlan 1 0 1
check_access 1 gpuQueuePlan 1 1 1
check_access 0 gpuQueuePlan 1 0 2
check_access 0 gpuQueuePlan 1 1 2
check_access 1 gpuQueuePlan 2 0 1
check_access 0 gpuQueuePlan 2 0 2
check_access 2 gpuQueuePlan 2 1 1
check_access 2 gpuQueuePlan 2 1 2
check_access reject gpuQueuePlan 3 1 1
check_access reject gpuQueuePlan 2 2 1
check_access reject gpuQueuePlan 2 1 0
sed '/^fn gpuQueuePlan /,/^}/s/sync==1/sync==0/' stdlib/gpu_schedule.cl > "$work/unsafe.cl"
status=0
native "$seed" check "$work/unsafe.cl" --strict 2>"$work/error" || status=$?
[ "$status" = 1 ] && grep -Fq 'proof-required GpuQueuePlan' "$work/error" || {
    echo 'Expected strict rejection of unsynchronized parallel queues' >&2; exit 1
}
# source[odd,even], target[odd,even], source writer, submitted.
# A fork, its hidden reader on the peer, and both possible maxima.
check_access '0 1 0 1 0' gpuSchedule 0 0 0 0 0 0
check_access '0 1 2 0 2' gpuSchedule 1 0 0 0 0 1
check_access '1 3 4 0 4' gpuSchedule 3 0 1 2 0 3
check_access '5 5 6 0 6' gpuSchedule 5 0 3 4 5 5
check_access '5 3 6 0 6' gpuSchedule 3 4 5 0 3 5
check_access '4 5 4 5 0' gpuSchedule 1 4 3 2 4 4
check_access '4 5 2 5 0' gpuSchedule 1 2 3 4 1 4
check_access '0 5 0 5 0' gpuSchedule 3 0 1 0 3 4
check_access '2147483646 2147483647 2147483646 2147483647 0' gpuSchedule 0 2147483646 0 0 2147483646 2147483646
check_access reject gpuSchedule 2 0 0 0 0 2
check_access reject gpuSchedule 0 1 0 0 0 2
check_access reject gpuSchedule 0 0 2 0 0 2
check_access reject gpuSchedule 0 0 0 1 0 2
check_access reject gpuSchedule 1 0 0 0 2 2
check_access reject gpuSchedule 0 0 3 0 0 2
check_access reject gpuSchedule 0 0 0 0 0 2147483647
native "$seed" build "$project" gpuForkJoin --strict --separate -o "$work/gpuForkJoin"
check_access 1 gpuForkJoin
native "$seed" build "$project" gpuStaging --strict --separate -o "$work/gpuStaging"
check_access 1 gpuStaging 1 0 2
check_access 2147483647 gpuStaging 2147483647 2147483644 2147483646
check_access reject gpuStaging 4 1 2
check_access reject gpuStaging 4 2147483645 2147483647
# Mac blits require aligned source, destination and byte count. The
# fallback covers arbitrary byte regions. A dispatch instead binds lengths.
check_access '7 4 8 64 1' gpuMetalPlan 0 0 0 0 68 72 4 8 64 0
check_access '8 1 8 64 1' gpuMetalPlan 0 0 0 0 68 72 1 8 64 0
check_access '8 4 3 64 1' gpuMetalPlan 0 0 0 0 68 72 4 3 64 0
check_access '8 0 0 65 2' gpuMetalPlan 0 0 0 0 128 128 0 0 65 0
check_access '8 0 0 2147483647 65535' gpuMetalPlan 0 0 0 0 2147483647 2147483647 0 0 2147483647 0
check_access '9 65 261 263 2' gpuMetalPlan 0 0 0 0 261 263 0 0 260 2
check_access reject gpuMetalPlan 0 0 0 0 260 263 1 0 260 0
check_access reject gpuMetalPlan 0 0 0 0 261 263 0 4 260 0
check_access reject gpuMetalPlan 0 0 0 0 261 263 1 0 260 2
check_access reject gpuMetalPlan 0 0 0 0 261 263 0 0 261 2
check_access reject gpuMetalPlan 0 0 0 0 261 263 0 0 260 1
check_access reject gpuMetalPlan 0 0 0 0 261 263 0 0 256 2
# The model starts after the camera. For the last model its end is
# exactly the total returned size, even at the maximum draw count.
check_access '112 64' gpuMetalDraw 0 1 0
check_access '208 112' gpuMetalDraw 0 3 1
check_access '48000064 64' gpuMetalDraw 112 1000000 0
check_access '48000064 48000016' gpuMetalDraw 0 1000000 999999
check_access reject gpuMetalDraw 0 0 0
check_access reject gpuMetalDraw 0 1000001 0
check_access reject gpuMetalDraw 0 3 -1
check_access reject gpuMetalDraw 0 3 3
# Check the four DirectX root constants, unaligned byte copies and both
# edges of the rounded command grid before any Windows API is involved.
check_access '0 0 24 32 0' gpuDxPlan 1 2 3 4 24 32 15 1 9 0
check_access '1 1 4 12 0' gpuDxPlan 0 0 0 0 4 12 0 0 4 1
check_access '2 65 260 516 0' gpuDxPlan 0 0 0 0 260 516 0 0 260 2
check_access '65535 4194240 16776960 16776960 0' gpuDxPlan 0 0 0 0 16776960 16776960 0 0 16776960 65535
check_access reject gpuDxPlan 0 0 0 0 259 516 0 0 260 2
check_access reject gpuDxPlan 0 0 0 0 516 259 0 0 260 2
check_access reject gpuDxPlan 0 0 0 0 516 516 4 0 260 2
check_access reject gpuDxPlan 0 0 0 0 516 516 0 4 260 2
check_access reject gpuDxPlan 0 0 0 0 516 516 0 0 257 2
check_access reject gpuDxPlan 0 0 0 0 516 516 0 0 256 2
check_access reject gpuDxPlan 0 0 0 0 516 516 0 0 260 1
check_access reject gpuDxPlan 0 0 0 0 2147483647 16 2147483647 0 1 0
# RGBA8 staging includes the last padded row. Cross a 64-texel boundary.
check_access '256 256' gpuDxFootprint 0 1 1
check_access '768 256' gpuDxFootprint 0 63 3
check_access '768 256' gpuDxFootprint 0 64 3
check_access '1536 512' gpuDxFootprint 256 65 3
check_access '67108864 16384' gpuDxFootprint 0 4096 4096
check_access reject gpuDxFootprint 0 0 1
check_access reject gpuDxFootprint 0 1 0
check_access reject gpuDxFootprint 0 4097 1
check_access reject gpuDxFootprint 0 1 4097
# Exactly five combinations of target/write/initial/full are legal.
for target in 0 1; do
    for write in 0 1; do
        for initial in 0 1; do
            for full in 0 1; do
                case "$target$write$initial$full" in
                    0100|0101|0111) image='1 128 1024' ;;
                    0001) image='1 128 2048' ;;
                    1001) image='1 4 2048' ;;
                    *) image=reject ;;
                esac
                check_access "$image" gpuDxImage 0 0 "$target" "$write" "$initial" "$full"
            done
        done
    done
done
check_access reject gpuDxImage 0 0 2 0 0 1
# Identical hazard bits, different consumers. Check both bounds on the
# last group and on the queried implementation limits, before any GL call.
check_access 0 gpuGlPlan 0 4 1 4 1
check_access 0 gpuGlPlan 0 7 0 0 0
for hazard in 1 2 3 4 5 6 7; do
    check_access 512 gpuGlPlan "$hazard" 7 0 0 0
    check_access 8192 gpuGlPlan "$hazard" 256 1 256 1
done
check_access 8192 gpuGlPlan 7 260 2 260 2
check_access 8192 gpuGlPlan 1 16776960 65535 16776960 65535
check_access reject gpuGlPlan 7 260 1 260 2
check_access reject gpuGlPlan 7 260 3 260 3
check_access reject gpuGlPlan 7 256 2 256 2
check_access reject gpuGlPlan 7 257 2 260 2
check_access reject gpuGlPlan 7 260 2 259 2
check_access reject gpuGlPlan 7 260 2 260 1
# Vertex/index updates use element offsets, not byte offsets. Reject
# partial vertices, bad topology, a row seam and stale frame dependencies.
check_access 32 gpuMeshRange 4 6 0 1 24 0 7 7
check_access 20 gpuMeshRange 4 6 1 5 1 3 7 7
check_access 2147483584 gpuMeshRange 67108863 6 0 67108862 8 0 0 0
check_access reject gpuMeshRange 4 6 0 2 24 0 7 7
check_access reject gpuMeshRange 4 6 0 0 7 0 0 0
check_access reject gpuMeshRange 4 4 1 0 4 3 0 0
check_access reject gpuMeshRange 4 6 1 0 1 4 0 0
check_access reject gpuMeshRange 4 6 1 0 1 4294967295 0 0
check_access reject gpuMeshRange 4 6 1 5 2 2 0 0
check_access reject gpuMeshRange 4 6 0 0 8 0 7 6
check_access 67108864 gpuSurface 4096 4096 1 1 2
check_access reject gpuSurface 64 64 2 2 1
check_access reject gpuSurface 64 64 2 1 2
check_access 67108864 gpuImageBytes 4096 4096 0 0 0 0
check_access 134217728 gpuImageBytes 4096 4096 1 2 2 2
check_access reject gpuImageBytes 32 32 1 2 1 2
check_access reject gpuImageBytes 32 32 0 2 2 1
check_access reject gpuImageBytes 32 32 2 0 0 0
# Result is the byte span including inter-row gaps. Output cell is the byte origin.
check_access '24 20' gpuTexelRegion 0 4 4 1 1 2 2 16
check_access '4 67108860' gpuTexelRegion 0 4096 4096 4095 4095 1 1 4
check_access '67108864 0' gpuTexelRegion 0 4096 4096 0 0 4096 4096 67108864
check_access reject gpuTexelRegion 0 4 4 3 1 2 1 8
check_access reject gpuTexelRegion 0 4 4 0 3 1 2 8
check_access reject gpuTexelRegion 0 4 4 0 0 2 2 24
check_access reject gpuTexelRegion 0 4 4 0 0 0 4 4
check_access 3 gpuVkVertices 3 0
check_access 16777216 gpuVkVertices 16777216 0
check_access 16777216 gpuVkVertices 16777217 0
check_access 16777216 gpuVkVertices 67108863 0
check_access 67108863 gpuVkVertices 67108863 1
check_access reject gpuVkVertices 2 1
check_access reject gpuVkVertices 67108864 1
check_access reject gpuVkVertices 3 2
check_access 0 gpuMeshRange 16777216 3 1 0 3 16777215 0 0
check_access reject gpuMeshRange 16777216 3 1 0 3 16777216 0 0
# All six admitted image barriers, including a complete replacement
# after sampling. Only the first full upload can start from undefined.
barrier() {
    check_access "$1" gpuVkBarrier 0 0 0 0 "$2" "$3" "$4"
}
barrier '1 1 4096 0 4096' 0 7 1
barrier '1 4096 128 4096 32' 7 5 0
barrier '1 4224 4096 4128 4096' 5 7 0
barrier '1 4224 4096 4128 4096' 5 7 1
barrier '1 4224 4096 4128 2048' 5 6 0
barrier '1 4096 128 2048 32' 6 5 0
barrier '1 1024 4096 256 2048' 2 6 0
barrier reject 0 7 0
barrier reject 0 6 1
barrier reject 0 5 1
barrier reject 2 5 0
barrier reject 7 6 0
barrier reject 6 7 0
vk_wrap() {
    case "$1" in 0) echo 0 ;; 1) echo 2 ;; 2) echo 1 ;; esac
}
wrap_value() {
    case "$1" in 0) echo 10497 ;; 1) echo 33071 ;; 2) echo 33648 ;; esac
}
for filter in 0 1; do
    for u in 0 1 2; do
        vk_u=$(vk_wrap "$u")
        for v in 0 1 2; do
            slot=$((filter*9+u*3+v))
            vk_v=$(vk_wrap "$v")
            check_access "$slot $((9728+filter)) $(wrap_value "$u") $(wrap_value "$v")" gpuSampler 0 0 0 "$filter" "$u" "$v"
            check_access "$slot $filter $vk_u $vk_v" gpuVkSampler 0 0 0 "$filter" "$u" "$v"
            check_access "$slot $((filter*21)) $((1+vk_u)) $((1+vk_v))" gpuDxSampler 0 0 0 "$filter" "$u" "$v"
            check_access "$slot $filter $u $v" gpuMetalSampler 0 0 0 "$filter" "$u" "$v"
        done
    done
done
check_access reject gpuSampler 0 0 0 2 0 0
check_access reject gpuSampler 0 0 0 0 3 0
check_access reject gpuSampler 0 0 0 0 0 -1
check_access reject gpuDxSampler 0 0 0 2 0 0
check_access reject gpuDxSampler 0 0 0 0 3 0
check_access reject gpuDxSampler 0 0 0 0 0 -1
check_access reject gpuMetalSampler 0 0 0 2 0 0
check_access reject gpuMetalSampler 0 0 0 0 3 0
check_access reject gpuMetalSampler 0 0 0 0 0 -1
check_access '6 0 1 3 0 3 2' gpuQuad 0 0 0 0 0 0 0 2 4 0
check_access '6 0 1 2 1 3 2' gpuQuad 0 0 0 0 0 0 0 2 4 1
check_access reject gpuQuad 0 0 0 0 0 0 1 2 6 0
check_access reject gpuQuad 0 0 0 0 0 0 2 2 5 0
check_access '1 4' gpuDispatch 0 1 1 1
check_access '1 256' gpuDispatch 0 64 1 1
check_access '2 260' gpuDispatch 0 65 1 1
check_access '65535 16776960' gpuDispatch 0 4194240 1 1
check_access reject gpuDispatch 0 4194241 1 1
check_access reject gpuDispatch 0 0 1 1
check_access reject gpuDispatch 0 1 0 1
check_access reject gpuDispatch 0 1 1 0
# Refusing a request must also tell the host not to allocate it.
sed -n '/^intent GpuBudget</,/^}/p; /^proc gpuBudget /,/^}/p' stdlib/gpu_access.cl |
    sed 's/\[\] return 0;/[] return 1;/' > "$work/unsafe.cl"
status=0
native "$seed" check "$work/unsafe.cl" --strict 2>"$work/error" || status=$?
[ "$status" = 1 ] && grep -Fq 'proof-required GpuBudget' "$work/error" || {
    echo 'Expected strict rejection of an over-budget approval' >&2; exit 1
}
# The sum includes the old allocation until the driver swaps buffers.
check_access '1 32 64' gpuBudget 32 32 64 32 32
check_access '0 32 32' gpuBudget 32 32 64 32 33
check_access '1 0 64' gpuBudget 32 64 64 32 0
check_access '1 8 64' gpuBudget 0 64 64 0 8
check_access '0 0 0' gpuBudget 0 0 0 0 1
check_access '1 4611686014132420609 4611686016279904256' gpuBudget 4611686014132420609 4611686014132420609 9223372036854775807 2147483647 2147483647
check_access reject gpuBudget 10 10 20 11 1
check_access reject gpuBudget 10 9 20 1 1
check_access reject gpuBudget 10 20 19 1 1
check_access '16 16 0 0 0' gpuAllocate 0 0 0 0 0 16 0
check_access reject gpuAllocate 16 0 0 0 0 16 0
check_access reject gpuHost 16 0 0 0 1 1 8 0
check_access '8 16 8 0 0' gpuHost 16 0 0 0 1 0 8 0
check_access reject gpuTransfer 16 8 0 0 0 0 9 0 0
check_access '0 16 8 1 0' gpuTransfer 16 8 0 0 0 0 8 0 0
check_access '8 16 8 1 0' gpuHost 16 8 1 0 0 0 8 0
check_access reject gpuHost 16 8 1 0 1 0 8 0
check_access reject gpuTransfer 16 8 1 0 1 0 8 0 1
check_access '2 16 8 2 2' gpuTransfer 16 8 1 0 1 0 8 1 1
check_access reject gpuTransfer 16 8 2 2 0 0 8 1 2
check_access '1 16 8 3 2' gpuTransfer 16 8 2 2 0 0 8 2 2
check_access reject gpuTransfer 16 8 3 2 1 8 8 2 3
check_access '6 16 16 4 4' gpuTransfer 16 8 3 2 1 8 8 3 3
check_access '4 16 16 5 5' gpuTransfer 16 16 4 4 1 0 8 4 4
check_access reject gpuAllocate 16 16 5 5 1 32 4
check_access reject gpuAllocate 16 16 5 5 2 0 4
check_access '32 32 0 0 0' gpuAllocate 16 16 5 5 1 32 5
check_access '0 0 0 0 0' gpuAllocate 32 0 0 0 2 0 5
check_access reject gpuAllocate 0 0 0 0 2 0 5
# Exhausted serial, impossible histories, and a range crossing INT_MAX.
check_access reject gpuTransfer 16 8 0 0 0 0 8 0 2147483647
check_access reject gpuTransfer 16 8 1 2 0 0 8 2 2
check_access reject gpuTransfer 16 8 2 1 0 0 8 1 1
check_access reject gpuTransfer 16 0 1 0 1 0 8 1 1
check_access reject gpuTransfer 2147483647 2147483647 0 0 1 2147483647 1 0 0
check_access '0 2147483647 2147483647 2147483647 2147483647' gpuTransfer 2147483647 0 0 0 1 0 2147483647 0 2147483646
native "$seed" build "$project" gpuSequence --strict --separate -o "$work/gpuSequence"
check_access 1 gpuSequence 25165824 2
check_access reject gpuSequence 25165824 1
native "$seed" build "$project" gpuPair --strict --separate -o "$work/gpuPair"
check_access 1 gpuPair 1 2
check_access 2 gpuPair 65 2
check_access 65535 gpuPair 4194240 2
check_access reject gpuPair 65 1
check_access reject gpuPair 4194241 2

# Reject broken callers during compilation, before any driver exists.
cp "$project" stdlib/gpu.cl stdlib/gpu_camera.cl stdlib/gpu_access.cl stdlib/gpu_schedule.cl stdlib/gpu_gl.cl stdlib/gpu_vk.cl stdlib/gpu_dx.cl stdlib/gpu_metal.cl stdlib/gpu_mesh.cl "$work/"
reject_sequence() {
    sed "$1" stdlib/gpu_sequence.cl > "$work/gpu_sequence.cl"
    status=0
    native "$seed" build "$work/gpu.clproj" gpuSequence --strict --separate -o "$work/bad" 2>"$work/error" || status=$?
    if [ "$status" != 1 ] || [ -e "$work/bad" ] || ! grep -Fq "$2" "$work/error"; then
        cat "$work/error" >&2
        echo "Expected $2 before emission" >&2
        exit 1
    fi
}
reject_sequence 's/,size,ready\]/,size]/' 'missing-dependency ready'
reject_sequence 's/,size,ready,1)/,size,ready-1,1)/' 'precondition GpuTransfer'
reject_sequence 's/,0,completed)/,0,completed-1)/' 'precondition GpuAllocate'
reject_sequence 's/,groups,capacity,padded\]/,groups,capacity]/' 'missing-dependency padded'
reject_sequence 's/(lanes+63)%64/(lanes+62)%64/' 'precondition GpuActiveBindings'
reject_sequence 's/dx\[0\]==lanes/dx[0]==lanes*4/' 'assertion proof required'
reject_sequence 's/Read,0,bytes,1,1)/Read,0,bytes,0,1)/' 'precondition GpuTransfer'
reject_sequence 's/Write,0,bytes,1,1)/Write,0,bytes,0,1)/' 'precondition GpuTransfer'
reject_sequence 's/Read,0,uploaded,completed)/Read,0,uploaded,completed-1)/' 'precondition GpuHost'
reject_sequence 's/\[gpuSchedule,d,a\]/[gpuSchedule,d]/' 'missing-dependency a'
reject_sequence 's/gpuSchedule(d,a,0,3)/gpuSchedule(d,a,0,1)/' 'precondition GpuSchedule'
reject_sequence 's/\[join\] return join;/[join] return join-1;/' 'postcondition GpuForkJoin'
reject_sequence 's/Read,0,length,completed)/Read,0,length,completed-1)/' 'precondition GpuHost'
reject_sequence 's/Write,0,length,submitted+2,submitted+2)/Write,0,length,submitted+1,submitted+2)/' 'precondition GpuTransfer'
reject_sequence 's/upload,BufferOp.Release,0,submitted+1)/upload,BufferOp.Release,0,submitted)/' 'precondition GpuAllocate'

# Keep the contracts intact, then independently break each implementation.
cp stdlib/gpu_sequence.cl "$work/"
reject_image_rule() {
    source_file=${3:-gpu_mesh.cl}
    sed "$1" "stdlib/$source_file" > "$work/$source_file"
    status=0
    native "$seed" check "$work/gpu.clproj" --strict --separate >"$work/out" 2>"$work/error" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$2" "$work/error"; then
        cat "$work/error" >&2
        echo "Expected $2 in image rules" >&2
        exit 1
    fi
}
reject_image_rule '/return depth==0/s/color\*2/color/' 'proof-required GpuImageBytes'
reject_image_rule '/return ((height/s/(height-1)\*columns+width/(height-1)*width+columns/' 'proof-required GpuTexelRegion'
reject_image_rule '/\[settings,v\]/s/33071/10497/' 'update-value settings'
cp stdlib/gpu_mesh.cl "$work/"
reject_image_rule '/return row\*height/s/\[row,height\]/[row]/' 'missing-dependency height' gpu_dx.cl
reject_image_rule '/var row=/s/+255/+256/' 'assertion proof required' gpu_dx.cl
reject_image_rule '/\[settings,filter\]/s/21/1/' 'update-value settings' gpu_dx.cl
reject_image_rule '/\[settings,u\]/s/Clamp ? 3/Clamp ? 2/' 'update-value settings' gpu_dx.cl
reject_image_rule '/\[plan,target\]/s/128/4/' 'update-value plan' gpu_dx.cl
reject_image_rule '/\[plan,write\]/s/2048/1024/' 'update-value plan' gpu_dx.cl
cp stdlib/gpu_dx.cl "$work/"
echo 'D3D12 row pitches, image transfers and sampler settings passed'
reject_image_rule '/\[settings,u\]/s/Mirror ? 2/Mirror ? 1/' 'update-value settings' gpu_metal.cl
reject_image_rule '/return settings\[0\]/s/\*9/*8/' 'proof-required GpuMetalSampler' gpu_metal.cl
reject_image_rule '/\[offset,index\]/s/48/44/' 'update-value offset' gpu_metal.cl
reject_image_rule '/return offset\[0\]/s/48\*remaining/47*remaining/' 'proof-required GpuMetalDraw' gpu_metal.cl
reject_image_rule '/var remaining/s/\[count,index\]/[count]/' 'missing-dependency index' gpu_metal.cl
cp stdlib/gpu_metal.cl "$work/"
echo 'Metal draw offsets and sampler wire values passed'
reject_image_rule '/if (full==0/s/return 16777216/return 16777217/' 'proof-required GpuVkVertices' gpu_vk.cl
reject_image_rule '/plan\[0\]=before==5/s/4096+128/128/' 'update-value plan' gpu_vk.cl
reject_image_rule '/plan\[2\]=before==5/s/4096+32/32/' 'update-value plan' gpu_vk.cl
reject_image_rule '/plan\[3\]=after==7/s/2048/4096/' 'update-value plan' gpu_vk.cl
reject_image_rule '/\[settings,v\]/s/Clamp ? 2/Clamp ? 1/' 'update-value settings' gpu_vk.cl
echo 'Vulkan image transitions and sampler settings passed'
echo 'GPU image capacity, texture region and sampler contracts passed'
echo 'GPU transfer replay, RAW/WAR/WAW, bounds, serial and ownership checks passed'
