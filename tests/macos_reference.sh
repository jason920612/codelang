#!/bin/sh
# Run on Apple Silicon, from a checkout or the offline package.
set -eu
if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
    echo 'Usage: sh tests/macos_reference.sh CLSELF [CLREF]' >&2
    exit 2
fi
seed=$1
work=$(mktemp -d "${TMPDIR:-/tmp}/codelang-ref.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
check_image() {
    codesign --verify --strict "$1"
    test "$(shasum -a 256 "$1" | awk '{print $1}')" = "$(awk '{print $1}' "$2")"
}

check_image "$seed" bootstrap/macos-arm64.sha256
LC_ALL=C awk -f bootstrap/pack-reference.awk compiler/reference.clproj > "$work/ref.cl"
if [ -f compiler/reference-packed.cl ]; then cmp "$work/ref.cl" compiler/reference-packed.cl; fi
# Check the raw ledger separately. --self is specific to the compiler.
native "$seed" exemptions "$work/ref.cl" --require-contracts compiler/reference_contracts.json \
    --require-effects compiler/reference_effects.json > "$work/limits"
cmp "$work/limits" compiler/reference.clproj.limits.json
ref=$work/clref
native "$seed" build "$work/ref.cl" main --allow-procedures --require-contracts compiler/reference_contracts.json \
    --require-effects compiler/reference_effects.json -o "$ref"
check_image "$ref" bootstrap/reference-arm64.sha256
if [ "$#" = 2 ]; then cmp "$ref" "$2"; fi
sh tests/backend_parity.sh run "$ref"
sh tests/backend_parity.sh macos "$ref" "$seed"

sh tools/arm64-graph.sh "$ref" "$seed" examples/heap.cl heapBack "$work/back"
native "$seed" build examples/heap.cl heapBack --strict -o "$work/direct"
cmp "$work/back" "$work/direct"
test "$(native "$work/back" 1000000 999999 -42)" = -42
sh tools/arm64-graph.sh "$ref" "$seed" examples/heap_move.cl transfer "$work/moved"
native "$seed" build examples/heap_move.cl transfer --strict -o "$work/native-moved"
cmp "$work/moved" "$work/native-moved"
test "$(native "$work/moved" 1048576 73)" = 73
test "$(native "$ref" run examples/heap_regions.cl across 1048576 1 --strict)" = 7

# The bridge must not omit unreachable declarations to force a mixed
# file through the integer-only ARM64 backend. All three sources run in
# the interpreter. None can become a standalone integer image as-is.
for pair in f64:tenths dynamic_views:reflectLocal vectors:halve; do
    src=examples/${pair%:*}.cl
    entry=${pair#*:}
    status=0
    sh tools/arm64-graph.sh "$ref" "$seed" "$src" "$entry" "$work/bad" \
        > "$work/out" 2>"$work/log" || status=$?
    if [ "$status" != 1 ] || [ -e "$work/bad" ] || [ -s "$work/out" ] ||
       ! grep -Fq 'ARM64 build failed' "$work/log" ||
       ! grep -Eq 'expected-integer|range ' "$work/log"; then
        cat "$work/log" >&2
        echo "Expected unsupported ARM64 graph for $src" >&2
        exit 1
    fi
done
echo 'macOS reference rebuild, numeric interpreter and checked integer bridge passed'
