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
native "$seed" context "$project" gpuStep vertex --links > "$work/links"
grep -Fq '"kind":"requires"' "$work/links"
for entry in gpuStep gpuCamera; do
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
