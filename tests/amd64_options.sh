#!/bin/sh
# Exercise all seven inputs at the CLI boundary, including the module
# name (a string handle) and the library flag before it becomes a name.
set -eu
seed=${1:-./clself}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
reject() {
    code=$1
    marker=$2
    shift 2
    result=0
    PATH='' "$seed" build "$@" -o "$work/rejected" >"$work/out" 2>"$work/log" || result=$?
    if [ "$result" != "$code" ] || ! grep -Fq "$marker" "$work/log" || [ -e "$work/rejected" ]; then
        echo "Unexpected result $result for $*" >&2
        cat "$work/log" >&2
        exit 1
    fi
}

# Stop at the first source read. A mode conflict must precede that read.
mask=0
while [ "$mask" -lt 128 ]; do
    set -- "$work/missing.cl" root
    [ $((mask & 1)) = 0 ] || set -- "$@" --allow-procedures
    [ $((mask & 2)) = 0 ] || set -- "$@" --self
    [ $((mask & 4)) = 0 ] || set -- "$@" --strict
    [ $((mask & 8)) = 0 ] || set -- "$@" --events
    [ $((mask & 16)) = 0 ] || set -- "$@" --module Core
    [ $((mask & 32)) = 0 ] || set -- "$@" --separate
    [ $((mask & 64)) = 0 ] || set -- "$@" --library
    case $((mask & 3)) in
        0) marker='cannot read file' ;;
        2) marker='clself build FILE' ;;
        1|3) if [ "$mask" -lt 4 ]; then marker='cannot read file'; else marker='clself build FILE'; fi ;;
    esac
    reject 2 "$marker" "$@"
    mask=$((mask+1))
done

# Check that each strict option reaches the actual uniqueness gate.
cp examples/guarantees.cl "$work/core.cl"
echo 'project modules [ Core "core.cl" uses [] exports [gap] ];' >"$work/core.clproj"
for flag in --events --strict --library --separate; do
    reject 1 unique-intent-required "$work/core.clproj" gap "$flag"
done
reject 1 unique-intent-required "$work/core.clproj" gap --module Core
reject 2 'clself build FILE' "$work/core.clproj" gap --module Core --module Core
reject 2 'clself build FILE' "$work/core.clproj" gap --strict --strict
reject 2 'clself build FILE' "$work/core.clproj" gap --target hlsl
reject 2 'clself build FILE' "$work/core.clproj" gap --target hlsl-compute --target linux-amd64
long=$(printf '%04100d' 0)
reject 2 'clself build FILE' "$work/core.clproj" gap --target "$long"
echo 'AMD64 verification modes passed'
