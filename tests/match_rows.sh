#!/bin/sh
# Exercise the strict row contracts without a host toolchain or a graph reader.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
sed -n '/^intent SameNode/,/^\/\/ Variadic nodes/p' compiler/frames.cl > "$work/rows.cl"
for entry in sameNode extendMatch matchOperands; do
    native "$seed" build "$work/rows.cl" "$entry" --strict -o "$work/$entry"
done
expect() {
    wanted=$1
    entry=$2
    shift 2
    actual=$(native "$work/$entry" "$@")
    if [ "$actual" != "$wanted" ]; then
        echo "$entry $* gave $actual, expected $wanted" >&2
        exit 1
    fi
}
expect 1 sameNode id id 0 0 1 1 0 0
expect 0 sameNode id id 0 0 1 2 0 0
expect 0 sameNode call call 0 0 1 1 0 0
# All active edges must agree by position, including non-extremal edges.
expect 5 extendMatch 10 20 3 9 7 5 19 17 15
expect 5 extendMatch 10 20 3 5 7 9 15 17 19
expect 5 extendMatch 10 20 3 9 5 7 19 15 17
expect 5 extendMatch 10 20 3 9 5 5 19 15 15
expect 0 extendMatch 10 20 0 0 0 0 1 2 3
expect 1 extendMatch 10 20 1 9 0 0 19 1 2
expect 3 extendMatch 10 20 2 9 7 0 19 17 1
expect -1 extendMatch 10 20 4 9 7 5 19 17 15
expect -1 extendMatch 10 20 3 9 7 5 18 17 15
expect -1 extendMatch 10 20 3 9 7 5 19 18 15
expect -1 extendMatch 10 20 3 9 7 5 19 17 16
expect -1 extendMatch 10 20 3 9 7 5 17 19 15
expect -1 extendMatch 10 20 3 9 10 5 19 20 15
expect 7 matchOperands 10 20 6 1 7 4 4 0
expect 7 matchOperands 10 20 8 1 3 4 4 0
expect -1 matchOperands 10 20 1 1 -1 4 4 0
# An aligned zero child must fail at either cursor.
expect -1 matchOperands 10 20 1 1 "$(native "$work/extendMatch" 10 20 1 0 0 0 10 0 0)" 4 4 0
expect -1 matchOperands 20 10 1 1 "$(native "$work/extendMatch" 20 10 1 10 0 0 0 0 0)" 4 4 0
# Only a virtual each cursor may bind to the corresponding loop local.
expect -1 matchOperands 10 20 1 1 0 12 13 0
expect -1 matchOperands 10 20 1 1 0 0 1 0
expect 0 matchOperands 10 20 1 1 0 0 16383 1
expect -1 matchOperands 10 20 1 1 0 0 16384 1
expect -1 matchOperands 10 20 1 1 0 1 0 1
expect -1 matchOperands 10 20 1 1 0 1 2 1
expect -1 matchOperands 10 20 1 0 0 0 1 1

# Mutate implementations only. The original postconditions must reject them.
reject() {
    sed "/implements $1 {/,/^}/$2" "$work/rows.cl" > "$work/broken.cl"
    status=0
    native "$seed" check "$work/broken.cl" --strict > "$work/log" 2>&1 || status=$?
    if [ "$status" != 1 ] || ! grep -Eq "(proof-required|postcondition) $1" "$work/log"; then
        cat "$work/log" >&2
        echo "expected rejection of $1 $2" >&2
        exit 1
    fi
}
reject ExtendMatch 's/b-right\[1\]/b-right[0]/'
reject ExtendMatch 's/width>3/width>2/'
reject ExtendMatch 's/left\[2\]<left\[0\]/left[2]<left[1]/'
reject MatchOperands 's/targetB < 16384/targetB <= 16384/'
reject MatchOperands 's/targetA != targetB/targetA == targetB/'
reject MatchOperands 's/span >= a/span > a/'
reject MatchOperands 's/span >= b/span > b/'
