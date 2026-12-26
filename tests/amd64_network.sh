#!/bin/sh
# Replay responses through the exact handler used by the host.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=stdlib/network.clproj
native "$seed" events "$project" --separate > "$work/events"
native "$seed" context "$project" --links > "$work/context"
for file in events context; do grep -Fq '"symbol":"tcpStream"' "$work/$file"; done
grep -Fq '"invariant":["phase","total","op","request"]' "$work/events"
for target in windows-amd64 linux-amd64; do
    native "$seed" build "$project" socketEvent --strict --library --separate --target "$target" \
        --require-events "$work/events" -o "$work/$target"
done
native "$seed" build stdlib/network_replay.clproj socketEvent --strict --separate -o "$work/replay"
state='0 0 0'
step() {
    actual=$(native "$work/replay" $state $1)
    if [ "$actual" != "$2 0 0" ]; then
        echo "$state with $1 -> $actual, expected $2 0 0" >&2
        exit 1
    fi
    state=$(printf '%s\n' "$actual" | cut -d' ' -f2-4)
}
reject() {
    status=0
    native "$work/replay" $state $1 > "$work/out" || status=$?
    test "$status" = 2 && test ! -s "$work/out" || exit 1
}
reject '5 1 1'
step '1 0 0' '0 1 0 0'
step '3 0 -1' '-1 1 0 0'
step '3 0 0' '0 1 0 0'
step '7 0 -4' '-4 5 0 0'
reject '3 0 0'
step '8 0 0' '0 7 0 0'
state='0 0 0'
step '2 0 -1' '-1 2 0 0'
step '2 0 -3' '-3 2 0 0'
step '2 0 0' '0 3 0 0'
reject '1 0 0'
reject '6 0 0'
step '6 17 4' '4 3 0 4'
step '6 13 -1' '-1 3 0 4'
step '6 13 13' '13 3 0 17'
step '5 8 -3' '-3 3 0 17'
step '5 8 7' '7 3 7 17'
step '5 1 -2' '-2 4 7 17'
reject '5 1 1'
step '6 2 2' '2 4 7 19'
step '8 0 0' '0 7 7 19'
step '8 0 0' '0 7 7 19'
reject '6 1 1'
state='0 0 0'
step '4 0 0' '0 3 0 0'
step '5 1 -4' '-4 5 0 0'
reject '5 1 1'
reject '6 1 1'
step '8 0 0' '0 7 0 0'
for event in '5 3 4' '6 2 0' '6 1 -2' '5 1 -5'; do
    state='3 5 6'
    step "$event" '-5 6 5 6'
    reject '5 1 1'
    step '8 0 0' '0 7 5 6'
done
state='3 8999999999999999999 0'
reject '5 2 2'
step '5 1 1' '1 3 9000000000000000000 0'
reject '5 1 -1'
echo 'TCP graph, lifecycle, retry, partial progress, EOF, timeout and cancellation passed'
if [ -n "${2:-}" ]; then
    "$2" -std=c11 -Wall -Wextra -Werror -O2 tests/amd64_network.c -ldl -o "$work/host"
    native "$work/host" "$work/linux-amd64"
fi
