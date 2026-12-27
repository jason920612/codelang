#!/bin/sh
# Replay the same window handler without loading a window system.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=examples/window.clproj
native "$seed" events "$project" --separate > "$work/lock"
grep -Fq '"symbol":"nextWindowEvent"' "$work/lock"
grep -Fq '"invariant":["mode","key"]' "$work/lock"
for target in windows-amd64 linux-amd64; do
    native "$seed" build "$project" windowStep --target "$target" --library \
        --separate --require-events "$work/lock" -o "$work/$target"
done
native "$seed" build examples/window_replay.clproj windowStep --strict --separate -o "$work/replay"
# State is (width, height, mode, direction, yaw, pitch).
state='0 0 0 0 0 0'
step() {
    actual=$(native "$work/replay" $state $1)
    if [ "$actual" != "$2" ]; then
        echo "before $state, event $1, expected $2, got $actual" >&2
        exit 1
    fi
    state=$(printf '%s\n' "$actual" | cut -d' ' -f2-)
}
step '1 800 600' '1 800 600 0 0 0 0'
step '2 0 0' '0 800 600 1 0 0 0'
step '4 0 0' '0 800 600 2 0 0 0'
step '6 16 -8' '1 800 600 2 0 4000 -2000'
step '7 -1 0' '0 800 600 2 -1 4000 -2000'
step '9 16 0' '1 800 600 2 -1 3040 -2000'
step '9 3000 0' '1 800 600 2 -1 -2960 -2000'
step '9 -1 0' '0 800 600 2 -1 -2960 -2000'
step '3 0 0' '0 800 600 0 0 -2960 -2000'
step '7 1 0' '0 800 600 0 0 -2960 -2000'
step '6 20 10' '0 800 600 0 0 -2960 -2000'
step '2 0 0' '0 800 600 1 0 -2960 -2000'
step '4 0 0' '0 800 600 2 0 -2960 -2000'
step '6 65535 -65535' '1 800 600 2 0 180000 -85000'
step '6 -65535 65535' '1 800 600 2 0 -180000 85000'
step '5 0 0' '0 800 600 1 0 -180000 85000'
step '7 1 0' '0 800 600 1 1 -180000 85000'
step '1 0 0' '0 0 0 1 0 -180000 85000'
step '4 0 0' '0 0 0 1 0 -180000 85000'
step '10 0 0' '0 0 0 1 0 -180000 85000'
step '1 640 360' '1 640 360 1 0 -180000 85000'
step '10 0 0' '1 640 360 1 0 -180000 85000'
step '7 1 0' '0 640 360 1 1 -180000 85000'
step '11 0 0' '-1 640 360 3 0 -180000 85000'
step '11 0 0' '-1 640 360 3 0 -180000 85000'
step '2 0 0' '-1 640 360 3 0 -180000 85000'
step '1 1024 768' '-1 640 360 3 0 -180000 85000'
status=0
native "$work/replay" 800 600 0 1 0 0 2 0 0 > "$work/out" || status=$?
test "$status" = 2 && test ! -s "$work/out" || exit 1
echo 'Window replay, pointer capture, timer, focus loss, zero extent and repeated close passed'
