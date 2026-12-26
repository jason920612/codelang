#!/bin/sh
# Replay the same window handler without loading a window system.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=examples/inspector.clproj
native "$seed" events "$project" --separate > "$work/lock"
grep -Fq '"symbol":"nextEditorEvent"' "$work/lock"
grep -Fq '"invariant":["selected","mode"]' "$work/lock"
for target in windows-amd64 linux-amd64; do
    native "$seed" build "$project" inspector --target "$target" --library \
        --separate --require-events "$work/lock" -o "$work/$target"
done
native "$seed" build examples/inspector_replay.clproj inspector --strict --separate -o "$work/replay"
# State is (selection, mode, angles A/B, UTF-8 byte counts A/B).
state='1 0 -35 42 8 8'
step() {
    actual=$(native "$work/replay" $state $1)
    if [ "$actual" != "$2" ]; then
        echo "before $state, event $1, expected $2, got $actual" >&2
        exit 1
    fi
    state=$(printf '%s\n' "$actual" | cut -d' ' -f2-)
}
step '1 2 0' '1 2 0 -35 42 8 8'
step '2 2 1' '0 2 1 -35 42 8 8'
step '3 2 0' '0 2 4 -35 42 8 8'
step '2 2 1' '0 2 4 -35 42 8 8'
step '5 2 3' '0 2 4 -35 42 8 8'
step '4 2 0' '0 2 1 -35 42 8 8'
step '5 2 0' '0 2 1 -35 42 8 8'
step '5 2 97' '0 2 1 -35 42 8 8'
step '5 2 12' '1 2 1 -35 42 8 12'
step '5 1 6' '0 2 1 -35 42 8 12'
step '2 2 2' '0 2 2 -35 42 8 12'
step '6 2 -181' '0 2 2 -35 42 8 12'
step '6 2 181' '0 2 2 -35 42 8 12'
step '6 2 -15' '1 2 2 -35 -15 8 12'
step '2 2 3' '0 2 3 -35 -15 8 12'
step '10 2 81' '0 2 3 -35 -15 8 12'
step '7 2 0' '0 2 5 -35 -15 8 12'
step '2 2 3' '0 2 5 -35 -15 8 12'
step '10 2 81' '1 2 5 -35 81 8 12'
step '8 2 0' '0 2 3 -35 81 8 12'
step '10 2 -45' '0 2 3 -35 81 8 12'
step '1 1 0' '1 1 0 -35 81 8 12'
step '2 1 2' '0 1 2 -35 81 8 12'
step '6 2 22' '0 1 2 -35 81 8 12'
step '6 1 -180' '1 1 2 -180 81 8 12'
step '9 1 0' '-1 0 0 -180 81 8 12'
step '6 1 90' '-1 0 0 -180 81 8 12'
step '1 2 0' '-1 0 0 -180 81 8 12'
status=0
native "$work/replay" 0 4 10 11 8 12 1 1 0 > "$work/out" || status=$?
test "$status" = 2 && test ! -s "$work/out" || exit 1
echo 'Inspector selection, IME, focused fields, drag capture and teardown passed'
