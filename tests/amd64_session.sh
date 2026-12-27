#!/bin/sh
# Optional Linux harness. Exercise both linkers in a live compiler process.
set -eu
seed=${1:?usage: sh tests/amd64_session.sh path/to/clself}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkfifo "$work/request" "$work/log"
src=$work/input.cl

source_for() {
    cat > "$src" <<EOF
intent Leaf(x:0..9) -> 0..9 { uses []; ensures result == x; }
fn leaf implements Leaf { return [x] = $1; ${4-} }
intent Middle(x:0..9) -> 0..9 { uses [Leaf]; ensures result == x; }
fn middle implements Middle { return [leaf,x] = leaf(x); }
intent Root(x:0..9) -> 0..9 { uses [$2]; ensures result == x; }
fn root implements Root { return [$3,x] = $3(x); }
EOF
}

round() {
    out=$work/$target-$1
    if [ "$1" != first ]; then printf '%s\n' "$out" >&3; fi
    counts=
    while IFS= read -r line <&4; do
        case $line in
            native*) counts=$line ;;
            incremental*) break ;;
            verify*) ;;
            *) echo "$line" >&2; exit 1 ;;
        esac
    done
    if [ "$counts" != "native compiled=$2 code_hits=$3" ]; then
        echo "$target $1 unexpected code counts '$counts'" >&2
        exit 1
    fi
    if [ "$#" -eq 4 ]; then
        case "$line" in
            "incremental verified=$4 proof_hits=$((3-$4)) "*) ;;
            *) echo "$target $1 unexpected proof counts '$line'" >&2; exit 1 ;;
        esac
    fi
    PATH='' "$seed" build "$src" root --target "$target" --strict -o "$out.cold"
    cmp "$out" "$out.cold"
    if [ "$target" = linux-amd64 ]; then
        test "$(PATH='' "$out" 5)" = 5
        test "$(PATH='' "$out" 2)" = 2
    fi
}

for target in linux-amd64 windows-amd64; do
    source_for x Middle middle
    PATH='' "$seed" build "$src" root --strict --target "$target" --incremental \
        -o "$work/$target-first" < "$work/request" 2> "$work/log" &
    pid=$!
    exec 3> "$work/request" 4< "$work/log"
    round first 3 0
    round repeat 0 3
    # Adding, moving and removing a proof split must reverify only the
    # leaf. Its code and both callers remain eligible for relocation.
    source_for x Middle middle 'proof { split x at 3; }'
    round divided 0 3 1
    source_for x Middle middle 'proof { split x at 6; }'
    round shifted 0 3 1
    PATH='' "$seed" graph "$src" > "$work/graph"
    grep -Fq '"split":["x",6]' "$work/graph"
    PATH='' "$seed" source "$work/graph" > "$work/source"
    grep -Fq 'proof { split x at 6; }' "$work/source"
    round unchanged 0 3 0
    source_for x Middle middle
    round undivided 0 3 1
    # Moving both callers must not leave the old call displacements.
    source_for 'x == 5 ? 5 : x + 0' Middle middle
    round moved 1 2
    round branches 0 3
    source_for x Leaf leaf
    round bypass 2 0
    # Middle was unreachable for one round. Its old slot is stale.
    source_for x Middle middle
    round restored 2 1
    exec 3>&- 4<&-
    wait "$pid"
done
echo 'AMD64 fragment and relocation checks passed'
