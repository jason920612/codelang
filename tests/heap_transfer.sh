#!/bin/sh
# A move consumes the source slot, preserves the mapping and its history,
# and keeps the access state across early exits and branch joins.
set -eu
seed=$1
src=examples/heap_move.cl
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
reject() {
    sed "$2" "$src" > "$work/bad.cl"
    code=0
    native "$seed" check "$work/bad.cl" > "$work/out" 2> "$work/error" || code=$?
    if [ "$code" != 1 ] || ! grep -Fq "$1" "$work/error"; then
        echo "expected $1" >&2
        cat "$work/error" >&2
        exit 1
    fi
}
native "$seed" graph "$src" > "$work/tree.json"
grep -Fq '[["move","n"],0,100]' "$work/tree.json"
native "$seed" source "$work/tree.json" > "$work/restored.cl"
native "$seed" graph "$work/restored.cl" > "$work/again.json"
cmp "$work/tree.json" "$work/again.json"
native "$seed" build "$src" transfer --strict -o "$work/direct"
printf '%s\n' "$work/warm" | native "$seed" build "$work/tree.json" transfer --strict \
    --incremental -o "$work/first" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
grep -q '^incremental verified=0 proof_hits=2' "$work/log"
cmp "$work/direct" "$work/first"
cmp "$work/first" "$work/warm"
test "$(native "$work/warm" 1048576 73)" = 73
native "$seed" build "$work/restored.cl" preserve --strict -o "$work/preserve"
test "$(native "$work/preserve" 10 2 2)" = 0
test "$(native "$work/preserve" 10 2 3)" = 0

reject 'released initial' '/var owned/s/.*/& [initial] release initial;/'
reject 'released initial' '/var owned/s/.*/& [initial,n] var next[move n]: 0..100 = initial;/'
reject 'released initial' '/var owned/s/.*/& [initial,n,item] assert initial[n-1] == item;/'
reject 'read-only frozen' '/var frozen/s/.*/& [frozen] frozen[0] = 1;/'
reject 'released frozen' '/release frozen/s/.*/& [frozen] release frozen;/'
reject 'missing-dependency initial' 's/\[initial,n\] var owned/[n] var owned/'
reject 'array-range initial' 's/var owned\[move n\]: 0\.\.100/var owned[move n]: 0..101/'
reject 'move-source initial' 's/1\.\.1048576/1..100/;s/initial\[heap n\]/initial[n]/'
reject 'move-length initial' 's/1048576, item/1048576, m:1..1048576, item/;s/initial,n\] var owned\[move n/initial,m] var owned[move m/'
reject 'state-merge initial' '/var owned/s/.*/[n] if(n==1) { [initial,n] var next[move n]: 0..100 = initial; } &/'
reject 'assertion' '/var adopted/s/.*/& [adopted,index] adopted[index] = 2;/'
reject 'missing-dependency n' 's/\[initial,n\] var owned/[initial] var owned/'
reject 'index-unit' 's/owned\[move n\]/owned[move n @Index]/'
reject 'unit-mismatch' 's/var owned\[move n\]: 0\.\.100/var owned[move n]: 0..100 @Weight/'

# The transferred descriptor is not on top. Closing the inner block
# must free only that mapping. The unrelated live array survives.
cat > "$work/scope.cl" <<'EOF'
intent Scope(move:1..8, choice:0..1) -> 7..7 { uses []; ensures result==7; }
proc scope implements Scope {
    [move] var small[move]:0..9=0;
    [small] release small;
    [move] var first[heap move]:0..9=0;
    [move] var second[heap move]:0..9=0;
    [second] second[0]=7;
    [choice] if (choice==0) {
        [first,move] var inner[move move]:0..9=first;
        [inner] inner[0]=5;
    } else {
        [first] release first;
    }
    [second] return second[0];
}
intent Empty(n:0..8) -> 0..0 { uses []; ensures result==0; }
proc empty implements Empty {
    [n] var a[heap n]=0;
    [a,n] var b[move n]=a;
    [b] release b;
    [n] var fresh[heap n]=0;
    [fresh] release fresh;
    [] return 0;
}
EOF
native "$seed" graph "$work/scope.cl" --strict > "$work/scope.json"
native "$seed" build "$work/scope.json" scope --strict -o "$work/scope"
test "$(native "$work/scope" 1 0)" = 7
test "$(native "$work/scope" 8 1)" = 7
native "$seed" build "$work/scope.cl" empty --strict -o "$work/empty"
test "$(native "$work/empty" 0)" = 0
test "$(native "$work/empty" 8)" = 0
echo 'Integer heap transfers passed'
