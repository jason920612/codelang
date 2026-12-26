#!/bin/sh
# Exercise the strict generic library with the actual AMD64 code generator.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
app=stdlib/mesh.clproj
native "$seed" check "$app" --strict --separate > "$work/proofs"
test "$(grep -c '^VERIFIED ' "$work/proofs")" = 17
native "$seed" context "$app" Edges_drop key.id --links > "$work/graph"
grep -Fq '"instance":"Edges","element":"Edge","field":"id"' "$work/graph"
grep -Fq '"callee":"Edges_resolve"' "$work/graph"

for entry in lifecycle split; do
    native "$seed" build "$app" "$entry" --strict -o "$work/$entry"
    printf '%s\n' "$work/$entry.warm" | native "$seed" build "$app" "$entry" --strict --separate \
        --incremental -o "$work/$entry.cold" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
    cmp "$work/$entry.cold" "$work/$entry.warm"
    grep -Fq 'incremental verified=0 proof_hits=17' "$work/log"
    # The inline topology demonstration can exceed the per-function cache
    # limit. All reusable library functions should hit in either case.
    case $entry in
        lifecycle) grep -Fq 'native compiled=0 code_hits=6' "$work/log" ;;
        split) grep -Eq 'native compiled=(1 code_hits=12|0 code_hits=13)$' "$work/log" ;;
    esac
    for exe in "$work/$entry" "$work/$entry.warm"; do
        if [ "$entry" = split ]; then
            test "$(native "$exe" 0 1)" = 132
            test "$(native "$exe" 0 2)" = 231
            for blocked in 1 2; do
                test "$(native "$exe" "$blocked" 1)" = 102
                test "$(native "$exe" "$blocked" 2)" = 201
            done
        else
            for size in 2 1048576; do
                slot=$((size-1))
                for stage in 0 1 2 3 4 5 6; do
                    case $stage in 0|4) expected=$slot ;; *) expected=0 ;; esac
                    test "$(native "$exe" "$size" "$slot" "$stage")" = "$expected"
                done
            done
        fi
    done
done

# Pass arbitrary field values, including the null key, foreign and out-of-
# range slots. An unsuccessful deletion may not even alter the pool header.
cp stdlib/pool.cl "$work/"
cat > "$work/erase.clproj" <<'EOF'
project modules [
    Edges "pool.cl" for Edge uses [] exports [Edges_drop],
    Model "erase.cl" uses [Edges] exports [erase]
];
record Edge(id:0..2147483646 @Edge, slot:0..1048575, pool:0..2147483646 @Edge);
EOF
cat > "$work/erase.cl" <<'EOF'
intent Erase(key:Edge) -> 0..6 @Edge {
    uses [Edges_Drop];
    ensures result==(key.slot>0 && key.slot<2 && key.pool!=0 && key.pool==9 &&
        key.id<2147483646 && key.id%2==1 && key.id==5 ? 6 : 5);
}
proc erase implements Erase {
    [] var cells[2]:0..2147483646 @Edge=0;
    [cells] cells[0]=9;
    [cells] cells[1]=5;
    [] var n=2;
    [Edges_drop,n,cells,key.id,key.slot,key.pool] var ok=Edges_drop(n,cells[0,n],Edge{key});
    [cells] assert cells[0]==9;
    [cells,ok] assert cells[1]==(ok==1 ? 6 : 5);
    [cells] return cells[1];
}
EOF
native "$seed" build "$work/erase.clproj" erase --strict -o "$work/erase"
test "$(native "$work/erase" 5 1 9)" = 6
test "$(native "$work/erase" 0 0 0)" = 5
test "$(native "$work/erase" 9 0 9)" = 5
test "$(native "$work/erase" 5 2 9)" = 5
test "$(native "$work/erase" 5 1048575 9)" = 5
test "$(native "$work/erase" 5 1 8)" = 5
test "$(native "$work/erase" 3 1 9)" = 5

cp "$app" stdlib/lifecycle.cl "$work/"
reject() {
    code=0
    native "$seed" check "$work/mesh.clproj" --separate --strict > "$work/out" 2> "$work/error" || code=$?
    if [ "$code" != 1 ] || ! grep -Fq "$1" "$work/error"; then
        cat "$work/error" >&2
        echo "expected $1, exit $code" >&2
        exit 1
    fi
}
sed '/var x=Edges_resolve/s/edge\./vertex./g; /var x=Edges_resolve/s/Edge{edge}/Vertex{vertex}/' stdlib/split.cl > "$work/split.cl"
reject 'record-argument Edges_resolve'
sed 's/second\[2\]=Edge{first\[2\]}/second[2]=Edge{edge}/; s/second,first/second,edge/' stdlib/split.cl > "$work/split.cl"
reject 'assertion'
sed '/if (busy!=0) {/a\        [second.slot] second[2].slot=2;' stdlib/split.cl > "$work/split.cl"
reject 'assertion'
cp stdlib/split.cl "$work/"
sed 's/^        key.pool!=0 \&\& cells\[0\]==key.pool \&\& key.id</        key.pool!=0 \&\& cells[0]!=0 \&\& key.id</' stdlib/pool.cl > "$work/pool.cl"
reject 'proof-required Vertices_Resolve'
echo 'AMD64 typed pools, stale handles, generation retirement and both sides of a split passed'
