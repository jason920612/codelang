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
sh tests/heap_transfer.sh "$seed"
native "$seed" graph "$src" > "$work/tree.json"
native "$seed" context "$src" transfer --links > "$work/links"
grep -Fq '"depends":["initial","n"],"reads":[1,4],"writes":[5]' "$work/links"
for target in linux-amd64 windows-amd64; do
    out="$work/$target"
    printf '%s\n' "$out.warm" | native "$seed" build "$work/tree.json" transfer --target "$target" \
        --strict --incremental -o "$out" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
    grep -Fq 'native compiled=0' "$work/log"
    cmp "$out" "$out.warm"
done
test "$(native "$work/linux-amd64" 1 0)" = 0
# Moving the seal to the new owner and adding a proven assertion
# before release must preserve both the heap cleanup and the return.
sed '/seal owned/d; /release frozen/i\
    [saved,item] assert saved == item;\
    [frozen] seal frozen;
' "$src" > "$work/run.cl"
native "$seed" build "$work/run.cl" transfer --strict -o "$work/run"
cmp "$work/linux-amd64" "$work/run"
# One 8 MiB allocation fits. Two do not.
test "$(ulimit -v 15000; native "$work/linux-amd64" 1048576 73)" = 73
# A conditional transfer must clear the source only on its own path.
cat > "$work/path.cl" <<'EOF'
intent Path<i64>(n:0..1000000, x:-2.0..2.0) -> -2.0..2.0 {
    uses [];
    ensures result==(n==0 ? 0.0 : x);
}
proc path implements Path {
    [n] var a[heap n]:-2.0..2.0=0.0;
    [n] if (n==0) {
        [a,n] var empty[move n]:-2.0..2.0=a;
        [empty] release empty;
        [] return 0.0;
    }
    [a,x] a[0]=x;
    [n] if (n>1) {
        [a,n] var shifted[move n]:-2.0..2.0=a;
        [shifted] return shifted[0];
    }
    [a] return a[0];
}
EOF
native "$seed" build "$work/path.cl" path --strict -o "$work/path"
test "$(native "$work/path" 0 1.5)" = 0.0
test "$(native "$work/path" 1 -1.5)" = -1.5
test "$(native "$work/path" 1000000 1.5)" = 1.5
echo 'AMD64 local heap transfers passed'
