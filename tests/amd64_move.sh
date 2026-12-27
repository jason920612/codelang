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
reject 'released initial' '/var owned/a\    [initial] release initial;'
reject 'released initial' '/var owned/a\    [initial,n] var next[move n]: 0..100 = initial;'
reject 'released initial' '/var owned/a\    [initial,n,item] assert initial[n-1] == item;'
reject 'read-only frozen' '/var frozen/a\    [frozen] frozen[0] = 1;'
reject 'released frozen' '/release frozen/a\    [frozen] release frozen;'
reject 'missing-dependency initial' 's/\[initial,n\] var owned/[n] var owned/'
reject 'array-range initial' 's/var owned\[move n\]: 0\.\.100/var owned[move n]: 0..101/'
reject 'move-source initial' 's/1\.\.1048576/1..100/;s/initial\[heap n\]/initial[n]/'
reject 'move-length initial' 's/1048576, item/1048576, m:1..1048576, item/;s/initial,n\] var owned\[move n/initial,m] var owned[move m/'
reject 'state-merge initial' '/var owned/i\    [n] if(n==1) { [initial,n] var next[move n]: 0..100 = initial; }'
reject 'assertion' '/var adopted/a\    [adopted,index] adopted[index] = 2;'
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
