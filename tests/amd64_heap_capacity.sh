#!/bin/sh
# Visible length limits access. Physical capacity controls mapping lifetime.
set -eu
seed=$1
src=examples/heap_capacity.cl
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
native "$seed" source "$work/tree.json" > "$work/restored.cl"
native "$seed" graph "$work/restored.cl" > "$work/again.json"
cmp "$work/tree.json" "$work/again.json"
native "$seed" context "$src" batch --links > "$work/links"
grep -Fq '"depends":["reserve","n","capacity"],"reads":[1,3]' "$work/links"
grep -Fq '"depends":["reserve","saved","count","capacity"],"reads":[7,2,3]' "$work/links"
for target in linux-amd64 windows-amd64; do
    out="$work/$target"
    printf '%s\n' "$out.warm" | native "$seed" build "$work/tree.json" batch --target "$target" \
        --incremental -o "$out" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
    grep -Fq 'native compiled=0 code_hits=1' "$work/log"
    cmp "$out" "$out.warm"
done
# One mapping fits, a second does not. Equal capacity must allow the
# visible prefix to grow all the way to the end without allocation.
test "$(ulimit -v 12000; native "$work/linux-amd64" 1 1048576 1048576 29)" = 31
test "$(ulimit -v 7000; native "$work/linux-amd64" 1 2 1048576 29)" = -1
sed -e 's/capacity:1\.\.1048576, item/capacity:1..1048576, same:1..1048576, item/' \
    -e 's/count<=capacity;/count<=capacity \&\& same==capacity;/' \
    -e 's/saved,count,capacity/saved,count,same/g' "$src" > "$work/same.cl"
native "$seed" build "$work/same.cl" batch -o "$work/same"
test "$(ulimit -v 12000; native "$work/same" 1 1048576 1048576 1048576 29)" = 31
native "$seed" build "$src" resize -o "$work/resize"
test "$(native "$work/resize" 1 4 5 5 80)" = 82
test "$(native "$work/resize" 2 5 3 5 80)" = 82
test "$(native "$work/resize" 3 4 3 3 80)" = 80
test "$(native "$work/resize" 3 4 2 6 80)" = 80
test "$(native "$work/resize" 1 4 5 4 80)" = 80
test "$(native "$work/resize" 1 4 1 1048577 80)" = 80
test "$(native "$work/resize" 1 4 1 9223372036854775807 80)" = 80
test "$(ulimit -v 12000; native "$work/resize" 1 900000 10 1048576 63)" = 63
reject 'index-range first' 's/first\[n-1\]=item/first[n]=item/'
reject 'index-range first' 's/first\[n-1\]=item/first[n-1]=first[n]+item/'
reject 'missing-dependency capacity' 's/reserve,n,capacity\]/reserve,n]/'
reject 'missing-dependency capacity' 's/reserve,saved,count,capacity\]/reserve,saved,count]/'
reject 'released saved' '/var next/a\            [saved] release saved;'
# Omitting the final argument would request a capacity of count,
# which can be smaller than the mapping. The fallback is then reachable.
reject 'proof-required' 's/saved,count,capacity/saved,count/g'
cat > "$work/args.cl" <<'EOF'
intent Args<i64>(n:1..10, cap:0..100) -> 0..0 { uses []; ensures result==0; }
proc args implements Args {
    [reserve,n,cap] if (reserve(n,cap)) {
        [n] var a[heap n]:0..10=0;
        [a] return a[0];
    }
    [] return 0;
}
EOF
src="$work/args.cl"
native "$seed" check "$src" --strict
reject 'heap-capacity cap' 's/cap:0\.\.100/cap:0.0..100.0/'
reject 'heap-capacity cap' 's/cap:0\.\.100/cap:string/'
reject 'heap-capacity cap' 's/cap:0\.\.100/cap:-1..10/'
reject 'heap-capacity cap' 's/cap:0\.\.100/cap:0..100 @Bytes/'
reject 'heap-capacity' 's/reserve(n,cap)/reserve(n,cap+1)/'
reject 'array-size n' 's/n:1/n:-1/;s/,cap//g'
# Releasing a one-element prefix must return the entire 8 MiB allocation,
# including spare capacity carried across an ordinary move.
cat > "$work/churn.cl" <<'EOF'
intent Churn(n:1..1, capacity:1048576..1048576, rounds:1..128) -> 0..128 {
    uses [];
    allows result<=rounds;
}
proc churn implements Churn {
    [] var i:0..128=0;
    [i,rounds] while (i<rounds)
        invariant [i,rounds] i<=rounds;
        decreases [i,rounds] rounds-i;
    {
        [reserve,n,capacity] if (reserve(n,capacity)) {
            [n] var owner[heap n]:0..100=0;
            [owner,n] var moved[move n]:0..100=owner;
            [moved] release moved;
        } else { [i] return i; }
        [i] i=i+1;
    }
    [i] return i;
}
EOF
native "$seed" build "$work/churn.cl" churn -o "$work/churn"
test "$(ulimit -v 12000; native "$work/churn" 1 1048576 128)" = 128
# Fall-through cleanup owns the same full allocation as explicit release.
sed '/release moved/d' "$work/churn.cl" > "$work/auto.cl"
native "$seed" build "$work/auto.cl" churn -o "$work/auto"
test "$(ulimit -v 12000; native "$work/auto" 1 1048576 128)" = 128
# Only two 8 MiB arrays fit. Leaking either return path breaks the last call.
native "$seed" build tests/heap_scope.cl repeat --strict -o "$work/scopes"
test "$(ulimit -v 21000; native "$work/scopes" 1048576)" = 36
echo 'AMD64 independent heap length and capacity passed'
