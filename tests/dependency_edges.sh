#!/bin/sh
# Exercise the compiler's own list contracts and then the corresponding
# source and graph readers. No host compiler is needed.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
expect() {
    wanted=$1
    cmd=$2
    shift 2
    result=$(native "$work/$cmd" "$@")
    test "$result" = "$wanted" || { echo "$cmd $*: expected $wanted, got $result" >&2; exit 1; }
}
reject() {
    status=0
    native "$seed" check "$work/bad.cl" --strict > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$1" "$work/err"; then
        cat "$work/err" >&2
        echo "expected $1, exit $status" >&2
        exit 1
    fi
}
sed -n '/^intent RecordDependency/,$p' compiler/edge_rules.cl > "$work/rules.cl"
for fn in scanEdge edgeStart indexedEdge recordDependency; do
    native "$seed" build "$work/rules.cl" "$fn" --strict -o "$work/$fn"
done
# Eight ordinary misses, then the ninth live slot, or the sentinel.
expect 65534 scanEdge 65526 65533 7 8 0 0
expect -65535 scanEdge 65526 65534 7 8 0 0
expect 0 scanEdge 65527 65535 0 8 0 0
expect -65536 scanEdge 65526 65526 7 8 0 65526
expect -65534 scanEdge 65526 65534 7 0 0 65526
expect 65526 edgeStart -65535 65526
expect 0 edgeStart -65536 65526
expect 0 edgeStart -65534 65526
# Two owners share a word. Each interval has an exclusive end.
packed=$((65534*65536+12))
expect '65534 8 65526 13 65535' indexedEdge "$packed" 1 65526 8 0 13 0 -65535 65535
expect '12 8 65526 13 65535' indexedEdge "$packed" 0 8 8 65526 13 65535 -65536 0
expect '0 8 65526 13 65535' indexedEdge "$((packed+1))" 0 8 8 65526 13 65535 -65536 0

# Only a matching first bind can change the recorded value.
expect '65534 1024' recordDependency 0 17 17 1024 65534 65526
expect '65534 1024' recordDependency 1024 17 17 1024 65534 65526
expect '-1 1024' recordDependency 1024 17 17 1 65534 65526
expect '65534 1024' recordDependency 1024 17 17 -1 65534 65526
expect '65534 0' recordDependency 0 17 17 -1 65534 65526
expect '-3 0' recordDependency 0 17 17 1 7 8
expect '-3 0' recordDependency 0 17 17 1 8 0
expect '-3 0' recordDependency 0 17 18 -1 8 8
expect '-3 0' recordDependency 0 0 17 -1 8 8
expect '-3 0' recordDependency 0 17 17 1 0 8
expect '-3 7' recordDependency 7 0 17 -1 0 8
expect '-2 0' recordDependency 0 17 0 0 8 8
expect '-1 0' recordDependency 0 0 17 1 0 8
expect '0 0' recordDependency 0 0 17 -1 0 8
expect '0 0' recordDependency 0 0 0 0 0 0

# Reversing the calls triggers both indexes on the first operand.
for n in 1 2 3 4 5 6 7 8 9 10; do
    echo "intent I$n() -> $n..$n { uses []; ensures result==$n; }"
    echo "fn f$n implements I$n { return [] = $n; }"
done > "$work/list.cl"
cat >> "$work/list.cl" <<'EOF'
intent SumAll() -> 55..55 {
    uses [I1,I2,I3,I4,I5,I6,I7,I8,I9,I10];
    ensures result==55;
}
fn sumAll implements SumAll {
    return [f1,f2,f3,f4,f5,f6,f7,f8,f9,f10] =
        f10()+f9()+f8()+f7()+f6()+f5()+f4()+f3()+f2()+f1();
}
EOF
native "$seed" graph "$work/list.cl" --strict > "$work/list.json"
native "$seed" build "$work/list.json" sumAll --strict -o "$work/sum"
expect 55 sum
sed 's/,f10]/]/' "$work/list.cl" > "$work/bad.cl"
reject 'missing-dependency f10'
sed 's/,I10]/]/' "$work/list.cl" > "$work/bad.cl"
reject 'missing-dependency I10'
sed 's/f10()+f9()/10+f9()/' "$work/list.cl" > "$work/bad.cl"
reject 'unused-dependency f10'
sed 's/,I10]/,I10,I1]/' "$work/list.cl" > "$work/bad.cl"
reject 'duplicate I1'
sed 's/"f9","f10"/"f9"/' "$work/list.json" > "$work/bad.cl"
reject 'missing-dependency f10'
sed 's/"I9","I10"/"I9"/' "$work/list.json" > "$work/bad.cl"
reject 'missing-dependency I10'
sed 's/"I9","I10"/"I9","I10","I1"/' "$work/list.json" > "$work/bad.cl"
reject 'duplicate I1'
echo 'Dependency scan, binding, lookup and diagnostics passed'
