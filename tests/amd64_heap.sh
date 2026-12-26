#!/bin/sh
# Heap arrays on AMD64: proofs, native runs, operating-system mappings,
# exhaustion, both import layouts and reuse against cold builds.
# The compiler and its generated programs run with an empty PATH.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
expect() {
    want=$1
    shift
    got=$(native "$@")
    if [ "$got" != "$want" ]; then
        echo "expected $want from $*, got $got" >&2
        exit 1
    fi
}
reject() {
    code=$1
    shift
    status=0
    native "$seed" "$@" > "$work/out" 2> "$work/error" || status=$?
    if [ "$status" = 0 ] || ! grep -q " $code" "$work/error"; then
        echo "expected $code from $*" >&2
        cat "$work/error" >&2
        exit 1
    fi
}

# Exercise binary64 declarations through the AMD64 heap range reader.
cat > "$work/mixed.cl" <<'SOURCE'
intent Pair<i64>(n: 2..1048576, x: -4.0..4.0) -> -8.0..8.0 {
    uses [];
    ensures result == x + x;
}
proc pair implements Pair {
    [n] var data[heap n]: -8.0..8.0 = 0.0;
    [data,x] data[0,2] = x;
    [data,x] data[0,2] = data[0,2] + x;
    [data] return data[1];
}
SOURCE
native "$seed" graph "$work/mixed.cl" > "$work/mixed.json"
native "$seed" source "$work/mixed.json" > "$work/mixed-src.cl"
native "$seed" build "$work/mixed-src.cl" pair --strict -o "$work/mixed"
expect -2.5 "$work/mixed" 2 -1.25
expect -2.5 "$work/mixed" 1048576 -1.25
cat > "$work/badsize.cl" <<'SOURCE'
intent Check<i64>(n: 5.0e-324..1.0e-323) -> 0..0 {
    uses [];
    ensures result==0;
}
proc checkSize implements Check {
    [n] var a[heap n]: 0..1 = 0;
    [a] return a[0];
}
SOURCE
reject 'type f64 length' check "$work/badsize.cl" --strict

# One million cells, the empty case and an early return that frees.
native "$seed" check examples/heap.cl > "$work/report"
grep -q '^VERIFIED heapBack implements HeapBack' "$work/report"
grep -q '^VERIFIED churn implements Churn' "$work/report"
native "$seed" build examples/heap.cl heapBack -o "$work/back"
expect 42 "$work/back" 1000000 999999 42
expect 0 "$work/back" 0 0 42
expect 0 "$work/back" 5 9 42
native "$seed" build examples/heap.cl churn -o "$work/churn"
expect 1000 "$work/churn" 500000 1000

# Source and graph forms carry the same marker.
native "$seed" graph examples/heap.cl > "$work/heap.json"
grep -q '\[\["heap","n"\],-100,100\]' "$work/heap.json"
native "$seed" check "$work/heap.json" > /dev/null
native "$seed" source examples/heap.cl > "$work/direct.cl"
native "$seed" source "$work/heap.json" > "$work/round.cl"
cmp "$work/direct.cl" "$work/round.cl"
grep -q 'var data\[heap n\]: -100..100 = 0;' "$work/round.cl"

# Each round maps two arrays and returns both. A limit below one round's
# request ends with the runtime message and the checked failure status.
status=0
(ulimit -v 5000; native "$work/churn" 500000 10) > "$work/out" 2> "$work/error" || status=$?
test "$status" = 2
test ! -s "$work/out"
test "$(cat "$work/error")" = 'runtime: out of memory'

probe() {
    printf '%s\n' "intent E($1) -> 0..9 { uses []; ensures $2; }" \
        "proc e implements E { $3 }" > "$work/probe.cl"
}
probe 'n: 0..2000000' 'result == 0' '[n] var a[heap n]: 0..9 = 0; [] return 0;'
reject 'array-size n' check "$work/probe.cl"
probe 'n: 1..100' 'result == 0' '[] var m: 1..9 = 5; [m] var a[heap m]: 0..9 = 0; [] return 0;'
reject 'unknown-value m' check "$work/probe.cl"
probe 'n: 1..100, i: 0..100' 'result >= 0' '[n] var a[heap n]: 0..9 = 0; [a,i] return a[i];'
reject 'index-range a' check "$work/probe.cl"
probe 'n: 1..100000' 'result >= 0' '[n] var a[heap n]: 0..9 = 0; [a] return a[2000];'
reject 'index-range a' check "$work/probe.cl"
probe 'n: 1..100' 'result >= 0' '[n] var a[heap n]: 0..9 = 0; [a] release a; [a] return a[0];'
reject 'released a' check "$work/probe.cl"
probe 'n: 1..500000' 'result == 1' \
    '[n] var a[heap n]: 0..9 = 0; [a] a[0] = 1; [a,n] a[n-1] = 5; [a] return a[0];'
reject 'proof-required E' check "$work/probe.cl"
probe 'n: 3000..500000' 'result == 0' \
    '[n] var a[heap n]: 0..9 = 0; [a] a[2000] = 1; [a] return a[2000];'
reject 'postcondition E' check "$work/probe.cl"
probe 'n: 3000..500000, i: 1024..2999, j: 1024..2999' 'result == 7' \
    '[n] var a[heap n]: 0..9 = 0; [a,i] a[i] = 7; [a,j] a[j] = 3; [a,i] return a[i];'
reject 'proof-required E' check "$work/probe.cl"
probe 'n: 3000..500000, i: 1024..2999' 'result == 7' \
    '[n] var a[heap n]: 0..9 = 0; [a,i] a[i] = 7; [a,i] return a[i];'
native "$seed" check "$work/probe.cl" > /dev/null

# Exercise both signs of the largest possible gap, then forward a loop
# write to the last cell. Its half-open region ends at 1048576 and must
# preserve the preceding cell, even after earlier individual stores.
cat > "$work/windows.cl" <<'END'
intent Copy(dst[1]: 0..9, src[1]: 0..9) -> 0..0 {
    uses [];
    updates dst[0] = src[0];
    ensures result == 0;
}
proc copy implements Copy {
    [dst,src] dst[0] = src[0];
    [] return 0;
}
intent Across(n: 1048576..1048576, rounds: 0..1) -> 0..9 {
    uses [Copy];
    ensures result == 7;
}
proc across implements Across {
    [n] var a[heap n]: 0..9 = 0;
    [a] a[0] = 7;
    [copy,a] var out: 0..0 = copy(a[1048575,1], a[0,1]);
    [a] a[0] = 0;
    [copy,a] var back: 0..0 = copy(a[0,1], a[1048575,1]);
    [a] a[1048574] = a[0];
    [] var i: 0..1 = 0;
    [i,rounds] while (i < rounds)
        invariant [i,rounds] i <= rounds;
        decreases [rounds,i] rounds - i;
    {
        [copy,a] var step: 0..0 = copy(a[1048575,1], a[1,1]);
        [i] i = i + 1;
    }
    [a] return a[1048574];
}
END
native "$seed" build "$work/windows.cl" across -o "$work/across"
expect 7 "$work/across" 1048576 1
sed '/var step/s/1048575/1048574/' "$work/windows.cl" > "$work/inside.cl"
reject 'proof-required Across' check "$work/inside.cl"
sed '/var step/s/a\[1,1\]/a[1048575,1]/' "$work/windows.cl" > "$work/shared.cl"
reject 'update-alias' check "$work/shared.cl"

# An event loop allocates and frees once per line. Its Windows image
# uses the wider import table, and the plain one the default width.
cat > "$work/events.cl" <<'END'
intent Tick(total[1]: 0..1000000, n: 1..100000, event: string) -> 0..1000000 {
    uses [];
    requires total[0] < 1000000;
    updates total[0] = total[0] + 1;
    ensures result == total[0] + 1;
}
proc tick implements Tick {
    [n] var scratch[heap n]: 0..1000000 = 0;
    [total] var next: 0..1000000 = total[0] + 1;
    [scratch,n,next] scratch[n-1] = next;
    [total,scratch,n] total[0] = scratch[n-1];
    [scratch,n] return scratch[n-1];
}
END
native "$seed" build "$work/events.cl" tick --events -o "$work/tick"
test "$(printf 'a\nb\nc\n' | native "$work/tick" 0 50000 | tr '\n' ' ')" = '1 2 3 '
for target in linux-amd64 windows-amd64; do
    native "$seed" build "$work/events.cl" tick --events --target "$target" -o "$work/tick-$target"
    native "$seed" build examples/heap.cl churn --target "$target" -o "$work/churn-$target"
    native "$seed" build examples/length.cl readBack --target "$target" -o "$work/plain-$target"
done
for name in VirtualAlloc VirtualFree; do
    grep -q "$name" "$work/tick-windows-amd64"
    grep -q "$name" "$work/churn-windows-amd64"
    if grep -q "$name" "$work/plain-windows-amd64"; then
        echo "plain image imports $name" >&2
        exit 1
    fi
done

# A session keeps the heap function's machine code while its callee's
# body changes. The reused image equals a cold build on both targets.
cat > "$work/input.clproj" <<'END'
project modules [
    Provider "provider.cl" uses [] exports [limit],
    Consumer "consumer.cl" uses [Provider] exports [consumer]
];
END
cat > "$work/consumer.cl" <<'END'
intent Consumer(n: 1..100000, item: 0..9) -> 0..9 {
    uses [Limit];
    ensures result == item;
}
proc consumer implements Consumer {
    [n] var data[heap n]: 0..9 = 0;
    [limit,item] var kept: 0..9 = limit(item);
    [data,n,kept] data[n-1] = kept;
    [data,n] return data[n-1];
}
END
provider() {
    cat > "$work/provider.cl" <<END
intent Limit(x: 0..9) -> 0..9 { uses []; ensures result == x; }
proc limit implements Limit {
    $1
    [x] return x;
}
END
}
mkfifo "$work/go" "$work/log"
for target in linux-amd64 windows-amd64; do
    provider '[] var spare: 0..1 = 0;'
    native "$seed" build "$work/input.clproj" consumer --target "$target" \
        --incremental -o "$work/$target-first" < "$work/go" 2> "$work/log" &
    pid=$!
    exec 3> "$work/go" 4< "$work/log"
    for step in first second; do
        if [ "$step" = second ]; then
            provider '[] var spare: 0..2 = 1;'
            printf '%s\n' "$work/$target-second" >&3
        fi
        counts=
        while IFS= read -r line <&4; do
            case $line in
                native*) counts=$line ;;
                incremental*) break ;;
                verify*) ;;
                *) echo "$line" >&2; exit 1 ;;
            esac
        done
        if [ "$step" = second ] && [ "$counts" != 'native compiled=1 code_hits=1' ]; then
            echo "$target unexpected native counts '$counts'" >&2
            exit 1
        fi
        native "$seed" build "$work/input.clproj" consumer --target "$target" -o "$work/$target-$step.cold"
        cmp "$work/$target-$step" "$work/$target-$step.cold"
    done
    exec 3>&- 4<&-
    wait "$pid"
done
expect 7 "$work/linux-amd64-second" 100000 7
