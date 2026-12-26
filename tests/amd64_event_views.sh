#!/bin/sh
# Dynamic state uses one checked fill per view and persists across events.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
reject() {
    diagnostic=$1
    shift
    status=0
    native "$seed" "$@" > "$work/out" 2> "$work/errors" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$diagnostic" "$work/errors"; then
        cat "$work/errors" >&2
        echo "Expected $diagnostic, got status $status" >&2
        exit 1
    fi
    test ! -e "$work/rejected"
}
bad_start() {
    status=0
    native "$@" </dev/null > "$work/out" || status=$?
    test "$status" = 2
    test ! -s "$work/out"
}

project=examples/scene.clproj
native "$seed" events "$project" > "$work/report"
grep -Fq '"invariant":["used","capacity"]' "$work/report"
grep -Fq '"updates":["cells","used"]' "$work/report"
grep -Fq '["cells",[0,1000000],["capacity"]]' "$work/report"
for target in linux-amd64 windows-amd64; do
    out="$work/$target"
    printf '%s\n' "$out.warm" | native "$seed" build "$project" scene --separate --target "$target" \
        --require-events "$work/report" --incremental -o "$out" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
    grep -Fq 'native compiled=0 code_hits=1' "$work/log"
    cmp "$out" "$out.warm"
done
program="$work/linux-amd64"
printf '%s\n' 42 16 -2 -1 -3 0 25 19 -1 -3 0 | native "$program" 3 0 0 > "$work/out"
printf '%s\n' 1 2 16 42 -1 2 3 3 42 25 3 | cmp - "$work/out"
# A single 8 MiB scene fits. The 128 repeated reads must not allocate
# another copy. The first item keeps its fill and only the last changes.
{
    printf '%s\n' 44 -1048576 -1
    i=0
    while [ "$i" -lt 128 ]; do printf '%s\n' -1048576; i=$((i+1)); done
} | (ulimit -v 12000; native "$program" 1048576 10 1048575) > "$work/out"
{
    printf '%s\n' 1048576 44 10
    i=0
    while [ "$i" -lt 128 ]; do printf '%s\n' 44; i=$((i+1)); done
} | cmp - "$work/out"
bad_start "$program" 3 0 4
bad_start "$program" 3 1000001 0
bad_start "$program" 0 0 0
bad_start "$program" 1048577 0 0
bad_start "$program" 3 0
(ulimit -v 7000; bad_start "$program" 1048576 0 0) 2> "$work/error"
grep -Fq 'runtime: out of memory' "$work/error"
sed 's/invariant \[used,capacity\]/invariant [used]/' "$project" > "$work/scene.clproj"
cp examples/scene.cl "$work/scene.cl"
native "$seed" check "$work/scene.clproj" >/dev/null 2> "$work/error" && exit 1
grep -Fq 'capacity' "$work/error"
# Two independent dynamic parameters borrow the same length and consume
# distinct fill values. Zero length still checks both startup arguments.
cat > "$work/history.cl" <<'EOF'
intent History<i64>(n:0..1048576, first[n]:-10.0..10.0,
        second[n]:-10.0..10.0, event:0..1) -> -10.0..10.0 {
    uses [];
    ensures result==(n==0 ? 0.0 : event==0 ? first[n-1] : second[0]);
}
proc history implements History {
    [n] if (n==0) { [] return 0.0; }
    [event,first,second,n] return event==0 ? first[n-1] : second[0];
}
EOF
native "$seed" build "$work/history.cl" history --events -o "$work/history"
printf '0\n1\n' | native "$work/history" 1048576 -2.5 7.75 > "$work/out"
printf '%s\n' -2.5 7.75 | cmp - "$work/out"
printf '0\n1\n' | native "$work/history" 0 -2.5 7.75 > "$work/out"
printf '0.0\n0.0\n' | cmp - "$work/out"
bad_start "$work/history" 0 -15.0 7.75
reject 'dynamic view requires a checked caller' build "$work/history.cl" history -o "$work/rejected"
echo 'AMD64 persistent event views passed'
