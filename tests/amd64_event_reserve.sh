#!/bin/sh
# Event reservation is decided before a handler borrows persistent state.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=examples/grow_scene.clproj
copy="$work/grow_scene.clproj"
reject() {
    status=0
    native "$seed" check "$copy" --separate --strict > "$work/stdout" 2> "$work/errors" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$1" "$work/errors"; then
        cat "$work/errors" >&2
        echo "expected $1, got status $status" >&2
        exit 1
    fi
}
native "$seed" events "$project" > "$work/report"
# Ensure the handler is emitted before its signature rows are reused.
cp examples/grow_scene.cl "$work/grow_scene.cl"
awk 'BEGIN { for (i=1;i<=1024;i++) {
    print "intent Unused" i "() -> 0..0 { uses []; ensures result==0; }"
    print "fn unused" i " implements Unused" i " { return [] = 0; }"
}}' > "$work/pad.cl"
sed 's/exports \[scene\]\]/exports [scene], Fill "pad.cl" uses [] exports [unused1]]/' "$project" > "$copy"
native "$seed" events "$copy" --separate > "$work/rolling"
native "$seed" build "$copy" scene --strict --separate --require-events "$work/report" -o "$work/early"
printf '%s\n' -38 2 -69 -1000001 -1000002 | native "$work/early" 1 0 0 > "$work/out"
printf '%s\n' 1 2 2 38 69 | cmp - "$work/out"
cmp "$work/report" "$work/rolling"
grep -Fq '"reserve":{"view":"cells","capacity":"capacity","request":"event"}' "$work/report"
for target in linux-amd64 windows-amd64; do
    out="$work/$target"
    printf '%s\n' "$out.warm" | native "$seed" build "$project" scene --strict --separate --target "$target" \
        --require-events "$work/report" --incremental -o "$out" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
    grep -Fq 'native compiled=0 code_hits=1' "$work/log"
    cmp "$out" "$out.warm"
done
program="$work/linux-amd64"
# Append, hit the limit, grow twice, read the old and new prefixes.
printf '%s\n' -42 -44 2 -71 4 -83 -1000001 -1000002 -1000003 -1000004 0 1 4 | native "$program" 1 0 0 > "$work/out"
printf '%s\n' 1 -1 2 2 4 3 42 71 83 -1 3 4 4 | cmp - "$work/out"
# The first request cannot fit. An out-of-range request cannot shrink
# or invalidate the owner either. Edit, read back and save all items.
printf '%s\n' -43 -68 1048576 0 -1000001 1048577 2147483647 0 -1000002 -3000099 -1000001 -1000002 4 -72 -1000003 |
    (ulimit -v 7000; native "$program" 2 0 0) > "$work/out"
printf '%s\n' 1 2 2 2 43 2 2 2 68 99 99 68 4 3 72 | cmp - "$work/out"
sed -n '11,12p;15p' "$work/out" > "$work/saved"
printf '%s\n' 99 68 72 | cmp - "$work/saved"
# Repeated replacement under a memory cap detects leaked old mappings.
i=1
while [ "$i" -le 32 ]; do
    printf '%s\n' "$((i*16384))"
    i=$((i+1))
done > "$work/requests"
(ulimit -v 12000; native "$program" 1 0 0 < "$work/requests") > "$work/out"
cmp "$work/requests" "$work/out"
sed 's/ reserve cells(capacity,event)//' "$project" > "$copy"
status=0
native "$seed" build "$copy" scene --separate --require-events "$work/report" -o "$work/rejected" 2> "$work/errors" || status=$?
test "$status" = 1 && grep -Fq 'event-mismatch' "$work/errors" || exit 1
test ! -e "$work/rejected"
# Only the manifest changes. Warm code may be reused for the handler,
# but the dispatch loop must follow the current reservation policy.
mkfifo "$work/round" "$work/progress"
native "$seed" build "$copy" scene --separate --strict --incremental -o "$work/fixed" \
    < "$work/round" 2> "$work/progress" &
pid=$!
exec 3> "$work/round" 4< "$work/progress"
complete_round() {
    while IFS= read -r line <&4; do
        case "$line" in incremental*) return 0 ;; esac
    done
    exit 1
}
complete_round
cp "$project" "$copy"
printf '%s\n' "$work/growing" >&3
complete_round
sed 's/ reserve cells(capacity,event)//' "$project" > "$copy"
printf '%s\n' "$work/fixed2" >&3
exec 3>&-
complete_round
exec 4<&-
wait "$pid"
cmp "$work/fixed" "$work/fixed2"
cmp "$program" "$work/growing"
test "$(printf '4\n' | native "$work/fixed" 1 0 0)" = 1
test "$(printf '4\n' | native "$work/growing" 1 0 0)" = 4
for clause in 'used(capacity,event)' 'cells(used,event)' 'cells(capacity,other)'; do
    sed "s/cells(capacity,event)/$clause/" "$project" > "$copy"
    reject 'event-reserve'
done
cp "$project" "$copy"
sed 's/used\[1\]/other[capacity]:0..1, used[1]/' examples/grow_scene.cl > "$work/grow_scene.cl"
reject 'event-shared-length other'
sed 's/requires used\[0\]<=capacity/requires used[0]==capacity/' examples/grow_scene.cl > "$work/grow_scene.cl"
reject 'event-growth-invariant capacity'
sed 's/requires used\[0\]<=capacity/requires cells[0]<=capacity/' examples/grow_scene.cl > "$work/grow_scene.cl"
reject 'event-growth-invariant cells'
# A zero-length allocation accepts a checked fill but growth exposes
# zeros. Old cells retain their values, even with a nonzero fill.
sed 's/invariant \[used,capacity\]/invariant []/' "$project" > "$copy"
cat > "$work/grow_scene.cl" <<'EOF'
intent Scene<i64>(capacity:0..9, cells[capacity]:-10.0..10.0, event:-9..9223372036854775807) -> -10.0..10.0 {
    uses [];
    ensures result==(capacity==0 ? 0.0 : event<0 ? cells[0] : cells[capacity-1]);
}
proc scene implements Scene {
    [capacity] if (capacity==0) { [] return 0.0; }
    [event] if (event<0) { [cells] return cells[0]; }
    [cells,capacity] return cells[capacity-1];
}
EOF
native "$seed" build "$copy" scene --strict -o "$work/real"
printf '%s\n' 0 2 -1 10 9223372036854775807 9 -1 3 9 | native "$work/real" 2 -2.5 > "$work/out"
printf '%s\n' -2.5 -2.5 -2.5 -2.5 -2.5 0.0 -2.5 0.0 0.0 | cmp - "$work/out"
printf '%s\n' 0 1 4 -4 | native "$work/real" 0 -2.5 > "$work/out"
printf '%s\n' 0.0 0.0 0.0 0.0 | cmp - "$work/out"
sed -i 's/-10\.0\.\.10\.0/1.0..10.0/g' "$work/grow_scene.cl"
reject 'event-reserve cells'
echo 'AMD64 cross-event reservations passed'
