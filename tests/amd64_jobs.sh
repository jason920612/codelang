#!/bin/sh
# No thread runtime is needed for the portable gate checks.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=stdlib/jobs.clproj
for entry in jobGate jobVertex; do
    native "$seed" context "$project" "$entry" --links > "$work/$entry.json"
    grep -Fq '"kind":"requires"' "$work/$entry.json"
    for target in windows-amd64 linux-amd64; do
        native "$seed" build "$project" "$entry" --target "$target" --strict --library --separate -o "$work/$entry-$target"
    done
done
native "$seed" build "$project" jobGate --strict --separate -o "$work/gate"
ranges='0 3 5 8 3 5 8 11 11'
state='0 0 0 0 0'
step() {
    actual=$(native "$work/gate" $state $1 $ranges)
    if [ "$actual" != "$2" ]; then
        echo "$state op $1 -> $actual, expected $2" >&2
        exit 1
    fi
    state=${actual#* }
}
reject() {
    status=0
    native "$work/gate" $state $1 $2 > "$work/out" || status=$?
    test "$status" = 2 && test ! -s "$work/out" || exit 1
}
reject '0 0 1' '0 2 5 8 3 5 8 11 11'
reject '0 0 1' '0 4 5 8 3 5 8 11 11'
reject '0 0 1' '0 3 5 8 3 5 8 12 11'
step '0 0 1' '1 1 0 0 0 0'
reject '4 0 1' "$ranges"
reject '5 0 1' "$ranges"
step '2 3 1' '1 1 0 0 0 1'
reject '2 3 1' "$ranges"
step '2 1 1' '1 1 0 1 0 1'
step '2 2 1' '1 1 0 1 1 1'
reject '3 0 1' "$ranges"
step '2 0 1' '1 1 1 1 1 1'
reject '4 0 1' "$ranges"
step '3 0 1' '3 3 1 1 1 1'
step '4 0 1' '3 3 1 1 1 1'
step '5 0 1' '5 5 1 1 1 1'
reject '4 0 1' "$ranges"
for reason in stop failure; do
    state='0 0 0 0 0'
    step '0 0 1' '1 1 0 0 0 0'
    if [ "$reason" = stop ]; then
        step '1 0 1' '2 2 0 0 0 0'
        step '2 0 1' '2 2 1 0 0 0'
    else
        step '2 0 0' '2 2 1 0 0 0'
    fi
    reject '5 0 1' "$ranges"
    step '2 1 1' '2 2 1 1 0 0'
    step '2 2 1' '2 2 1 1 1 0'
    step '2 3 1' '2 2 1 1 1 1'
    step '3 0 1' '4 4 1 1 1 1'
    reject '4 0 1' "$ranges"
    step '5 0 1' '5 5 1 1 1 1'
done
echo 'Partition, overlap, early read, release, duplicate arrival, join and discard passed'
# Verify an explicit two-way split through the language's own call checks.
cp stdlib/jobs.cl "$work/jobs.cl"
cat > "$work/borrow.clproj" <<'EOF'
project modules [
    Group "jobs.cl" uses [] exports [jobGate],
    Borrow "borrow.cl" uses [Group] exports [borrow]
];
enum JobState [Fresh, Running, Stopping, Published, Discarded, Released];
enum JobOp [Start, Stop, Arrive, Join, Read, Drop];
strict;
EOF
cat > "$work/borrow.cl" <<'EOF'
intent Borrow() -> 1..1 {
    uses [JobGate];
    ensures result==1;
}
proc borrow implements Borrow {
    [] var phase[1]:0..5 @JobState=0;
    [] var done[4]:0..1=0;
    [] var begin[4]:0..1048576=0;
    [] var end[4]:0..1048576=0;
    [begin] begin[1]=2;
    [begin] begin[2]=4;
    [begin] begin[3]=4;
    [end] end[0]=2;
    [end] end[1]=4;
    [end] end[2]=4;
    [end] end[3]=4;
    [phase,done,begin,end,jobGate] var ticket:0..5 @JobState=
        jobGate(phase,done,JobOp.Start,0,1,begin,end,4);
    [ticket] assert ticket==JobState.Running;
    [] return 1;
}
EOF
native "$seed" check "$work/borrow.clproj" --separate --strict > "$work/ok"
sed 's/begin\[1\]=2/begin[1]=1/' "$work/borrow.cl" > "$work/change"
mv "$work/change" "$work/borrow.cl"
if native "$seed" check "$work/borrow.clproj" --separate --strict > "$work/log" 2>&1; then
    echo 'Overlapping static ranges were accepted' >&2
    exit 1
fi
grep -Fq 'precondition JobGate' "$work/log" || { cat "$work/log" >&2; exit 1; }
if [ -n "${2:-}" ]; then
    "$2" -std=c11 -Wall -Wextra -Werror -O2 -pthread tests/amd64_jobs.c -ldl -o "$work/host"
    native "$work/host" "$work/jobGate-linux-amd64" "$work/jobVertex-linux-amd64"
fi
