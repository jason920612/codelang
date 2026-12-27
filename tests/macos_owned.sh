#!/bin/sh
# The native target allocates a named result without consuming its cells from argv.
set -eu
if [ "$#" != 1 ]; then echo "Usage: $0 CLARM" >&2; exit 2; fi
arm=$1
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/codelang-owned.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
compile() {
    source_file=examples/heap_$1.cl
    shift
    native "$arm" graph "$source_file" > "$work/graph"
    native "$arm" source "$work/graph" > "$work/restored"
    native "$arm" graph "$work/restored" > "$work/new"
    cmp "$work/graph" "$work/new"
    for entry do
        native "$arm" build "$work/graph" "$entry" -o "$work/$entry"
        codesign --verify --strict "$work/$entry"
    done
}
expect() {
    wanted=$1
    program=$2
    shift 2
    actual=$(native "$work/$program" "$@")
    if [ "$actual" != "$wanted" ]; then
        echo "$program $* returned $actual, expected $wanted" >&2
        exit 1
    fi
}
reject() {
    reason=$1
    shift
    rc=0
    native "$arm" build "$@" -o "$work/bad" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != 1 ] || [ -s "$work/out" ] || [ -e "$work/bad" ] || ! grep -Fq "$reason" "$work/err"; then
        echo "Expected $reason for $*" >&2
        cat "$work/err" >&2
        exit 1
    fi
}
compile return create take tryTake
native "$arm" build examples/heap_return.cl create --strict -o "$work/strict"
cmp "$work/strict" "$work/create"
expect '4 0 0 0 73' create 4 73
expect 73 take 1048576 73
expect 42 tryTake 123 124 42
expect 42 tryTake 123 122 42
for args in '1' '0 4' '1 4 0' '1048577 4' '1 101'; do
    rc=0
    native "$work/create" $args > "$work/out" 2> "$work/err" || rc=$?
    test "$rc" = 2 && test ! -s "$work/out" || exit 1
done
# Compare all 1,048,576 cells including flush boundaries, using bounded lines.
native "$work/create" 1048576 91 | tr ' ' '\n' | awk '
    NR==1 { if ($0!="1048576") exit 1; next }
    NR<=1048576 { if ($0!="0") exit 1; next }
    $0!="91" {exit 1}
    END { if(NR!=1048577) exit 1 }'
compile builder make last
expect 76 make 1048576 76
expect 0 last 0
expect 100 last 1048576
sed -n '/^intent Fill/,$p' examples/heap_builder.cl | sed 's/-> 0\.\.0 {/-> heap data {/;s/ensures result==0;/ensures result==n;/;s/^    \[\] return 0;/    [data] return data;/' > "$work/whole.cl"
native "$arm" build "$work/whole.cl" fill --strict -o "$work/fill"
expect 0 fill 0
expect '3 100 100 100' fill 3
compile reserve append keep
expect 98 append 1 0 97
expect 16 append 2 2 15
expect 55 append 1024 1025 53
expect 54 append 1024 9223372036854775807 53
expect 25 keep 1 524288 1048576 25
compile capacity batch resize
expect 31 batch 1 1048576 1048576 29
expect 82 resize 1 4 5 5 80
expect 82 resize 2 5 3 5 80
expect 80 resize 3 4 3 3 80
expect 80 resize 3 4 2 6 80
expect 80 resize 1 4 5 4 80
expect 80 resize 1 4 1 1048577 80
expect 80 resize 1 4 1 9223372036854775807 80

# Admission is file-wide, even if the selected function is independent.
reject unique-intent-required examples/heap_reserve.cl keep --strict
cat examples/heap_return.cl > "$work/mixed.cl"
cat >> "$work/mixed.cl" <<'EOF'
intent Unchecked(x:0..1) -> 0..1 { uses []; ensures result==x; }
unverified fn unchecked implements Unchecked { return [x]=x; }
EOF
reject unverified-forbidden "$work/mixed.cl" take
sed 's/reserve,saved,count,capacity\]/reserve,saved,count]/' examples/heap_capacity.cl > "$work/deps.cl"
reject 'missing-dependency capacity' "$work/deps.cl" batch
sed 's/first\[n-1\]=item/first[n]=item/' examples/heap_capacity.cl > "$work/range.cl"
reject 'index-range first' "$work/range.cl" batch
sed 's/\[moved\] release moved;/[moved] release moved; [moved] release moved;/' examples/heap_return.cl > "$work/move.cl"
reject 'released moved' "$work/move.cl" take
echo 'Apple Silicon owned results, builders, growth, fallback and verification passed'
