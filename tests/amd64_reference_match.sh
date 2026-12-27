#!/bin/sh
# Compare checked single-file match input with the main compiler and with
# the reference frontend's existing graph path. No external C toolchain.
set -eu
seed=$1
ref=$2
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
same() {
    native "$seed" "$@" --strict > "$work/main"
    native "$ref" "$@" --strict > "$work/reference"
    cmp "$work/main" "$work/reference"
}
emit() {
    native "$seed" graph "$1" --strict > "$work/graph"
    for mode in emit-header emit-module emit-c emit-parallel; do
        native "$ref" "$mode" "$1" "$2" --strict > "$work/direct"
        native "$ref" "$mode" "$work/graph" "$2" --strict > "$work/expanded"
        cmp "$work/direct" "$work/expanded"
    done
}
reject() {
    status=0
    native "$ref" check "$work/bad.cl" --strict > "$work/out" 2> "$work/log" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$1" "$work/log"; then
        cat "$work/log" >&2
        echo "Expected $1, got exit $status" >&2
        exit 1
    fi
}
sample=examples/input_result.cl
for mode in graph source check effects contracts diagnose; do same "$mode" "$sample"; done
same context "$sample" inputResult status --links
emit "$sample" inputResult
native "$seed" source "$work/graph" > "$work/tree.cl"
for file in "$sample" "$work/graph" "$work/tree.cl"; do
    i=0
    for result in data end partial invalid too-long read-error; do
        test "$(native "$ref" run "$file" inputResult data "$i" --strict)" = "$result"
        i=$((i+1))
    done
    test "$(native "$ref" run "$file" inputResult '' 0 --strict)" = empty
done

# Both early and deferred procedures own contiguous statement ranges.
# A later heap body must not make an earlier plain entry import an allocator.
cat > "$work/mixed.cl" <<'EOF'
intent Plain(n:0..1) -> 0..1 { uses []; ensures result==n; }
proc plain implements Plain { [n] return n; }
match brace implements Brace {
    [key]
    -1..0 { [] return "{"; }
    1 { [] return "}"; }
    proof { split key at 0; }
}
intent Brace(key:-1..1) -> string {
    uses [];
    ensures result==(key>0 ? "}" : "{");
}
EOF
cat examples/heap.cl "$sample" >> "$work/mixed.cl"
same graph "$work/mixed.cl"
same context "$work/mixed.cl" --links
test "$(native "$ref" run "$work/mixed.cl" brace 0 --strict)" = '{'
test "$(native "$ref" run "$work/mixed.cl" brace 1 --strict)" = '}'
test "$(native "$ref" run "$work/mixed.cl" heapBack 4 2 73 --strict)" = 73
test "$(native "$ref" run "$work/mixed.cl" inputResult x 4 --strict)" = too-long
emit "$work/mixed.cl" heapBack
grep -q 'cl_heap_acquire' "$work/direct"
emit "$work/mixed.cl" plain
if grep -q 'cl_heap_acquire' "$work/direct"; then exit 1; fi

sed '/^    2 {/d' "$sample" > "$work/bad.cl"
reject 'match-gap status expected 2'
sed 's/^    1 {/    0 {/' "$sample" > "$work/bad.cl"
reject match-overlap
sed 's/^    \[status\]/    [line]/' "$sample" > "$work/bad.cl"
reject match-selector
sed 's/{ \[line\] return/{ [] return/' "$sample" > "$work/bad.cl"
reject 'missing-dependency line'
sed 's/^    5 {.*/    5 { [] return "wrong"; }/' "$sample" > "$work/bad.cl"
reject proof-required
sed '$d' "$sample" > "$work/bad.cl"
reject unterminated-body
sed 's/assert (status == 5)/assert (status == 4)/' "$work/tree.cl" > "$work/bad.cl"
reject 'assertion proof required'
for tail in 'buffer unsupported[1];' 'unverified proc unchecked() uses [] { [] return 0; }'; do
    { cat "$sample"; echo "$tail"; } > "$work/bad.cl"
    reject reference-checked-only
done
echo 'Reference match dispatch, graphs, checks and C exports passed'
