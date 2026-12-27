#!/bin/sh
# AMD64 input byte and LF budgets. Compiler invocations have no PATH.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
reject() {
    error=$1
    shift
    status=0
    native "$seed" "$@" > "$work/out" 2>"$work/err" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$error" "$work/err"; then
        cat "$work/err" >&2
        echo "Expected $error, status $status" >&2
        exit 1
    fi
    test ! -e "$work/rejected"
}
# A 1 MiB reader would lose part of the graph, including its final token.
native "$seed" graph compiler/self.clproj > "$work/original"
size=$(wc -c < "$work/original")
test "$size" -lt 2097152
pad=$((2097152-size))
printf '%*s' "$pad" '' > "$work/graph"
cat "$work/original" >> "$work/graph"
test "$(wc -c < "$work/graph")" -eq 2097152
native "$seed" graph "$work/graph" > "$work/back"
cmp "$work/original" "$work/back"
printf ' ' >> "$work/graph"
reject '2 MiB' check "$work/graph"

# A small checked program at the byte limit survives a cache rotation.
# Its last byte is required syntax. Neither read may depend on stale bytes
# from the last capture or on the previous iteration's counters.
printf '%s' 'intent Stay(value:0..9) -> 0..9 { uses []; ensures result==value; }
fn stay implements Stay { return [value] = value; }' > "$work/tiny"
width=$(wc -c < "$work/tiny")
printf '%*s' "$((2097152-width))" '' > "$work/full.cl"
cat "$work/tiny" >> "$work/full.cl"
printf '%s\n' "$work/warm" | native "$seed" build "$work/full.cl" stay \
    --strict --incremental -o "$work/cold" 2>"$work/log"
grep -Fq 'incremental verified=0 proof_hits=1 ' "$work/log"
grep -Fq 'native compiled=0 code_hits=1' "$work/log"
cmp "$work/cold" "$work/warm"
test "$(native "$work/warm" 7)" = 7
printf ' ' >> "$work/full.cl"
reject '2 MiB' build "$work/full.cl" stay -o "$work/rejected"
printf '%*s\000' 1048577 '' > "$work/nul"
reject 'without NUL' check "$work/nul"

# Each member and the aggregate are checked before parsing. The same
# selection starts with a member larger than the former 1 MiB cap.
cat > "$work/app.clproj" <<'EOF'
project modules [
    First "first.cl" uses [] exports [stay],
    Second "second.cl" uses [First] exports [copy]
];
EOF
printf '%s' 'intent Copy(value:0..9) -> 0..9 { uses [Stay]; ensures result==value; }
fn copy implements Copy { return [stay,value] = stay(value); }' > "$work/second.cl"
other=$(wc -c < "$work/second.cl")
printf '%*s' "$((2097152-width-other))" '' > "$work/first.cl"
cat "$work/tiny" >> "$work/first.cl"
native "$seed" check "$work/app.clproj" > "$work/normal"
native "$seed" check "$work/app.clproj" --separate > "$work/separate"
cmp "$work/normal" "$work/separate"
printf ' ' >> "$work/second.cl"
reject 'limit project bytes' check "$work/app.clproj"
native "$seed" build "$work/app.clproj" copy --separate -o "$work/expanded"
test "$(native "$work/expanded" 7)" = 7
native "$seed" check "$work/app.clproj" --module First > "$work/one"

# Keep the old location encoding. A block of LF cannot turn a line in
# one file into a line of another member. Exercise the full LF budget,
# a trailing non-LF, and one excess LF with spare bytes in the file.
printf '%*s' 1048576 '' | tr ' ' '\n' > "$work/lines"
cat "$work/lines" > "$work/first.cl"
tr '\n' ' ' < "$work/tiny" >> "$work/first.cl"
native "$seed" check "$work/first.cl" > "$work/ok"
printf ' ?' >> "$work/first.cl"
reject 'first.cl:1048577:' check "$work/first.cl"
reject 'first.cl:1048577:' check "$work/app.clproj" --separate
printf '\n' >> "$work/first.cl"
reject 'limit source lines' check "$work/first.cl"
reject 'limit source lines' check "$work/app.clproj" --separate
# Only the new self ABI shares the capture area. An outstanding capture
# must be checked before the read. Regular raw code keeps its own buffer.
cat > "$work/reader.cl" <<'EOF'
buffer mImage[1048576];
buffer mImage2[1048576];
buffer mOutput[1];
buffer mHost[1];
buffer mSourceWindow[2];
unverified proc machine() uses [mImage,mImage2,mOutput,mHost,mSourceWindow,capture,put,arg,read,finish,cacheOpen,cacheGet,cachePut,cacheCommit] {
    // Neither a normal program nor a noninteractive self build owns a proof store.
    [cacheOpen,cacheGet,cachePut,cacheCommit] if (cacheOpen(0) || cacheGet(1,1,0) ||
        cachePut(1,1,0,"1") || cacheCommit()) { [] return 3; }
    [mImage,mImage2,mOutput,mHost,mSourceWindow] mSourceWindow[0] = mImage[0]+mImage2[0]+mOutput[0]+mHost[0];
    [capture] capture();
    [put] put("left");
    [arg,read] var value = read(arg(1));
    [put,finish] put(finish());
    [put,value] put(value);
    [] return 0;
}
EOF
cat > "$work/reader.clproj" <<'EOF'
project ["reader.cl"];
contracts "contracts.json";
effects "effects.json";
EOF
native "$seed" preview-contracts "$work/reader.clproj" > "$work/contracts.json" 2>"$work/notice"
native "$seed" preview-effects "$work/reader.clproj" > "$work/effects.json" 2>"$work/notice"
native "$seed" exemptions "$work/reader.clproj" > "$work/reader.clproj.limits.json"
native "$seed" build "$work/reader.clproj" machine --allow-procedures -o "$work/raw"
printf 'right' > "$work/data"
test "$(native "$work/raw" "$work/data")" = leftright
native "$seed" build "$work/reader.clproj" machine --allow-procedures --self -o "$work/self"
status=0
native "$work/self" "$work/data" > "$work/out" 2> "$work/err" || status=$?
test "$status" = 1
test ! -s "$work/out"
grep -Fq 'nested capture' "$work/err"
# The page-aware self ABI borrows raw input through the scanner.
# Only interned pieces may survive a new read or capture.
cat > "$work/reader.cl" <<'EOF'
buffer mImage[1048576];
buffer mImage2[1048576];
buffer mOutput[1];
buffer mHost[1];
buffer mSourceWindow[2];
buffer mSourcePages[4096];
unverified proc machine() uses [mImage,mImage2,mOutput,mHost,mSourceWindow,mSourcePages,arg,read,part,put,capture,finish] {
    [mImage,mImage2,mOutput,mHost,mSourceWindow,mSourcePages] mSourceWindow[0] = mImage[0]+mImage2[0]+mOutput[0]+mHost[0]+mSourcePages[0];
    [arg,read] var first = read(arg(1));
    [first,part] var keep = part(first,0,2);
    [arg] if (arg(3)=="capture") {
        [capture] capture();
        [put] put("next");
        [finish] var unused = finish();
    } else {
        [arg,read] var next = read(arg(2));
    }
    [arg] if (arg(3)=="piece") { [put,keep] put(keep); }
    else { [put,first] put(first); }
    [] return 0;
}
EOF
native "$seed" preview-contracts "$work/reader.clproj" > "$work/contracts.json" 2>"$work/notice"
native "$seed" preview-effects "$work/reader.clproj" > "$work/effects.json" 2>"$work/notice"
native "$seed" exemptions "$work/reader.clproj" > "$work/reader.clproj.limits.json"
native "$seed" build "$work/reader.clproj" machine --allow-procedures --self -o "$work/borrow"
native "$seed" build "$work/reader.clproj" machine --allow-procedures -o "$work/own"
printf 'next' > "$work/next"
: > "$work/empty"
test "$(native "$work/borrow" "$work/data" "$work/next" piece)" = ri
test "$(native "$work/own" "$work/data" "$work/next" read)" = right
for op in capture read empty; do
    other=$work/next
    if [ "$op" = empty ]; then other=$work/empty; fi
    status=0
    native "$work/borrow" "$work/data" "$other" "$op" > "$work/out" 2>"$work/err" || status=$?
    test "$status" = 1
    test ! -s "$work/out"
    grep -Fq 'invalid text' "$work/err"
done
echo 'AMD64 input capacity and line positions passed'
