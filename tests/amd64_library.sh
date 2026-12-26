#!/bin/sh
# Generate both shared object formats without any external compiler.
# Optionally pass a C compiler as argument two to exercise a real C caller.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
native "$seed" check compiler/images.clproj --strict > "$work/headers"
project=examples/abi.clproj
native "$seed" contracts "$project" --separate > "$work/lock"
native "$seed" records "$project" --separate > "$work/layout"
grep -Fq '"p.x"' "$work/lock"
grep -Fq '"p.y"' "$work/lock"
for platform in linux-amd64 windows-amd64; do
    file="$work/$platform"
    printf '%s\n' "$file.warm" | native "$seed" build "$project" movePoint --library --separate \
        --require-contracts "$work/lock" --require-records "$work/layout" \
        --target "$platform" --incremental -o "$file" 2> "$work/log"
    grep -Fq 'verified=0 proof_hits=1' "$work/log"
    grep -Fq 'native compiled=0 code_hits=1' "$work/log"
    cmp "$file" "$file.warm"
done
word() {
    od -An -tu4 -j "$1" -N4 "$file" | tr -d ' '
}
file="$work/windows-amd64"
test "$(( $(word 84) & 536870912 ))" = 536870912
test "$(word 104)" = 0
test "$(word 200)" = 4096
test "$(word 208)" = 0
test "$(word 552)" = 8192
printf 'movePoint\000' > "$work/name"
dd if="$file" bs=1 skip=580 count=10 2>/dev/null | cmp - "$work/name"
file="$work/linux-amd64"
test "$(word 16)" = 4063235
test "$(word 24)" = 0
test "$(word 232)" = 2
dynamic=$(word 240)
test "$(word "$dynamic")" = 4
test "$(word "$((dynamic+152))")" = 4096
dd if="$file" bs=1 skip=$((dynamic+169)) count=10 2>/dev/null | cmp - "$work/name"
native "$seed" build examples/f32.cl vertexScale --library -o "$work/scale.so"
native "$seed" build "$project" movePoint --symbols --library -o "$work/point.so"
# Keep the export name after the selected entry has been retired.
awk 'BEGIN { for (i=1;i<=1024;i++) {
    print "intent Unused" i "() -> 0..0 { uses []; ensures result==0; }"
    print "fn unused" i " implements Unused" i " { return [] = 0; }"
} }' > "$work/unused.cl"
cp examples/abi.cl "$work/"
sed 's/exports \[movePoint\]\]/exports [movePoint], More "unused.cl" uses [] exports [unused1]]/' "$project" > "$work/rolling.clproj"
native "$seed" build "$work/rolling.clproj" movePoint --library --separate -o "$work/rolling.so"
if [ "$#" -gt 1 ]; then
    "$2" -std=c11 -O2 -Wall -Wextra -Werror tests/amd64_library.c -ldl -o "$work/host"
    for lib in linux-amd64 point.so rolling.so; do
        native "$work/host" "$work/$lib" "$work/scale.so"
    done
fi
reject() {
    status=0
    native "$seed" build "$@" --library -o "$work/rejected" > "$work/out" 2> "$work/log" || status=$?
    test "$status" != 0 && test ! -e "$work/rejected" && test ! -s "$work/out" || exit 1
}
reject "$project" movePoint --library
reject "$project" movePoint --allow-procedures
reject "$project" movePoint --events
reject examples/inspect.clproj inspect
grep -Fq 'numeric non-event entry' "$work/log"
reject examples/slots_demo.clproj lookup --separate
grep -Fq 'stack-only numeric code' "$work/log"
cat > "$work/text.cl" <<'EOF'
intent Text(value:string) -> string { uses []; ensures result==value; }
fn echoText implements Text { return [value] = value; }
EOF
reject "$work/text.cl" echoText
grep -Fq 'numeric non-event entry' "$work/log"
cat > "$work/view.cl" <<'EOF'
intent Size(n:0..100,values[n]:0..1) -> 0..100 { uses []; ensures result==n; }
fn size implements Size { return [n] = n; }
EOF
reject "$work/view.cl" size
grep -Fq 'fixed numeric arguments' "$work/log"
echo 'AMD64 shared library exports, header layouts, locks and unsupported interfaces passed'
