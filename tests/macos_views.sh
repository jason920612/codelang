#!/bin/sh
# From a checkout or the Mac offline package. All compiler runs are native.
set -eu
if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
    echo 'Usage: sh tests/macos_views.sh CLSELF [CLARM]' >&2
    exit 2
fi
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/codelang-views.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
src=examples/dynamic_views.cl
arm=$work/clarm
sh bootstrap/pack-arm64.sh "$work/packed"
if [ -d compiler/arm64-packed ]; then diff -r compiler/arm64-packed "$work/packed"; fi
native "$1" build "$work/packed/arm64.clproj" machine --allow-procedures --self -o "$arm"
codesign --verify --strict "$arm"
test "$(shasum -a 256 "$arm" | awk '{print $1}')" = "$(awk '{print $1}' bootstrap/application-arm64.sha256)"
if [ "$#" = 2 ]; then cmp "$arm" "$2"; fi

# The graph retains both length bindings and elementwise effects.
native "$arm" graph "$src" --strict > "$work/graph"
native "$arm" source "$work/graph" --strict > "$work/source"
native "$arm" graph "$work/source" --strict > "$work/again"
cmp "$work/graph" "$work/again"
native "$arm" contracts "$src" --strict > "$work/contracts"
native "$arm" effects "$src" --strict > "$work/effects"
for entry in reflect window reflectLocal adjacent mark; do
    native "$arm" build "$src" "$entry" --strict --require-contracts "$work/contracts" \
        --require-effects "$work/effects" -o "$work/$entry"
    codesign --verify --strict "$work/$entry"
    native "$arm" build "$work/graph" "$entry" --strict -o - > "$work/from-graph"
    cmp "$work/from-graph" "$work/$entry"
done
printf '%s\n' "$work/reused" | native "$arm" build "$src" window --incremental \
    --strict -o "$work/cold" 2> "$work/log"
grep -q '^incremental verified=5 proof_hits=0 ' "$work/log"
grep -q '^incremental verified=0 proof_hits=5 ' "$work/log"
cmp "$work/window" "$work/cold"
cmp "$work/window" "$work/reused"
test "$(native "$work/reflect" 0)" = 0
test "$(native "$work/reflect" 4 1 2 3 4)" = '4 99 98 97 96'
test "$(native "$work/mark" 2 17 18 42 43)" = '0 17 42'
test "$(native "$work/adjacent" 100000 200000)" = 42
test "$(native "$work/window" 0 2)" = 0
test "$(native "$work/window" 100000 100002)" = 73
test "$(native "$work/reflectLocal" 0 27)" = 27
test "$(native "$work/reflectLocal" 4 27)" = 73
native "$arm" build examples/heap_move.cl transfer --strict -o "$work/transfer"
test "$(native "$work/transfer" 1048576 73)" = 73

# The highest possible length slot must resolve to argument six, not
# to the first scalar. The empty view must consume no element.
cat > "$work/last.cl" <<'EOF'
intent Last(a:0..9,b:0..9,c:0..9,d:0..9,e:0..9,f:0..9,n:0..4,v[n]:0..9) -> 0..9 {
    uses [];
    ensures result==(n==0 ? a : v[n-1]);
}
proc last implements Last {
    [n] if (n==0) { [a] return a; }
    [v,n] return v[n-1];
}
EOF
native "$arm" build "$work/last.cl" last --strict -o "$work/last"
test "$(native "$work/last" 9 0 0 0 0 0 0)" = 9
test "$(native "$work/last" 9 0 0 0 0 0 3 2 4 6)" = 6

# Verify both sides of the static buffer cutoff and a long result.
for n in 1023 1024 10000; do
    # shellcheck disable=SC2046
    native "$work/reflect" "$n" $(awk -v n="$n" 'BEGIN {for(i=0;i<n;i++) print i%101}') > "$work/out"
    awk -v n="$n" 'BEGIN {printf "%d",n; for(i=0;i<n;i++) printf " %d",100-i%101; print ""}' | cmp - "$work/out"
done
native "$arm" build tests/amd64_command_views.cl tagged --strict -o "$work/tagged"
test "$(native "$work/tagged" 0 hello)" = hello
tag=$(printf '%04095dZ' 1)
# shellcheck disable=SC2046
native "$work/tagged" 16384 $(awk 'BEGIN {for(i=0;i<16384;i++) print 0}') "$tag" > "$work/out"
awk -v tag="$tag" 'BEGIN {printf "%s",tag; for(i=0;i<16384;i++) printf " 100"; print ""}' | cmp - "$work/out"
native "$arm" build tests/amd64_command_views.cl seven --strict -o "$work/seven"
test "$(native "$work/seven" 1 1 2 3 4 5 6 0)" = '21 21'

bad_args() {
    rc=0
    native "$@" > "$work/out" || rc=$?
    test "$rc" = 2 && test ! -s "$work/out" || exit 1
}
bad_args "$work/reflect" 3 1 2
bad_args "$work/reflect" 0 1
bad_args "$work/reflect" 2 1 101
bad_args "$work/mark" 2 17 18 42
bad_args "$work/window" 2 3
reject() {
    rc=0
    native "$arm" build "$2" "$3" --strict -o "$work/bad" > "$work/out" 2> "$work/log" || rc=$?
    if [ "$rc" != 1 ] || [ -s "$work/out" ] || [ -e "$work/bad" ] || ! grep -Fq "$1" "$work/log"; then
        cat "$work/log" >&2
        echo "Expected $1 from $2" >&2
        exit 1
    fi
}
change() {
    sed "$2" "$src" > "$work/broken.cl"
    reject "$1" "$work/broken.cl" window
}
change update-coverage 's/each < n/each < n-1/'
change update-alias 's/data\[n,n\]/data[n-1,n]/'
change update-value 's/updates data\[each\] = 100/updates data[each] = 99/'
change slice-range 's/data\[1,n\]/data[3,n]/'
change slice-length 's/reflect,data,n/reflect,data,n,size/; s/data\[1,n\]/data[1,size]/'
# Every declaration still passes the verifier, including unreachable ones.
cat "$src" examples/f64.cl examples/vectors.cl > "$work/mixed.cl"
native "$arm" build "$work/mixed.cl" window --strict -o "$work/mixed"
cmp "$work/window" "$work/mixed"
sed 's/0.1 + 0.2;/0.1 + 0.3;/' "$work/mixed.cl" > "$work/wrong.cl"
reject 'output-range tenths' "$work/wrong.cl" window
echo 'Apple Silicon dynamic views, writeback, incremental reuse and rejection passed'
