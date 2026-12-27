#!/bin/sh
# Run on Apple Silicon with the native application compiler. Optional
# clref supplies a second result for each decimal and array example.
set -eu
if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
    echo 'Usage: sh tests/macos_numbers.sh CLARM [CLREF]' >&2
    exit 2
fi
arm=$1
ref=${2-}
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/codelang-decimal.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
sh tests/backend_parity.sh native "$arm"
sh tests/amd64_f64.sh "$arm" --standalone
sh tests/amd64_f32.sh "$arm" --standalone
check() {
    src=$1
    entry=$2
    expected=$3
    shift 3
    image="$work/$entry"
    if [ ! -f "$image" ]; then
        native "$arm" graph "$src" --strict > "$work/graph"
        native "$arm" build "$src" "$entry" --strict -o "$image"
        native "$arm" build "$work/graph" "$entry" --strict -o - > "$work/replay"
        cmp "$image" "$work/replay"
        codesign --verify --strict "$image"
    fi
    printf '%s\n' "$expected" > "$work/expected"
    native "$image" "$@" > "$work/actual"
    cmp "$work/expected" "$work/actual" || { echo "Mismatch for $entry $*" >&2; exit 1; }
    if [ -n "$ref" ]; then
        native "$ref" run "$src" "$entry" "$@" --strict > "$work/interpreted"
        cmp "$work/actual" "$work/interpreted"
    fi
}
check examples/f64.cl tenths 0.30000000000000004
check examples/f64.cl speed 10.438413361169102 100 9.58
check examples/vectors.cl decay '0 0.1 0.25 -0.30000000000000004 102.4' 1 2.5 -3 1024 0.1
check examples/vectors.cl axpy '0 -2.0 1.0 4.0 7.0' 2 1 2 3 4 -4 -3 -2 -1 0 0 0 0
check examples/f32.cl vertexScale '0.550000011920929 0.550000011920929 1.100000023841858' 1.1 2.2 0.5
check examples/root.cl root64 1.4142135623730951 2
check examples/root.cl root32 1.4142135381698608 2
check examples/word.cl encode 2147483649 -1.4e-45
check examples/word.cl decode 0.0 2147483648
check examples/word.cl decode -1.401298464324817e-45 2147483649
check examples/simd_slice.cl shift '4 0.0 1.5 1.25 2.0' 4 -2 1 0.5 2
check examples/simd_slice.cl shift 0 0

# A named floating output consumes no cells from argv. Force several
# flushes, then compare the final cell and the complete zeroed prefix.
sed -e 's/intent Create(/intent Create<i64>(/' -e 's/intent Take(/intent Take<i64>(/' \
    -e 's/0\.\.100/-20.0..100.0/g' -e 's/data\[0\]==0;/data[0]==0.0;/' \
    -e '/^\/\/ A pre-reserved/,$d' examples/heap_return.cl > "$work/real.cl"
check "$work/real.cl" create '4 0.0 0.0 0.0 -8.75' 4 -8.75
check "$work/real.cl" take -8.75 1025 -8.75
native "$work/create" 16384 5e-324 > "$work/large"
awk 'BEGIN {printf "16384";for(i=1;i<16384;i++)printf " 0.0";print " 5.0e-324"}' | cmp - "$work/large"

# Sample every finite decimal order, both signs and carry into the next
# order. The printed spellings must survive another complete parse.
cat > "$work/round.cl" <<'SOURCE'
intent Mirror<i64>(n:0..4096, cells[n]:f64) -> 0..4096 {
    uses [];
    updates cells[each] = cells[each];
    ensures result==n;
}
proc mirror implements Mirror {
    [] var each:0..4096=0;
    [each,n] while (each<n)
        invariant [each,n] each<=n;
        decreases [n,each] n-each;
    {
        [cells,each] cells[each]=cells[each];
        [each] each=each+1;
    }
    [n] return n;
}
SOURCE
awk 'BEGIN {
  print "5e-324"
  for (i=-323;i<=308;i++) {
     print "1.0e" i
     print "-1.23456789012345678e" i
     if (i<308) print "9.99999999999999999e" i
  }
}' > "$work/values"
native "$arm" build "$work/round.cl" mirror --strict -o "$work/mirror"
set -- $(cat "$work/values")
test "$#" = 1896
native "$work/mirror" "$#" "$@" > "$work/first"
if [ -n "$ref" ]; then
    native "$ref" run "$work/round.cl" mirror "$#" "$@" --strict > "$work/oracle"
    cmp "$work/first" "$work/oracle"
fi
set -- $(cat "$work/first")
test "$#" = 1897
native "$work/mirror" "$@" > "$work/again"
cmp "$work/first" "$work/again"

# The two runtime templates have independent literal postconditions.
mutate() {
    sed "/^proc armRealRuntime /,/^}/s|$1|$2|" compiler/macos/numeric.cl > "$work/changed.cl"
    if cmp -s compiler/macos/numeric.cl "$work/changed.cl"; then exit 1; fi
    rc=0
    native "$arm" check "$work/changed.cl" --strict > "$work/out" 2> "$work/log" || rc=$?
    test "$rc" = 1 && grep -Fq "$3 ArmRealRuntime" "$work/log" || { cat "$work/log" >&2; exit 1; }
}
mutate 0028611e 0038611e postcondition
mutate 'b.eq fp_pack' 'b.ne fp_pack' postcondition
mutate 'b.hs fp_same' 'b.hi fp_same' proof-required
echo 'Apple Silicon floating calls, decimal I/O, writable views, owned returns and template checks passed'
