#!/bin/sh
# Compare the same programs and rejection reasons on each native host.
# "reference" reads a checked source directly. "portable" and "cross"
# pass an expanded scalar graph to the original Codelang front end.
set -eu
mode=${1:-}
seed=${2:-}
case "$mode" in
    native|run|reference|portable|cross) test -n "$seed" || exit 2 ;;
    macos) test "$#" = 3 && test -n "$seed" && test -n "$3" || exit 2 ;;
    *) echo "Usage: $0 native|run|reference|portable|cross COMPILER [optional-C-compiler] or $0 macos CLREF CLSELF" >&2; exit 2 ;;
esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
expect() {
    want=$1
    shift
    got=$(native "$@")
    if [ "$got" != "$want" ]; then
        echo "$*: expected $want, got $got" >&2
        exit 1
    fi
}
reject() {
    reason=$1
    shift
    status=0
    native "$@" > "$work/out" 2> "$work/log" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$reason" "$work/log"; then
        echo "$*: expected $reason, exit $status" >&2
        cat "$work/log" >&2
        exit 1
    fi
}
evaluate() {
    src=$1
    entry=$2
    answer=$3
    shift 3
    if [ "$mode" = run ] || [ "$mode" = macos ]; then
        expect "$answer" "$seed" run "$src" "$entry" "$@" --strict
    else
        image="$work/$entry"
        if [ ! -f "$image" ]; then
            native "$seed" build "$src" "$entry" --strict -o "$image"
        fi
        expect "$answer" "$image" "$@"
    fi
}

# With an optional C compiler, count allocations and exercise the
# permitted failure paths. The generated program itself is unchanged.
hosted_case() {
    hosted_src=$1
    hosted_name=$2
    hosted_result=$3
    hosted_mode=$4
    shift 4
    hosted_image="$work/hosted-$hosted_name"
    if [ ! -f "$hosted_image.c" ]; then
        native "$ref" emit-c "$hosted_src" "$hosted_name" $hosted_mode > "$hosted_image.c"
        grep -q 'int main(' "$hosted_image.c"
        if [ -n "$cc" ]; then
            if [ "${compare_hosted:-}" = numeric ]; then
                "$cc" -O2 -std=c11 -pedantic-errors "$hosted_image.c" $mathlib -o "$hosted_image"
            else
                cp "$hosted_image.c" "$work/unit.c"
                "$cc" -O2 -std=c11 -pedantic-errors "$work/monitor.c" -o "$hosted_image"
            fi
        fi
    fi
    if [ -n "$cc" ]; then expect "$hosted_result" "$hosted_image" "$@"; fi
}

heap_monitor() {
    cat > "$work/monitor.c" <<'SOURCE'
#include <stdlib.h>
static int calls, live, peak, fail_at;
static void *counted_alloc(size_t n, size_t width) {
    if (++calls == fail_at) return NULL;
    void *p = calloc(n, width);
    if (p && ++live > peak) peak = live;
    return p;
}
static void counted_free(void *p) {
    if (p) --live;
    free(p);
}
#define calloc counted_alloc
#define free counted_free
#define main generated_main
#include "unit.c"
#undef main
static int setting(const char *key) {
#ifdef _MSC_VER
    char value[24];
    size_t size;
    if (getenv_s(&size, value, sizeof value, key)) exit(3);
    return size ? atoi(value) : -1;
#else
    const char *value = getenv(key);
    return value ? atoi(value) : -1;
#endif
}
int main(int argc, char **argv) {
    fail_at = setting("CL_FAIL_AT");
    int total = setting("CL_CALLS"), maximum = setting("CL_PEAK");
    int status = generated_main(argc, argv);
    if (live || (total >= 0 && calls != total) || (maximum >= 0 && peak != maximum)) return 3;
    return status;
}
SOURCE
}

# Compare the independent AMD64 and interpreted paths, with a fixed
# expected string so a shared formatting or operand mistake also fails.
compare_case() {
    case_src=$1
    case_fn=$2
    case_want=$3
    shift 3
    evaluate "$case_src" "$case_fn" "$case_want" "$@"
    case "$mode" in native|run) return ;; esac
    expect "$case_want" "$ref" run "$case_src" "$case_fn" "$@" --strict
    if [ "${compare_hosted:-no}" != no ]; then
        hosted_case "$case_src" "$case_fn" "$case_want" --strict "$@"
    fi
}
# The initial mapping and any permitted growth succeed in the sparse
# interpreter. The same inputs also fit on both AMD64 acceptance hosts.
reserve_case() {
    file=$1
    name=$2
    expected=$3
    shift 3
    if [ "$mode" = run ]; then
        expect "$expected" "$seed" run "$file" "$name" "$@"
        return
    fi
    if [ ! -f "$work/$name" ]; then
        native "$seed" build "$file" "$name" -o "$work/$name"
    fi
    expect "$expected" "$work/$name" "$@"
    if [ "$mode" = native ]; then return; fi
    expect "$expected" "$ref" run "$file" "$name" "$@"
    hosted_case "$file" "$name" "$expected" "" "$@"
}

common_heap() {
    compare_case examples/heap.cl heapBack 0 0 0 42
    compare_case examples/heap.cl heapBack -42 1000000 999999 -42
    compare_case examples/heap.cl churn 1000 500000 1000
    compare_case examples/heap_move.cl transfer 82 1048576 82
    compare_case examples/heap_builder.cl make 10 1025 10
    compare_case examples/heap_builder.cl last 0 0
    compare_case examples/heap_builder.cl last 100 400
    compare_case examples/heap_return.cl take 93 1048576 93
    compare_case examples/heap_return.cl tryTake 73 4 3 73
    compare_case examples/heap_return.cl tryTake 73 4 8 73
    compare_case examples/dynamic_views.cl window 0 0 2
    compare_case examples/dynamic_views.cl window 73 3 5
    compare_case examples/dynamic_views.cl adjacent 42 100000 200000
    compare_case examples/dynamic_views.cl reflectLocal 27 0 27
    compare_case examples/dynamic_views.cl reflectLocal 73 4 27
    reserve_case examples/heap_reserve.cl keep 91 1 2 1048576 91
    reserve_case examples/heap_reserve.cl append 44 4 1048576 42
    reserve_case examples/heap_reserve.cl append 43 4 3 42
    reserve_case examples/heap_reserve.cl append 43 4 9223372036854775807 42
    reserve_case examples/heap_capacity.cl batch 14 1 6 1048576 12
    reserve_case examples/heap_capacity.cl resize 50 2 8 4 8 48
    reserve_case examples/heap_capacity.cl resize 48 2 8 4 7 48
    reserve_case examples/heap_capacity.cl resize 48 2 8 4 3 48

    # The three writes share one bucket. Unlink an interior row, read
    # the other owner, then allocate again at the same sites.
    cat > "$work/collision.cl" <<'SOURCE'
intent Pair(n:262144..262144) -> 33..33 { uses []; ensures result==33; }
proc pair implements Pair {
    [n] var a[heap n]:0..99=0;
    [n] var b[heap n]:0..99=0;
    [a] a[65537]=11;
    [a] a[196608]=99;
    [b] b[0]=22;
    [a] var saved=a[65537]+a[0];
    [a] release a;
    [saved,b] return saved+b[0];
}
intent Twice(n:262144..262144) -> 66..66 { uses [Pair]; ensures result==66; }
fn twice implements Twice { return [pair,n]=pair(n)+pair(n); }
SOURCE
    compare_case "$work/collision.cl" twice 66 262144
    # Both arms share local slot numbers. The first releases before a
    # new allocation. The second returns with two active lexical scopes.
    cat > "$work/arms.cl" <<'SOURCE'
intent Arms(n:1..9, choice:0..1) -> 7..8 { uses []; ensures result==7+choice; }
proc arms implements Arms {
    [n] var outer[heap n]:0..9=0;
    [outer] outer[0]=7;
    [choice] if (choice==0) {
        [n] var first[heap n]:0..9=0;
        [first] first[0]=9;
        [first] release first;
        [n] var last[heap n]:0..9=0;
        [last,outer] last[0]=outer[0];
    } else {
        [n] var other[heap n]:0..9=0;
        [other,outer] other[0]=outer[0]+1;
        [other] return other[0];
    }
    [outer] return outer[0];
}
SOURCE
    compare_case "$work/arms.cl" arms 7 9 0
    compare_case "$work/arms.cl" arms 8 9 1
}

reference_heap() {
    compare_hosted=yes
    heap_monitor
    common_heap
    native "$seed" graph examples/heap_return.cl --strict > "$work/ret.json"
    expect 93 "$ref" run "$work/ret.json" take 1048576 93 --strict
    native "$ref" emit-c "$work/ret.json" take --strict > "$work/readback.c"
    cmp "$work/readback.c" "$work/hosted-take.c"
    if [ -n "$cc" ]; then
        status=0
        CL_FAIL_AT=1 native "$work/hosted-heapBack" 4 2 42 > "$work/out" 2> "$work/log" || status=$?
        test "$status" = 2
        test ! -s "$work/out"
        test "$(tr -d '\r' < "$work/log")" = 'runtime: out of memory'
        CL_CALLS=3 CL_PEAK=2 expect 7 "$work/hosted-arms" 9 0
        CL_CALLS=2 CL_PEAK=2 expect 8 "$work/hosted-arms" 9 1
        CL_CALLS=2000 CL_PEAK=2 expect 1000 "$work/hosted-churn" 500000 1000
        CL_CALLS=1 expect 82 "$work/hosted-transfer" 1048576 82
        CL_FAIL_AT=1 expect -1 "$work/hosted-append" 4 5 42
        CL_FAIL_AT=2 expect 43 "$work/hosted-append" 4 5 42
        CL_FAIL_AT=2 CL_CALLS=1 expect 14 "$work/hosted-batch" 1 6 1048576 12
        CL_FAIL_AT=2 CL_CALLS=2 expect 48 "$work/hosted-resize" 2 8 4 16 48
        CL_FAIL_AT=3 CL_CALLS=3 expect 91 "$work/hosted-keep" 1 2 1048576 91
        echo 'C11 heap results, allocation failures and balanced releases passed'
    fi
    compare_hosted=no
    reject 'unique-intent-required' "$ref" run examples/heap_capacity.cl batch 1 6 1048576 12 --strict
    reject runtime-budget "$ref" run examples/heap_builder.cl last 100000 --strict
    test ! -s "$work/out"
    echo 'Interpreted heap loans, transfers, reserve and release passed'
}

# Each dynamic argument expands at its declared position. Named outputs
# are zeroed without consuming an argument. Keep both entry paths aligned.
command_case() {
    command_src=$1
    command_entry=$2
    command_want=$3
    shift 3
    if [ ! -f "$work/direct-$command_entry" ]; then
        native "$seed" build "$command_src" "$command_entry" --strict -o "$work/direct-$command_entry"
    fi
    expect "$command_want" "$work/direct-$command_entry" "$@"
    expect "$command_want" "$ref" run "$command_src" "$command_entry" "$@" --strict
    hosted_case "$command_src" "$command_entry" "$command_want" --strict "$@"
}
command_reject() {
    invalid_src=$1
    invalid_entry=$2
    shift 2
    status=0
    native "$work/direct-$invalid_entry" "$@" > "$work/out" 2> "$work/log" || status=$?
    test "$status" = 2 && test ! -s "$work/out" || { echo "Native command accepted invalid $invalid_entry" >&2; exit 1; }
    status=0
    native "$ref" run "$invalid_src" "$invalid_entry" "$@" --strict > "$work/out" 2> "$work/log" || status=$?
    case "$status" in 1|2) ;; *) echo "Interpreter accepted invalid $invalid_entry" >&2; exit 1 ;; esac
    test ! -s "$work/out"
    if [ -n "$cc" ]; then
        status=0
        native "$work/hosted-$invalid_entry" "$@" > "$work/out" || status=$?
        test "$status" = 2 && test ! -s "$work/out" || { echo "C rejection or cleanup failed: $invalid_entry" >&2; exit 1; }
    fi
}
reference_command_views() {
    compare_hosted=yes
    command_case examples/dynamic_views.cl reflect '3 100 73 0' 3 0 27 100
    command_case examples/dynamic_views.cl reflect 0 0
    command_case examples/dynamic_views.cl mark '0 17 42' 2 17 18 42 43
    command_case examples/simd_slice.cl shift '3 0.0 1.125 2.0' 3 -2 0.25 2
    command_case examples/heap_return.cl create '4 0 0 0 73' 4 73
    command_case tests/amd64_module_views.cl ends 100 3 0 0 71 2 29 0
    command_case tests/amd64_module_views.cl assign '1.5 38 38 1 2 38' 38 7 3 1 2 3 1.5
    command_case tests/amd64_module_storage.cl adjust '1.0 1.0 1.0 1.5 4.0' 2 1 2 3 4 0.5
    command_case tests/amd64_module_storage.cl snapshot '2 0.0 3.5' 2 3.5 0.0
    command_case tests/amd64_module_storage.cl paint '3 0.0 0.0 1.25' 3 1.25
    command_case tests/amd64_module_storage.cl init 0 0
    command_case tests/amd64_module_storage.cl init '4 100 100 100 100' 4
    command_case tests/amd64_command_views.cl tagged 'ok' 0 ok
    command_case tests/amd64_command_views.cl tagged 'tag 73 0' 2 27 100 tag
    command_case tests/amd64_command_views.cl seven '21 21' 1 1 2 3 4 5 6 7
    native "$ref" graph tests/amd64_command_views.cl --strict > "$work/command.json"
    expect '21 21' "$ref" run "$work/command.json" seven 1 1 2 3 4 5 6 7 --strict
    native "$ref" emit-c "$work/command.json" seven --strict | cmp - "$work/hosted-seven.c"
    command_reject examples/dynamic_views.cl reflect -1
    command_reject examples/dynamic_views.cl reflect 0 7
    command_reject examples/dynamic_views.cl reflect 3 1 2
    command_reject examples/dynamic_views.cl reflect 2 1 101
    command_reject examples/dynamic_views.cl mark 2 0 1 2
    command_reject examples/heap_return.cl create 2 73 0 0
    command_reject examples/heap_return.cl create 1048577 1
    command_reject tests/amd64_module_views.cl ends 1048576 0
    command_reject tests/amd64_module_storage.cl adjust 1 1 2 0
    command_reject tests/amd64_module_storage.cl adjust 1 1e100 2 1
    command_reject tests/amd64_command_views.cl tagged 0
    # Cross the 1024-cell fixed boundary, then return the largest legal
    # sparse array. Check every element without retaining it in the shell.
    set -- 1025
    while [ "$#" -le 1025 ]; do set -- "$@" 71; done
    command_case tests/amd64_module_views.cl ends 100 "$@" 1 29
    native "$ref" run examples/heap_return.cl create 1048576 93 --strict > "$work/large"
    native "$work/direct-create" 1048576 93 | cmp - "$work/large"
    native "$ref" run tests/amd64_module_storage.cl paint 44000 -1.75 --strict > "$work/float-line"
    native "$work/direct-paint" 44000 -1.75 | cmp - "$work/float-line"
    awk 'NR!=1 || NF!=1048577 || $1!=1048576 || $NF!=93 {exit 1}
         {for (i=2;i<NF;i++) if ($i!="0") exit 1} END {if (NR!=1) exit 1}' "$work/large"
    if [ -n "$cc" ]; then
        native "$work/hosted-create" 1048576 93 | cmp - "$work/large"
        for failed in 1 2; do
            status=0
            CL_FAIL_AT=$failed native "$work/hosted-adjust" 1 1 2 1 > "$work/out" || status=$?
            test "$status" = 2 && test ! -s "$work/out" || exit 1
        done
    fi
    # A full sparse pool must not advance. A retired row at the same
    # high-water mark is reusable without extending the pool.
    sed -n '/^intent RefAcquire(/,/^proc refAcquire /p; /^proc refAcquire /,/^}/ { /^proc refAcquire /!p; }' \
        compiler/machine/reference_heap.cl > "$work/acquire.cl"
    native "$seed" build "$work/acquire.cl" refAcquire --strict -o "$work/acquire"
    expect '0 524287 0 524287' "$work/acquire" 524287 0 524287 0
    expect '42 524287 0 524287' "$work/acquire" 524287 42 524286 0
    echo 'Variable command arrays, ordered write-back, heap results and sparse pool boundaries passed'
}

# These closures have disjoint internal names. Combine them to check that
# shared helpers are guarded, even when a later module adds reserve.
reference_heap_modules() {
    for op in emit-header emit-module emit-parallel; do
        output="$work/heap_impl.c"
        if [ "$op" = emit-header ]; then output="$work/heap_api.h"; fi
        : > "$output"
        for unit in heap:heapBack heap:churn heap_return:take heap_builder:last \
                dynamic_views:window simd_slice:probe heap_capacity:resize \
                heap_capacity:batch nested:entry; do
            src="examples/${unit%:*}.cl"
            entry=${unit#*:}
            opts=--strict
            case "$unit" in
                heap_capacity:*) opts= ;;
                nested:*) src="$work/nested.cl" ;;
            esac
            native "$ref" "$op" "$src" "$entry" $opts > "$work/heap-unit.c"
            grep -Fq 'cl_heap_acquire' "$work/heap-unit.c"
            if grep -Eq '#include|calloc|free\(|exit\(|stderr|size_t' "$work/heap-unit.c"; then
                echo "Hosted dependency in $op for $entry" >&2
                exit 1
            fi
            cat "$work/heap-unit.c" >> "$output"
        done
        if [ -n "$cc" ] && [ "$op" != emit-header ]; then
            "$cc" -std=c11 -O2 -ffreestanding -nostdinc -fno-builtin -pedantic-errors \
                -c "$output" -o "$work/heap.o"
            "$cc" -std=c11 -O2 -I"$work" tests/amd64_module_heap.c "$work/heap.o" -o "$work/heap-call"
            native "$work/heap-call"
        fi
    done
    echo 'Freestanding heap modules and host declarations passed'
}

reference_view_modules() {
    for op in emit-header emit-module emit-parallel; do
        output="$work/views_impl.c"
        if [ "$op" = emit-header ]; then output="$work/views_api.h"; fi
        : > "$output"
        for symbol in reflect mark ends assign; do
            case "$symbol" in
                reflect|mark) src=examples/dynamic_views.cl ;;
                *) src=tests/amd64_module_views.cl ;;
            esac
            native "$ref" "$op" "$src" "$symbol" --strict > "$work/unit.c"
            if [ "$symbol" = reflect ] || [ "$symbol" = mark ]; then
                native "$ref" "$op" "$work/views.json" "$symbol" --strict | cmp - "$work/unit.c"
                if grep -Eq 'cl_rounding|cl_encode|double' "$work/unit.c"; then exit 1; fi
            fi
            if grep -Eq 'cl_heap_|cl_zero|#include|calloc|free\(' "$work/unit.c"; then exit 1; fi
            cat "$work/unit.c" >> "$output"
        done
        grep -Fq 'struct cl_arg_mark_2 { const long long *data; unsigned long long length; };' "$output"
        grep -Fq 'struct cl_arg_mark_1 { long long *data; unsigned long long length; };' "$output"
        grep -Fq '_V10_V00_mark' "$output"
        if [ -n "$cc" ] && [ "$op" != emit-header ]; then
            "$cc" -std=c11 -O2 -ffreestanding -nostdinc -fno-builtin -pedantic-errors \
                -c "$output" -o "$work/views.o"
            "$cc" -std=c11 -O2 -I"$work" tests/amd64_module_views.c "$work/views.o" -o "$work/views-call"
            native "$work/views-call"
        fi
    done
    echo 'Freestanding public integer views and checked borrowing passed'
}

# Public conversion and result storage use explicit, typed host callbacks.
reference_storage_modules() {
    for src in examples/simd_slice.cl examples/heap_return.cl tests/amd64_module_storage.cl; do
        native "$ref" graph "$src" --strict > "$work/$(basename "$src").json"
    done
    for op in emit-header emit-module emit-parallel; do
        output="$work/storage_impl.c"
        if [ "$op" = emit-header ]; then output="$work/storage_api.h"; fi
        : > "$output"
        for symbol in shift create adjust snapshot paint init; do
            case "$symbol" in
                shift) src=examples/simd_slice.cl ;;
                create) src=examples/heap_return.cl ;;
                *) src=tests/amd64_module_storage.cl ;;
            esac
            native "$ref" "$op" "$src" "$symbol" --strict > "$work/storage-unit.c"
            native "$ref" "$op" "$work/$(basename "$src").json" "$symbol" --strict | cmp - "$work/storage-unit.c"
            if grep -Eq '#include|calloc|free\(|exit\(|stderr|size_t' "$work/storage-unit.c"; then exit 1; fi
            cat "$work/storage-unit.c" >> "$output"
        done
        grep -Fq 'struct cl_arg_shift_1 { double *data; unsigned long long length; };' "$output"
        grep -Fq 'struct cl_arg_snapshot_1 { const double *data; unsigned long long length; };' "$output"
        grep -Fq 'struct cl_result_create cl_api_create(long long input0, long long input1);' "$output"
        grep -Fq '_F10_D10_' "$output"
        grep -Fq '_D00_D20_snapshot' "$output"
        if [ -n "$cc" ] && [ "$op" != emit-header ]; then
            "$cc" -std=c11 -O2 -ffreestanding -nostdinc -fno-builtin -pedantic-errors \
                -c "$output" -o "$work/storage.o"
            "$cc" -std=c11 -O2 -I"$work" tests/amd64_module_storage.c "$work/storage.o" -o "$work/storage-call"
            native "$work/storage-call"
        fi
    done
    echo 'Public floating views, typed results and failed allocation cleanup passed'
}

# The C caller supplies and receives typed numbers, never internal keys.
# Compare headers separately from definitions to cover the link layout.
reference_modules() {
    cat > "$work/pair.cl" <<'SOURCE'
intent Transfer<i64>(a[2]:-10.0..10.0, step:0.0..1.0, b[2]:0..9) -> 0..0 {
    uses [];
    requires a[0]+step<=10.0;
    updates a[0]=a[0]+step;
    updates b[1]=b[0];
    ensures result==0;
}
proc transfer implements Transfer {
    [a,step] a[0]=a[0]+step;
    [b] b[1]=b[0];
    [] return 0;
}
SOURCE
    cat > "$work/modules" <<END
examples/f64.cl tenths
examples/vectors.cl dot
examples/vectors.cl axpy
examples/f32.cl vertexScale
examples/f32.cl single
examples/word.cl encode
examples/word.cl decode
examples/root.cl root64
examples/root.cl root32
examples/root.cl length
$work/same.cl edge
$work/forward.cl forward
$work/text-real.cl choose
$work/round.cl separate
$work/pair.cl transfer
END
    : > "$work/api.h"
    : > "$work/serial.c"
    : > "$work/parallel.c"
    while read -r source symbol; do
        native "$ref" emit-header "$source" "$symbol" --strict >> "$work/api.h"
        for op in emit-module emit-parallel; do
            native "$ref" "$op" "$source" "$symbol" --strict > "$work/unit.c"
            if grep -Eq '#include|(^|[^_a-zA-Z])(exit|abort|calloc|free|main|sqrt|memcpy)\(' "$work/unit.c"; then
                echo "Unexpected hosted C dependency in $symbol" >&2
                exit 1
            fi
            if [ "$symbol" = dot ]; then
                native "$ref" "$op" "$work/floats.json" dot --strict \
                    --require-contracts "$work/real_contracts" --require-effects "$work/real_effects" | cmp - "$work/unit.c"
            fi
            if [ "$op" = emit-module ]; then cat "$work/unit.c" >> "$work/serial.c"
            else cat "$work/unit.c" >> "$work/parallel.c"; fi
        done
    done < "$work/modules"
    grep -Fq 'struct cl_arg_dot_0 { double data[4]; };' "$work/api.h"
    grep -Fq 'struct cl_arg_vertexScale_0 { float data[2]; };' "$work/api.h"
    grep -Fq 'struct cl_result_single { int status; float value; };' "$work/api.h"
    cat > "$work/exempt.cl" <<'SOURCE'
intent Independent<i64>(x:f64) -> f64 { uses []; ensures result==x; }
fn independent implements Independent { return [x]=x; }
intent Unchecked<i64>(x:0..9) -> 0..9 { uses []; ensures result==x; }
unverified fn unchecked implements Unchecked { return [x]=x; }
intent Relay<i64>(x:f64, y:0..9) -> 0.0..9.0 { uses [Unchecked]; allows result>=0.0; }
fn relay implements Relay { return [unchecked,y]=toF64(unchecked(y)); }
SOURCE
    for op in emit-module emit-parallel emit-header; do
        reject 'unverified-forbidden unchecked' "$ref" "$op" "$work/exempt.cl" relay
        test ! -s "$work/out"
        native "$ref" "$op" "$work/exempt.cl" independent > "$work/unit.c" 2> "$work/warn"
        test -s "$work/unit.c"
        reject 'unverified-forbidden unchecked' "$ref" "$op" "$work/exempt.cl" independent --strict
        test ! -s "$work/out"
        reject lane-width "$ref" "$op" "$work/wrong-lanes.cl" forward --strict
        test ! -s "$work/out"
        reject contract-mismatch "$ref" "$op" examples/vectors.cl dot --strict --require-contracts "$work/wrong-contracts.json"
        test ! -s "$work/out"
    done
    # The same source name and widths must not hide a precision change.
    for precision in f32 f64; do
        cat > "$work/identity.cl" <<SOURCE
intent Identity<i64>(x:$precision) -> $precision { uses []; ensures result==x; }
fn identity implements Identity { return [x]=x; }
SOURCE
        native "$ref" emit-header "$work/identity.cl" identity --strict > "$work/$precision.h"
    done
    grep -Fq 'cl_entry_v4_21_020_identity' "$work/f32.h"
    grep -Fq 'cl_entry_v4_11_010_identity' "$work/f64.h"
    if [ -n "$cc" ]; then
        if "$cc" -std=c11 -x c -include "$work/f32.h" -fsyntax-only "$work/f64.h" 2>"$work/layout.err"; then
            echo 'Mismatched precision headers compiled together' >&2
            exit 1
        fi
        grep -Fq 'incompatible Codelang parameter layout' "$work/layout.err"
        if "$cc" -std=c11 -ffast-math -fsyntax-only "$work/serial.c" 2>"$work/fast.err"; then
            echo 'Unexpected fast-math acceptance' >&2
            exit 1
        fi
        grep -Fq 'Codelang requires strict floating-point evaluation' "$work/fast.err"
        cat > "$work/numbers.c" <<'SOURCE'
#include "api.h"
#include <math.h>
#include <float.h>
#include <string.h>
int main(void) {
    struct cl_arg_dot_0 x={{1,1e-20,-1,1e-20}};
    struct cl_arg_dot_1 y={{1,1,1,1}};
    struct cl_result_dot d=cl_api_dot(x,y);
    if (d.status || d.value!=1e-20) return 1;
    x.data[3]=NAN;
    d=cl_api_dot(x,y);
    if (d.status!=1 || d.value) return 2;
    struct cl_arg_axpy_1 a={{-4,0,4,8}};
    struct cl_arg_axpy_2 b={{1,1,1,1}};
    struct cl_arg_axpy_3 out={{2,3,6,8}};
    struct cl_result_axpy r=cl_api_axpy(0.5,a,b,out);
    if (r.status || r.value || out.data[0]!=2) return 3;
    for (int i=0;i<4;++i) if (r.updated.data[i]!=2*i-1) return 4;
    r=cl_api_axpy(-INFINITY,a,b,out);
    if (r.status!=1 || r.updated.data[0] || r.updated.data[3]) return 5;
    struct cl_arg_vertexScale_0 in={{0.1f,-1}};
    struct cl_result_vertexScale s=cl_api_vertexScale(in,0.1f);
    if (s.status || s.value!=0.010000000707805156 || s.updated.data[0]!=s.value ||
        s.updated.data[1]!=-0.1f || in.data[1]!=-1) return 6;
    if (cl_api_tenths().value!=0.30000000000000004 || cl_api_edge(9).value!=9 ||
        cl_api_forward(-3.125).value!=-0.125 || cl_api_length(3,4).value!=5 ||
        cl_api_single(9007199791611905LL).value!=9007200328482816.0) return 7;
    struct cl_result_separate sep=cl_api_separate(1.0000000000000002,0.9999999999999998);
    if (sep.status || sep.value!=0) return 8;
    struct cl_string name={"value"};
    if (strcmp(cl_api_choose(name,-0.5).value.data,"value") ||
        strcmp(cl_api_choose(name,0).value.data,"guest")) return 9;
    if (cl_api_encode(-0.0f).value || cl_api_encode(FLT_MAX).value!=2139095039 ||
        cl_api_decode(1).value!=0x1p-149f || cl_api_decode(2139095040).status!=2 ||
        cl_api_encode(INFINITY).status!=1) return 10;
    struct cl_arg_transfer_0 u={{9.75,-2}};
    struct cl_arg_transfer_2 v={{3,7}};
    struct cl_result_transfer t=cl_api_transfer(u,0.25,v);
    if (t.status || t.updated0.data[0]!=10 || t.updated0.data[1]!=-2 ||
        t.updated2.data[1]!=3 || v.data[1]!=7 || u.data[0]!=9.75) return 11;
    t=cl_api_transfer(u,0.5,v);
    if (t.status!=2 || t.updated0.data[0] || t.updated2.data[1]) return 12;
    if (cl_api_root64(-1).value!=-1 || cl_api_root64(NAN).status!=1 ||
        cl_api_root64(DBL_MAX).value!=sqrt(DBL_MAX) || cl_api_root32(2).value!=sqrtf(2) ||
        signbit(cl_api_root64(-0.0).value)) return 13;
    for (int i=-1074;i<=1023;i++) {
        double f=ldexp(1.5,i);
        struct cl_result_root64 root=cl_api_root64(f);
        if (root.status || root.value!=sqrt(f)) return 14;
    }
    return 0;
}
SOURCE
        for variant in serial parallel; do
            "$cc" -std=c11 -pedantic-errors -ffreestanding -nostdinc -fno-builtin -O2 \
                -c "$work/$variant.c" -o "$work/export.o"
            "$cc" -std=c11 -pedantic-errors "$work/numbers.c" "$work/export.o" $mathlib -o "$work/numbers"
            native "$work/numbers"
        done
        echo 'Freestanding C11 floating exports, rounding, square roots and write-back passed'
    fi
}

common_numbers() {
    cat > "$work/same.cl" <<'SOURCE'
intent Same<i64>(x:f64) -> f64 { uses []; ensures result==x; }
fn same implements Same { return [x]=x; }
intent Under<i64>() -> 0.0..0.0 { uses []; ensures result==0.0; }
fn under implements Under { return []=5.0e-324/2.0; }
intent Edge<i64>(x:0..10) -> 0..10 { uses [ViaReal]; ensures result==x; }
fn edge implements Edge { return [viaReal,x]=viaReal(x); }
intent ViaReal<i64>(x:0..10) -> 0..10 { uses []; ensures result==x; }
fn viaReal implements ViaReal { return [x]=truncI64(toF64(x)); }
SOURCE
    compare_case "$work/same.cl" same 5.0e-324 4.9e-324
    compare_case "$work/same.cl" same 2.225073858507201e-308 2.2250738585072011e-308
    compare_case "$work/same.cl" same 2.2250738585072014e-308 2.2250738585072014e-308
    compare_case "$work/same.cl" same 1.7976931348623157e308 1.7976931348623157e308
    compare_case "$work/same.cl" same 9007199254740992.0 9007199254740993
    compare_case "$work/same.cl" same 9007199254740996.0 9007199254740995
    compare_case "$work/same.cl" same 0.0 -0.0
    compare_case "$work/same.cl" same 0.00001 '  +1E-5'
    compare_case "$work/same.cl" same -1.0e-6 -1e-6
    compare_case "$work/same.cl" same 1000000000000000.0 1e15
    compare_case "$work/same.cl" same 1.0e16 1e16
    compare_case "$work/same.cl" same 1.0e23 1e23
    compare_case "$work/same.cl" under 0.0
    compare_case "$work/same.cl" edge 9 9
    compare_case "$work/ties.cl" down 1.0
    compare_case "$work/ties.cl" up 1.0000000000000004
    compare_case examples/f64.cl tenths 0.30000000000000004
    compare_case examples/f64.cl mix 1.5 1 3 0.25
    compare_case examples/f64.cl speed 10.438413361169102 100 9.58
    compare_case examples/root.cl normalX 0.6 3 4
    compare_case examples/root.cl root64 -1.0 -1
    compare_case examples/f32.cl single 9007200328482816.0 9007199791611905
    compare_case examples/f32.cl address32 540 1920 1080 0.5
    compare_case examples/f32.cl vertexScale '0.010000000707805156 0.010000000707805156 -0.10000000149011612' 0.1 -1 0.1
    compare_case examples/vectors.cl dot 1.0e-20 1 1e-20 -1 1e-20 1 1 1 1
    compare_case examples/vectors.cl decay '0 0.5 1.0 1.5 2.0' 1 2 3 4 0.5
    compare_case examples/vectors.cl axpy '0 -1.0 1.0 3.0 5.0' 0.5 -4 0 4 8 1 1 1 1 0 0 0 0
    compare_case examples/root.cl root32 1.4142135381698608 2
    compare_case examples/word.cl encode 0 -0.0
    compare_case examples/word.cl encode 2139095039 3.40282355e38
    compare_case examples/f32.cl single -9.223372036854776e18 -9223372036854775808
    compare_case examples/float_bounds.cl within 1 0.30000000000000004 0.3 6.0e-17
    compare_case examples/word.cl decode 1.401298464324817e-45 1
    compare_case examples/word.cl decode 0.0 2147483648
    compare_case examples/word.cl roundWord 4286578687 4286578687
    compare_case examples/simd_slice.cl probe 1.75 8 10 4 1.5
    compare_case examples/simd_slice.cl probe -1.0 0 2 1 0.5
    # Each read must observe the previous lane's floating-point store.
    cat > "$work/forward.cl" <<'SOURCE'
intent Forward<i64>(start:-10.0..10.0) -> -7.0..13.0 {
    uses [];
    ensures result==((start+1.0)+1.0)+1.0;
}
proc forward implements Forward {
    [] var v[4]:-10.0..13.0=0.0;
    [v,start] v[0]=start;
    [v] v[1,3]=v[0,3]+1.0;
    [v] return v[3];
}
SOURCE
    compare_case "$work/forward.cl" forward 3.5 0.5
    compare_case "$work/forward.cl" forward -0.125 -3.125
    sed 's/v\[0,3\]/v[0,2]/' "$work/forward.cl" > "$work/wrong-lanes.cl"
    # A multiply evaluated separately rounds to one. Fusing the
    # subtraction would instead preserve the nonzero low bits.
    cat > "$work/round.cl" <<'SOURCE'
intent Separate<i64>(a:1.0000000000000002..1.0000000000000002,
    b:0.9999999999999998..0.9999999999999998) -> 0.0..0.0 {
    uses []; ensures result==0.0;
}
fn separate implements Separate { return [a,b]=a*b-1.0; }
SOURCE
    compare_case "$work/round.cl" separate 0.0 1.0000000000000002 0.9999999999999998
    # An entire 1024-cell view may precede both text and numeric
    # arguments. The absolute index then exceeds the maximum view width.
    cat > "$work/wide.cl" <<'SOURCE'
intent Wide<i64>(data[1024]:0..1, label:string, x:f64) -> f64 {
    uses []; ensures result==x;
}
fn wide implements Wide { return [x]=x; }
SOURCE
    set -- $(awk 'BEGIN{for(i=0;i<1024;i++) print 0}')
    compare_case "$work/wide.cl" wide 1.25 "$@" label 1.25
    cat > "$work/text-real.cl" <<'SOURCE'
intent Choose<i64>(name:string,x:f64) -> string {
    uses [];
    ensures result==(x<0.0 ? name : "guest");
}
fn choose implements Choose { return [x,name]=x<0.0 ? name : "guest"; }
SOURCE
    compare_case "$work/text-real.cl" choose value value -0.5
    compare_case "$work/text-real.cl" choose guest value 0
}

reference_numbers() {
    compare_hosted=numeric
    common_numbers
    compare_hosted=no
    reject lane-width "$ref" emit-c "$work/wrong-lanes.cl" forward --strict
    test ! -s "$work/out"
    reject lane-width "$ref" run "$work/wrong-lanes.cl" forward 0.5 --strict
    test ! -s "$work/out"
    reject lane-width "$seed" build "$work/wrong-lanes.cl" forward --strict -o "$work/wrong-lanes"
    test ! -e "$work/wrong-lanes"
    native "$seed" graph examples/vectors.cl --strict > "$work/floats.json"
    native "$seed" contracts examples/vectors.cl --strict > "$work/real_contracts"
    native "$seed" effects examples/vectors.cl --strict > "$work/real_effects"
    native "$ref" emit-c "$work/floats.json" dot --strict \
        --require-contracts "$work/real_contracts" --require-effects "$work/real_effects" > "$work/float_graph.c"
    cmp "$work/float_graph.c" "$work/hosted-dot.c"
    reject contract-mismatch "$ref" emit-c "$work/floats.json" dot --strict --require-contracts "$work/wrong-contracts.json"
    test ! -s "$work/out"
    reject effect-mismatch "$ref" emit-c "$work/floats.json" dot --strict --require-effects "$work/wrong-effects.json"
    test ! -s "$work/out"
    expect 1.0e-20 "$ref" run "$work/floats.json" dot 1 1e-20 -1 1e-20 1 1 1 1 --strict
    expect Guest "$ref" run examples/strings.cl welcome '' --strict
    cat > "$work/order.cl" <<'SOURCE'
intent Order(n:0..2, a[1]:0..3) -> 0..5 { uses []; ensures result==n+a[0]; }
fn ordered implements Order { return [n,a]=n+a[0]; }
SOURCE
    reject 'argument-range a' "$ref" run "$work/order.cl" ordered 3 4 --strict
    reject 'argument-range n' "$ref" run "$work/order.cl" ordered 3 2 --strict
    for invalid in '1e309' '1e-400' '2.4e-324' '1e' 'nan' 'inf' '0x1p-1' '1.' '++1' '1234567890123456789'; do
        status=0
        native "$ref" run "$work/same.cl" same "$invalid" --strict > "$work/out" || status=$?
        test "$status" = 2 && test ! -s "$work/out" || { echo "unexpected result for $invalid" >&2; exit 1; }
        if [ -n "$cc" ]; then
            status=0
            native "$work/hosted-same" "$invalid" > "$work/out" || status=$?
            test "$status" = 2 && test ! -s "$work/out" || { echo "C accepted $invalid" >&2; exit 1; }
        fi
    done
    reject 'division-by-zero' "$ref" emit-c "$work/zero.cl" invert --strict
    test ! -s "$work/out"
    reject 'division-by-zero' "$ref" run "$work/zero.cl" invert 1 --strict
    test ! -s "$work/out"
    if [ -n "$cc" ]; then echo 'C11 floating arguments, rounding, calls and vector writes passed'; fi
    echo 'Interpreted floating arguments, rounding, calls and vector writes passed'
}

cat > "$work/ties.cl" <<'SOURCE'
intent Down<i64>() -> 1.0..1.0 { uses []; ensures result==1.0; }
fn down implements Down { return [] = 1.0+1.1102230246251565e-16; }
intent Up<i64>() -> 1.0000000000000004..1.0000000000000004 { uses []; ensures result==1.0000000000000004; }
fn up implements Up { return [] = 1.0000000000000002+1.1102230246251565e-16; }
SOURCE
cat > "$work/zero.cl" <<'SOURCE'
intent Invert<i64>(x:-1.0..1.0) -> f64 { uses []; ensures result==1.0/x; }
fn invert implements Invert { return [x] = 1.0/x; }
SOURCE

lanes=examples/integer_lanes.cl
if [ "$mode" = reference ] || [ "$mode" = portable ] || [ "$mode" = cross ] || [ "$mode" = macos ]; then
    cc=${3:-}
    # Windows CRTs supply the math functions directly. In particular,
    # -lm asks the native LLVM linker for a nonexistent m.lib.
    mathlib=-lm
    case "$(uname -s)" in MINGW*|MSYS*|CYGWIN*) mathlib= ;; esac
    arm=
    if [ "$mode" = macos ]; then
        ref=$seed
        arm=$3
        cc=
    else
        ref=$work/reference
        if [ "$mode" = cross ]; then
            arm=$work/cross
            native "$seed" build compiler/macos.clproj machine --allow-procedures --self -o "$arm"
        fi
        if [ "$mode" = reference ]; then
            project=compiler/reference.clproj
            native "$seed" exemptions "$project" > "$work/limits"
            cmp "$work/limits" "$project.limits.json"
        else
            project=compiler/compiler.cl
        fi
        native "$seed" build "$project" main --allow-procedures -o "$ref"
    fi
    # Extract only the all-integer declaration from the mixed example.
    awk '/^intent Halve</ {copy=1} /^proc halve / {body=1}
        copy {print} body && /^}/ {exit}' examples/vectors.cl > "$work/halve.cl"
    for src in "$lanes" "$work/halve.cl"; do
        if [ "$src" = "$lanes" ]; then
            entry=prefixSum
            answer=26
            set -- 5
        else
            entry=halve
            answer='0 4 -3 500 -500'
            set -- 9 -7 1000 -1000
        fi
        evaluate "$src" "$entry" "$answer" "$@"
        for report in contracts effects graph; do
            native "$seed" "$report" "$src" --strict > "$work/$report.json"
        done
        if [ -n "$arm" ]; then
            image="$work/$entry.macho"
            native "$arm" build "$work/graph.json" "$entry" --strict --target macos-arm64 \
                --require-contracts "$work/contracts.json" --require-effects "$work/effects.json" -o "$image"
            native "$arm" build "$src" "$entry" --strict --target macos-arm64 \
                --require-contracts "$work/contracts.json" --require-effects "$work/effects.json" -o "$work/direct-$entry"
            cmp "$image" "$work/direct-$entry"
            if [ "$mode" = macos ]; then
                native "$arm" graph "$src" --strict > "$work/arm-source.json"
                cmp "$work/graph.json" "$work/arm-source.json"
            fi
            sh tools/arm64-graph.sh "$seed" "$arm" "$src" "$entry" "$work/bridged-$entry" \
                "$work/contracts.json" "$work/effects.json"
            cmp "$image" "$work/bridged-$entry"
            sh tools/arm64-graph.sh "$seed" "$arm" "$src" "$entry" "$work/automatic-$entry"
            cmp "$image" "$work/automatic-$entry"
            if [ "$mode" = macos ]; then
                codesign --verify --strict "$image"
                expect "$answer" "$image" "$@"
            fi
            test "$(od -An -tx1 -N8 "$image" | tr -d ' \n')" = cffaedfe0c000001
        fi
        native "$ref" graph "$work/graph.json" --strict > "$work/reloaded.json"
        cmp "$work/graph.json" "$work/reloaded.json"
        input=$work/graph.json
        if [ "$mode" = reference ]; then
            input=$src
            native "$ref" graph "$input" --strict > "$work/direct.json"
            cmp "$work/graph.json" "$work/direct.json"
        fi
        expect "$answer" "$ref" run "$input" "$entry" "$@" --strict \
            --require-contracts "$work/contracts.json" --require-effects "$work/effects.json"
        native "$ref" emit-c "$input" "$entry" --strict \
            --require-contracts "$work/contracts.json" --require-effects "$work/effects.json" > "$work/result.c"
        test -s "$work/result.c"
        if [ "$entry" = prefixSum ]; then
            sed 's/\["v","start"\]/["v"]/' "$work/graph.json" > "$work/incomplete.json"
            reject 'missing-dependency start' "$ref" run "$work/incomplete.json" prefixSum 5 --strict
            reject 'missing-dependency start' "$ref" emit-c "$work/incomplete.json" prefixSum --strict
            test ! -s "$work/out"
            cp "$work/contracts.json" "$work/wrong-contracts.json"
            cp "$work/effects.json" "$work/wrong-effects.json"
        else
            if [ -n "$arm" ]; then
                # Check the ARM reader independently, then check rejection
                # at the bridge. The script needs shell utilities on PATH.
                for lock in contracts effects; do
                    reason=${lock%s}-mismatch
                    con=$work/contracts.json
                    eff=$work/effects.json
                    if [ "$lock" = contracts ]; then con=$work/wrong-contracts.json; else eff=$work/wrong-effects.json; fi
                    reject "$reason" "$arm" build "$work/graph.json" "$entry" --strict --target macos-arm64 \
                        --require-contracts "$con" --require-effects "$eff" -o "$work/bad"
                    test ! -e "$work/bad" && test ! -s "$work/out" || exit 1
                    status=0
                    sh tools/arm64-graph.sh "$seed" "$arm" "$src" "$entry" "$work/bad" "$con" "$eff" \
                        > "$work/out" 2> "$work/log" || status=$?
                    test "$status" = 1 && grep -Fq "$reason" "$work/log" || { cat "$work/log" >&2; exit 1; }
                    test ! -e "$work/bad" && test ! -s "$work/out" || exit 1
                done
            fi
            reject 'contract-mismatch' "$ref" run "$input" halve "$@" --strict \
                --require-contracts "$work/wrong-contracts.json"
            reject 'effect-mismatch' "$ref" emit-c "$input" halve --strict \
                --require-effects "$work/wrong-effects.json"
            test ! -s "$work/out"
        fi
        if [ -n "$cc" ]; then
            "$cc" -std=c11 "$work/result.c" -o "$work/reference-c"
            expect "$answer" "$work/reference-c" "$@"
        fi
    done
    if [ "$mode" = reference ]; then
        for src in examples/heap.cl examples/vectors.cl examples/f64.cl examples/dynamic_views.cl; do
            for report in contracts effects graph; do
                native "$seed" "$report" "$src" --strict > "$work/expected"
                native "$ref" "$report" "$src" --strict > "$work/actual"
                cmp "$work/expected" "$work/actual"
            done
        done
        reference_numbers
        reference_modules
        reference_heap
        expect -34 "$ref" run "$lanes" prefixSum -10 --strict
        expect 46 "$ref" run "$lanes" prefixSum 10 --strict
        expect '0 4 -3 500 -500' "$ref" run examples/vectors.cl halve 9 -7 1000 -1000 --strict
        sed 's/\[v,start\]/[v]/' "$lanes" > "$work/dep.cl"
        reject 'missing-dependency start' "$ref" run "$work/dep.cl" prefixSum 5 --strict
        sed 's/v\[0,3\]/v[0,2]/' "$lanes" > "$work/width.cl"
        reject lane-width "$ref" emit-c "$work/width.cl" prefixSum --strict
        test ! -s "$work/out"
        reject reference-single-file "$ref" check "$project" --strict
        echo 'unverified proc p() uses [] { [] return 0; }' > "$work/raw.cl"
        reject reference-checked-only "$ref" check "$work/raw.cl"
        # The wrapper signature is entirely integer. The heap occurs in
        # a callee, after the entry in declaration order.
        cat > "$work/nested.cl" <<'SOURCE'
intent Entry() -> 0..0 { uses [Alloc]; ensures result==0; }
fn entry implements Entry { return [alloc] = alloc(1); }
intent Alloc(n:1..10) -> 0..0 { uses []; ensures result==0; }
proc alloc implements Alloc {
    [n] var a[heap n]:0..9 = 0;
    [a] release a;
    [] return 0;
}
SOURCE
        native "$ref" check "$work/nested.cl" --strict > /dev/null
        compare_case "$work/nested.cl" entry 0
        hosted_case "$work/nested.cl" entry 0 --strict
        reference_heap_modules
        sed 's/\[\] return 0;/[a] return a[0];/' "$work/nested.cl" > "$work/late.cl"
        reject 'released a' "$ref" check "$work/late.cl" --strict
        awk '/^proc reflect / {body=1} {print} body && /^}/ {exit}' examples/dynamic_views.cl > "$work/view.cl"
        reference_command_views
        compare_hosted=numeric
        hosted_case examples/vectors.cl halve '0 4 -3 500 -500' --strict 9 -7 1000 -1000
        compare_hosted=no
        for op in emit-header emit-module emit-parallel; do
            native "$ref" "$op" "$lanes" prefixSum --strict > "$work/out"
            test -s "$work/out"
        done
        # Selecting the integer entry must give the same C as its
        # standalone source, even with unrelated heap, view and real
        # functions on both sides. Baselines still cover the whole file.
        cat "$work/nested.cl" examples/vectors.cl "$work/view.cl" > "$work/mixed.cl"
        cat "$work/mixed.cl" "$work/dep.cl" > "$work/invalid-mixed.cl"
        for report in contracts effects graph; do
            native "$seed" "$report" "$work/mixed.cl" --strict > "$work/mixed-$report.json"
        done
        for op in emit-header emit-module emit-parallel emit-c; do
            native "$ref" "$op" "$work/halve.cl" halve --strict > "$work/isolated"
            native "$ref" "$op" "$work/mixed.cl" halve --strict \
                --require-contracts "$work/mixed-contracts.json" --require-effects "$work/mixed-effects.json" > "$work/$op.c"
            cmp "$work/isolated" "$work/$op.c"
            native "$ref" "$op" "$work/mixed-graph.json" halve --strict | cmp - "$work/isolated"
            reject 'missing-dependency start' "$ref" "$op" "$work/invalid-mixed.cl" halve --strict
            test ! -s "$work/out"
            reject 'contract-mismatch' "$ref" "$op" "$work/mixed.cl" halve --strict --require-contracts "$work/wrong-contracts.json"
            test ! -s "$work/out"
            native "$ref" "$op" "$work/nested.cl" entry --strict > "$work/isolated"
            native "$ref" "$op" "$work/mixed.cl" entry --strict | cmp - "$work/isolated"
            native "$ref" "$op" "$work/mixed-graph.json" entry --strict | cmp - "$work/isolated"
            reject 'contract-mismatch' "$ref" "$op" "$work/mixed.cl" entry --strict --require-contracts "$work/wrong-contracts.json"
            test ! -s "$work/out"
        done
        views=examples/dynamic_views.cl
        native "$ref" graph "$views" --strict > "$work/views.json"
        reference_view_modules
        reference_storage_modules
        # A fixed entry may also lend a subrange without an allocator.
        for op in emit-header emit-module emit-parallel; do
            native "$ref" "$op" "$views" reflectLocal --strict > "$work/loan-$op.c"
            native "$ref" "$op" "$work/views.json" reflectLocal --strict | cmp - "$work/loan-$op.c"
            if grep -Eq 'calloc|free\(|f_window|f_adjacent|cl_heap_|cl_zero|cl_take|stdlib.h' "$work/loan-$op.c"; then
                echo 'Hosted dependency in freestanding slice output' >&2
                exit 1
            fi
            if [ "$op" != emit-header ]; then
                grep -Fq 'static long long f_reflect(long long v0, long long *v1)' "$work/loan-$op.c"
            fi
            native "$ref" "$op" "$views" window --strict > "$work/window.c"
            native "$ref" "$op" "$work/views.json" window --strict | cmp - "$work/window.c"
        done
        if [ -n "$cc" ]; then
            cat > "$work/caller.c" <<'SOURCE'
#include "emit-header.c"
#include "loan-emit-header.c"
int main(void) {
    for (int n=0; n<=4; n++) {
        struct cl_result_reflectLocal loan = cl_api_reflectLocal(n,27);
        if (loan.status || loan.value!=(n ? 73 : 27)) return 2;
    }
    struct cl_result_reflectLocal excess = cl_api_reflectLocal(5,27);
    if (excess.status!=1 || excess.value) return 3;
    struct cl_arg_halve_0 input = {{9, -7, 1000, -1000}};
    struct cl_result_halve r = cl_api_halve(input);
    if (r.status || r.value || r.updated.data[0]!=4 || r.updated.data[1]!=-3 ||
        r.updated.data[2]!=500 || r.updated.data[3]!=-500 || input.data[0]!=9) return 1;
    input.data[3] = 1001;
    r = cl_api_halve(input);
    return r.status!=1 || r.value || r.updated.data[0] || r.updated.data[1] ||
        r.updated.data[2] || r.updated.data[3];
}
SOURCE
            for op in emit-module emit-parallel; do
                "$cc" -std=c11 -pedantic-errors "$work/$op.c" "$work/loan-$op.c" "$work/caller.c" -o "$work/api"
                native "$work/api"
            done
        fi
        echo 'Direct source, dependency closure and backend diagnostics passed'
    fi
    if [ "$mode" = macos ]; then echo 'Signed ARM64 lane programs executed with matching results'; fi
    if [ "$mode" = cross ]; then echo 'Mach-O ARM64 outputs built, not executed'; fi
    echo 'Integer lane graph, interpreter and C emission checks passed'
    exit 0
fi

evaluate "$lanes" prefixSum -34 -10
evaluate "$lanes" prefixSum 46 10
common_heap
common_numbers
evaluate examples/heap.cl heapBack 42 1000000 999999 42
evaluate examples/vectors.cl halve '0 4 -3 500 -500' 9 -7 1000 -1000
reject lane-width "$seed" check "$work/wrong-lanes.cl" --strict

cat > "$work/release.cl" <<'SOURCE'
intent Late(n:1..100) -> 0..9 { uses []; ensures result==0; }
proc late implements Late {
    [n] var a[heap n]:0..9 = 0;
    [a] release a;
    [a] return a[0];
}
SOURCE
reject 'released a' "$seed" check "$work/release.cl" --strict
reject 'division-by-zero' "$seed" check "$work/zero.cl" --strict
sed 's/v\[0,3\]/v[0,2]/' "$lanes" > "$work/width.cl"
reject 'lane-width' "$seed" check "$work/width.cl" --strict
echo 'Heap, binary64 and ordered lane checks passed'
