#!/bin/sh
# Compare the same programs and rejection reasons on each native host.
# "reference" reads a checked source directly. "portable" and "cross"
# pass an expanded scalar graph to the original Codelang front end.
set -eu
mode=${1:-}
seed=${2:-}
case "$mode" in
    native|run|reference|portable|cross) test -n "$seed" || exit 2 ;;
    *) echo "Usage: $0 native|run|reference|portable|cross COMPILER [optional-C-compiler]" >&2; exit 2 ;;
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
    if [ "$mode" = run ]; then
        expect "$answer" "$seed" run "$src" "$entry" "$@" --strict
    else
        image="$work/$entry"
        if [ ! -f "$image" ]; then
            native "$seed" build "$src" "$entry" --strict -o "$image"
        fi
        expect "$answer" "$image" "$@"
    fi
}

lanes=examples/integer_lanes.cl
if [ "$mode" = reference ] || [ "$mode" = portable ] || [ "$mode" = cross ]; then
    cc=${3:-}
    ref=$work/reference
    if [ "$mode" = cross ]; then
        native "$seed" build compiler/macos.clproj machine --allow-procedures --self -o "$work/cross"
    fi
    if [ "$mode" = reference ]; then
        project=compiler/reference.clproj
        native "$seed" exemptions "$project" > "$work/limits"
        cmp "$work/limits" "$project.limits.json"
    else
        project=compiler/compiler.cl
    fi
    native "$seed" build "$project" main --allow-procedures -o "$ref"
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
        if [ "$mode" = cross ]; then
            image="$work/$entry.macho"
            native "$work/cross" build "$work/graph.json" "$entry" --strict --target macos-arm64 \
                --require-contracts "$work/contracts.json" --require-effects "$work/effects.json" -o "$image"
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
        reject 'reference-heap alloc' "$ref" run "$work/nested.cl" entry --strict
        sed 's/\[\] return 0;/[a] return a[0];/' "$work/nested.cl" > "$work/late.cl"
        reject 'released a' "$ref" check "$work/late.cl" --strict
        awk '/^proc reflect / {body=1} {print} body && /^}/ {exit}' examples/dynamic_views.cl > "$work/view.cl"
        for op in run emit-c emit-header emit-module emit-parallel; do
            reject reference-heap "$ref" "$op" examples/heap.cl heapBack --strict
            test ! -s "$work/out"
            reject reference-float "$ref" "$op" examples/f64.cl tenths --strict
            test ! -s "$work/out"
            reject reference-view "$ref" "$op" "$work/view.cl" reflect --strict
            test ! -s "$work/out"
        done
        reject reference-float "$ref" emit-c examples/vectors.cl halve --strict
        test ! -s "$work/out"
        for op in emit-header emit-module emit-parallel; do
            native "$ref" "$op" "$lanes" prefixSum --strict > "$work/out"
            test -s "$work/out"
        done
        echo 'Direct source, dependency closure and backend diagnostics passed'
    fi
    if [ "$mode" = cross ]; then echo 'Mach-O ARM64 outputs built, not executed'; fi
    echo 'Integer lane graph, interpreter and C emission checks passed'
    exit 0
fi

evaluate "$lanes" prefixSum -34 -10
evaluate "$lanes" prefixSum 46 10
evaluate examples/heap.cl heapBack 0 0 0 42
evaluate examples/heap.cl heapBack 42 1000000 999999 42
evaluate examples/heap.cl churn 1000 500000 1000
evaluate examples/f64.cl tenths 0.30000000000000004
evaluate examples/vectors.cl halve '0 4 -3 500 -500' 9 -7 1000 -1000
evaluate examples/vectors.cl dot 1.0e-20 1 1e-20 -1 1e-20 1 1 1 1

cat > "$work/ties.cl" <<'SOURCE'
intent Down<i64>() -> 1.0..1.0 { uses []; ensures result==1.0; }
fn down implements Down { return [] = 1.0+1.1102230246251565e-16; }
intent Up<i64>() -> 1.0000000000000004..1.0000000000000004 { uses []; ensures result==1.0000000000000004; }
fn up implements Up { return [] = 1.0000000000000002+1.1102230246251565e-16; }
SOURCE
evaluate "$work/ties.cl" down 1.0
evaluate "$work/ties.cl" up 1.0000000000000004

cat > "$work/release.cl" <<'SOURCE'
intent Late(n:1..100) -> 0..9 { uses []; ensures result==0; }
proc late implements Late {
    [n] var a[heap n]:0..9 = 0;
    [a] release a;
    [a] return a[0];
}
SOURCE
reject 'released a' "$seed" check "$work/release.cl" --strict
cat > "$work/zero.cl" <<'SOURCE'
intent Invert<i64>(x:-1.0..1.0) -> f64 { uses []; ensures result==1.0/x; }
fn invert implements Invert { return [x] = 1.0/x; }
SOURCE
reject 'division-by-zero' "$seed" check "$work/zero.cl" --strict
sed 's/v\[0,3\]/v[0,2]/' "$lanes" > "$work/width.cl"
reject 'lane-width' "$seed" check "$work/width.cl" --strict
echo 'Heap, binary64 and ordered lane checks passed'
