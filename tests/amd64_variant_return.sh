#!/bin/sh
# A returned outcome must cross a nominal boundary exactly once.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=examples/handle.clproj
app="$work/handle.clproj"
producer=examples/read_mesh.cl
consumer=examples/handle.cl
reader="$work/read_mesh.cl"
caller="$work/handle.cl"
reset_input() {
    cp "$project" "$app"
    cp "$producer" "$reader"
    cp "$consumer" "$caller"
    cp examples/import_result.cl "$work/import_result.cl"
}
reject() {
    message=$1
    entry=$2
    shift 2
    for flag in '' --separate; do
        status=0
        native "$seed" build "$app" "$entry" --strict $flag "$@" -o "$work/rejected" 2> "$work/log" || status=$?
        if [ "$status" != 1 ] || ! grep -Fq "$message" "$work/log"; then
            cat "$work/log" >&2
            echo "expected $message, got exit $status" >&2
            exit 1
        fi
        test ! -e "$work/rejected"
    done
}
# Change one input after a successful build in the same compiler process.
reject_warm() {
    entry=$1
    message=$2
    input=$3
    edit=$4
    expected=$5
    shift 5
    mkfifo "$work/request.$entry" "$work/logpipe.$entry"
    native "$seed" build "$app" "$entry" --strict --separate --incremental -o "$work/cold.$entry" \
        < "$work/request.$entry" 2> "$work/logpipe.$entry" &
    pid=$!
    exec 3> "$work/request.$entry" 4< "$work/logpipe.$entry"
    while IFS= read -r line <&4; do
        case "$line" in incremental*) break ;; esac
    done
    test "$(native "$work/cold.$entry" "$@")" = "$expected"
    sed -i "$edit" "$input"
    printf '%s\n' "$work/wrong" >&3
    exec 3>&-
    cat <&4 > "$work/error"
    exec 4<&-
    code=0
    wait "$pid" || code=$?
    test "$code" = 1
    grep -Fq "$message" "$work/error"
    test ! -e "$work/wrong"
}
# The same case name and offset do not imply equal payload domains.
# The postcondition must check its own constructor even if the body is safe.
cat > "$app" <<'EOF'
project modules [P "test.cl" uses [] exports [f]];
enum E [A,B];
variant Small(tag:0..1 @E,value:0..3) [A(x),B(y)];
variant Big(tag:0..1 @E,value:0..3) [A(x),B(y)];
EOF
cat > "$work/test.cl" <<'EOF'
intent F(x:0..3) -> 0..1 {
    uses [];
    ensures result==(Small{A:x}==Small{A:x} ? 1 : 0);
}
proc f implements F {
    [x] return Big{A:x}==Big{A:x} ? 1 : 0;
}
EOF
reject_warm f 'variant-range Small' "$app" '/^variant Small/s/value:0\.\.3/value:0..1/' 1 3
reject 'variant-range Small' f
sed -i 's/x:0\.\.3/x:0..1/' "$work/test.cl"
for flag in '' --separate; do
    native "$seed" build "$app" f --strict $flag -o "$work/safe$flag"
    test "$(native "$work/safe$flag" 1)" = 1
done
for report in records contracts; do
    native "$seed" "$report" "$project" > "$work/$report"
    native "$seed" "$report" "$project" --separate > "$work/$report.separate"
    cmp "$work/$report" "$work/$report.separate"
    grep -Fq '"output":["variant","ImportResult",{"tag":"Outcome","stride":65536,"cases":[{"case":"Loaded","field":"mesh"}' "$work/$report"
done
cmp "$work/records" examples/handle.records.json
grep -Fq '["variant","ImportResult","Truncated","offset",65536,65536,"available"]' "$work/contracts"
native "$seed" context "$project" readMesh --links > "$work/producer"
grep -Fq '"variant":"ImportResult","case":"Unsupported","field":"format"' "$work/producer"
native "$seed" context "$project" handle reply --links > "$work/client"
grep -Fq '"depends":["readMesh","available","format","mesh"],"reads":[1,2,3],"writes":[5]' "$work/client"
grep -Fq '"depends":["importResult","reply"],"reads":[5],"writes":[4]' "$work/client"
grep -Fq '"returnsVariant":"ImportResult"' "$work/client"
grep -Fq '"variant":"ImportResult","projection":"tag"' "$work/client"
grep -Fq '"variant":"ImportResult","projection":"value"' "$work/client"
for target in linux-amd64 windows-amd64; do
    out="$work/$target"
    native "$seed" build "$project" handle --strict --target "$target" -o "$out.flat"
    printf '%s\n' "$out.warm" | native "$seed" build "$project" handle --strict --target "$target" \
        --separate --incremental --require-records "$work/records" -o "$out" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
    grep -Fq 'native compiled=0 code_hits=3' "$work/log"
    grep -Fq 'incremental verified=0 proof_hits=3' "$work/log"
    cmp "$out" "$out.warm"
done
for exe in "$work/linux-amd64" "$work/linux-amd64.flat"; do
    test "$(native "$exe" 0 255 1)" = -1
    test "$(native "$exe" 7 1 5)" = -8
    test "$(native "$exe" 8 0 4)" = -65537
    test "$(native "$exe" 65535 65535 8)" = -131072
    test "$(native "$exe" 8 1 0)" = 0
    test "$(native "$exe" 8 1 65535)" = 65535
done
reset_input
reject 'variant-unhandled' readMesh
sed '/return importResult/d' "$consumer" > "$caller"
reject 'variant-unhandled reply' handle
sed 's/\[importResult,reply\] return importResult(reply)/[mesh] return mesh/' "$consumer" > "$caller"
reject 'variant-unhandled reply' handle
sed 's/\[importResult,reply\] return importResult(reply)/[readMesh,reply] return readMesh(reply)/' "$consumer" > "$caller"
reject 'variant-handler readMesh' handle
sed 's/var reply:ImportResult=/var reply:0..196607=/;s/\[importResult,reply\] return importResult(reply)/[reply] return reply/' "$consumer" > "$caller"
reject 'variant-unhandled readMesh' handle
sed 's/importResult,reply/importResult/' "$consumer" > "$caller"
reject 'missing-dependency reply' handle
sed 's/readMesh,available,format,mesh/readMesh,available,mesh/' "$consumer" > "$caller"
reject 'missing-dependency format' handle
# The nominal type of the packed value survives scalar and slice lowering.
for index in 0 0,2; do
    sed "/^proc handle/a\\
    [] var a[2]:0..100000=0;\\
    [a] a[$index]=(ImportResult{Loaded:65536});
" "$consumer" > "$caller"
    reject variant-type handle
done
reset_input
# Even if the producer and its specification both contain exactly the
# same bad constructor, no payload may cross a case boundary.
sed 's/Loaded:mesh/Loaded:mesh+1/g' "$producer" > "$reader"
reject 'variant-range ImportResult' handle
sed 's/Truncated:available/Truncated:available-1/g' "$producer" > "$reader"
reject 'variant-range ImportResult' handle
sed 's/Loaded:mesh/Ready:mesh/g' "$producer" > "$reader"
reject 'variant-case Ready' handle
sed 's/ImportResult{Loaded:mesh}/mesh/g' "$producer" > "$reader"
reject variant-type handle
sed 's/\[mesh\] return ImportResult{Loaded:mesh}/[] return 0/' "$producer" > "$reader"
reject variant-type handle
sed 's/return ImportResult{Loaded:mesh}/return Other{Loaded:mesh}/' "$producer" > "$reader"
sed -n '/^variant /,$p' "$project" | sed 's/ImportResult/Other/' >> "$app"
reject variant-type handle
reset_input
sed 's/value:0\.\.65535/value:1..65535/' "$project" > "$app"
reject 'variant-output ImportResult' handle
# The return-only module also participates in the records baseline.
sed '/^    Results /d; /^    Importer /d; s/\[readMesh\],/[readMesh]/' "$project" > "$app"
native "$seed" records "$app" --separate > "$work/return-only"
grep -Fq '"function":"readMesh","output":["variant","ImportResult"' "$work/return-only"
sed -i 's/Truncated(offset)/Truncated(position)/' "$app"
reject 'record-mismatch' readMesh --require-records "$work/return-only"
# A non-power-of-two payload width has the same value semantics.
reset_input
sed -i 's/0\.\.65535/0..16/g' "$app" "$reader" "$caller"
native "$seed" build "$app" handle --strict -o "$work/narrow"
test "$(native "$work/narrow" 8 1 16)" = 16
test "$(native "$work/narrow" 7 3 15)" = -8
test "$(native "$work/narrow" 9 16 0)" = -65553
# A writable argument makes duplicate evaluation externally observable.
reset_input
sed -i 's/(available:/(counter[1]:0..1, available:/; /^    uses /a\
    requires counter[0]==0;\
    updates counter[0]=counter[0]+1;
' "$reader" "$caller"
sed -i '/^proc readMesh/a\
    [counter] counter[0]=counter[0]+1;
' "$reader"
sed -i 's/readMesh,available/readMesh,counter,available/;s/readMesh(available/readMesh(counter,available/' "$caller"
native "$seed" build "$app" handle --strict --separate -o "$work/once"
test "$(native "$work/once" 0 8 1 17)" = '17 1'
test "$(native "$work/once" 0 7 1 17)" = '-8 1'
test "$(native "$work/once" 0 8 17 1)" = '-65554 1'
# Put the consumer after a rolling batch boundary.
reset_input
awk 'BEGIN { for(i=1;i<=1022;i++) {
    print "intent Pad" i "(n:0..1) -> 0..1 { uses []; ensures result==n; }"
    print "fn pad" i " implements Pad" i " { return [n]=n; }"
} }' > "$work/pad.cl"
sed '/^    Importer /i\    Pad "pad.cl" uses [] exports [pad1],' "$project" > "$app"
native "$seed" build "$app" handle --strict --separate --require-records "$work/records" -o "$work/batch"
test "$(native "$work/batch" 8 255 1)" = -65792
# A changed producer with a stale postcondition must fail on a warm build.
reset_input
reject_warm handle 'proof-required ReadMesh' "$reader" \
    's/return ImportResult{Loaded:mesh}/return ImportResult{Truncated:mesh}/' 9 8 1 9
echo 'AMD64 variant returns, type boundaries and single evaluation passed'
