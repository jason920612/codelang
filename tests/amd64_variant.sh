#!/bin/sh
# Each payload has a single nominal constructor and a branch-local name.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=examples/import_result.clproj
handler=examples/import_result.cl
caller=examples/decode.cl
app="$work/import_result.clproj"
src="$work/import_result.cl"
decode="$work/decode.cl"
reset_input() {
    cp "$project" "$app"
    cp "$handler" "$src"
    cp "$caller" "$decode"
}
reject() {
    message=$1
    shift
    for flag in '' --separate; do
        status=0
        native "$seed" build "$app" decode --strict $flag "$@" -o "$work/rejected" 2> "$work/log" || status=$?
        if [ "$status" != 1 ] || ! grep -Fq "$message" "$work/log"; then
            cat "$work/log" >&2
            echo "expected $message, got exit $status" >&2
            exit 1
        fi
        test ! -e "$work/rejected"
    done
}
for report in records contracts; do
    native "$seed" "$report" "$project" > "$work/$report"
    native "$seed" "$report" "$project" --separate > "$work/$report.separate"
    cmp "$work/$report" "$work/$report.separate"
    grep -Fq '"tagBinding":1,"valueBinding":2,"cases":[{"case":"Loaded","field":"mesh"},{"case":"Truncated","field":"offset"},{"case":"Unsupported","field":"format"}]' "$work/$report"
done
cmp "$work/records" examples/import_result.records.json
native "$seed" context "$project" --links > "$work/graph"
grep -Fq '"variant":{"record":"item","type":"ImportResult","tagBinding":1,"valueBinding":2' "$work/graph"
grep -Fq '"name":"Outcome.Unsupported"' "$work/graph"
native "$seed" context "$project" importResult item.Truncated.offset --links > "$work/arm"
grep -Fq '"depends":["item.value"],"reads":[2],"writes":[5]' "$work/arm"
grep -Fq '"depends":["item.Truncated.offset"],"reads":[5],"writes":[3]' "$work/arm"
native "$seed" context "$project" decode --links > "$work/client"
test "$(grep -o '"callee":"importResult","builtin":false,"parameters":\[{"binding":1,"name":"item.tag","access":"read"},{"binding":2,"name":"item.value","access":"read"}\]' "$work/client" | wc -l)" = 3
for target in linux-amd64 windows-amd64; do
    out="$work/$target"
    native "$seed" build "$project" decode --strict --target "$target" -o "$out.flat"
    printf '%s\n' "$out.warm" | native "$seed" build "$project" decode --target "$target" --strict \
        --separate --incremental --require-records "$work/records" -o "$out" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
    grep -Fq 'native compiled=0 code_hits=2' "$work/log"
    grep -Fq 'incremental verified=0 proof_hits=2' "$work/log"
    cmp "$out" "$out.warm"
done
for exe in "$work/linux-amd64" "$work/linux-amd64.flat"; do
    test "$(native "$exe" 0 65535)" = 65535
    test "$(native "$exe" 1 0)" = -1
    test "$(native "$exe" 1 65535)" = -65536
    test "$(native "$exe" 2 0)" = -65537
    test "$(native "$exe" 2 65535)" = -131072
done
reset_input
sed 's/item.Truncated.offset/item.Loaded.mesh/g' "$handler" > "$src"
reject 'unknown-value item.Loaded.mesh'
sed 's/item.Loaded.mesh/item.value/g' "$handler" > "$src"
reject 'variant-access item.value'
sed 's/payload \[item.value\]/payload [item.tag]/' "$handler" > "$src"
reject 'variant-payload item.value'
sed 's/\[item.Loaded.mesh\]/[]/' "$handler" > "$src"
reject 'missing-dependency item.Loaded.mesh'
sed 's/Loaded {/Loaded..Truncated {/; /^    Truncated {/d' "$handler" > "$src"
reject 'variant-range item.tag'
sed 's/Loaded {/Loaded..Loaded {/' "$handler" > "$src"
reject 'variant-range item.tag'
sed '/^match /,$d' "$handler" > "$src"
echo 'proc importResult implements Import { [item.value] return item.value; }' >> "$src"
reject 'variant-match importResult'
sed -i 's/proc importResult implements Import { \[item.value\] return/ fn importResult implements Import { return [item.value] =/' "$src"
reject 'variant-match importResult'
# Named extents and heap lengths are bound independently of ordinary expressions.
sed 's/value:0\.\.65535/value:1..2/' "$project" > "$app"
for mode in '' 'heap '; do
    sed "s/Loaded {/Loaded { [item.value] var scratch[${mode}item.value]:0..1=0;/" "$handler" > "$src"
    reject 'variant-access item.value'
done
reset_input
sed 's/Loaded(mesh)/Loaded(mesh), Loaded(id)/' "$project" > "$app"
reject 'variant-duplicate Loaded'
sed 's/, Unsupported(format)//' "$project" > "$app"
reject 'variant-case Unsupported'
sed 's/Loaded(mesh)/Ready(mesh)/' "$project" > "$app"
reject 'variant-case Loaded'
sed 's/value:0\.\.65535/value:0.0..1.0/' "$project" > "$app"
reject 'variant-field value'
sed 's/Unsupported\];/Unsupported, Broken];/;s/0\.\.2 @Outcome/0..3 @Outcome/;s/Unsupported(format)/Unsupported(format), Broken(reason)/' "$project" > "$app"
sed 's/0\.\.2 @Outcome/0..3 @Outcome/' "$caller" > "$decode"
reject 'match-gap item.tag expected Broken'
reset_input
sed 's/Loaded:data/Truncated:data/' "$caller" > "$decode"
reject 'postcondition Decode'
sed 's/Loaded:data/Loaded:data+1/' "$caller" > "$decode"
reject 'argument-range importResult'
sed 's/Loaded:data/Ready:data/' "$caller" > "$decode"
reject 'variant-case Ready'
sed 's/return importResult(ImportResult{Loaded:data});/importResult(ImportResult{Loaded:data}); [data] return data;/' "$caller" > "$decode"
reject unused-result
sed 's/ImportResult{Loaded:data}/Outcome.Loaded,data/' "$caller" > "$decode"
reject 'record-argument importResult'
sed 's/ImportResult{Loaded:data}/Other{Loaded:data}/' "$caller" > "$decode"
sed -n '/^variant /,$p' "$project" | sed 's/ImportResult/Other/' >> "$app"
reject 'variant-argument importResult'
reset_input
# Source order of the field list is immaterial, but a renamed field
# changes the public contract and the records baseline.
sed 's/Loaded(mesh), Truncated(offset)/Truncated(offset), Loaded(mesh)/' "$project" > "$app"
native "$seed" contracts "$app" --require-records "$work/records" | cmp - "$work/contracts"
sed 's/Truncated(offset)/Truncated(position)/' "$project" > "$app"
sed 's/item.Truncated.offset/item.Truncated.position/g' "$handler" > "$src"
reject record-mismatch --require-records "$work/records"
# Exercise the declaration and the constructor on opposite sides of a batch.
reset_input
awk 'BEGIN { for(i=1;i<=1023;i++) {
    print "intent Pad" i "(n:0..1) -> 0..1 { uses []; ensures result==n; }"
    print "fn pad" i " implements Pad" i " { return [n]=n; }"
} }' > "$work/pad.cl"
sed '/^    Importer /i\    Pad "pad.cl" uses [] exports [pad1],' "$project" > "$app"
native "$seed" build "$app" decode --strict --separate --require-records "$work/records" -o "$work/batch"
test "$(native "$work/batch" 2 13)" = -65550
reset_input
# Changing a constructor in a warm session must invalidate the caller.
mkfifo "$work/request" "$work/logpipe"
native "$seed" build "$app" decode --strict --separate --incremental -o "$work/cold" \
    < "$work/request" 2> "$work/logpipe" &
pid=$!
exec 3> "$work/request" 4< "$work/logpipe"
while IFS= read -r line <&4; do
    case "$line" in incremental*) break ;; esac
done
test "$(native "$work/cold" 0 73)" = 73
sed -i 's/Loaded:data/Truncated:data/' "$decode"
printf '%s\n' "$work/wrong" >&3
exec 3>&-
cat <&4 > "$work/error"
exec 4<&-
code=0
wait "$pid" || code=$?
test "$code" = 1
grep -Fq 'postcondition Decode' "$work/error"
test ! -e "$work/wrong"
# Return with one live allocation on each branch. A missed cleanup would
# exhaust the address limit long before the final iteration.
reset_input
sed -e 's/Import(item:ImportResult)/Import(n:1..524288, item:ImportResult)/' \
    -e '/^    Loaded {/c\
    Loaded {\
        [n] var data[heap n]:0..65535=0;\
        [data,item.Loaded.mesh] data[0]=item.Loaded.mesh;\
        [data] if (data[0]==0) { [] return 0; }\
        [data] return data[0];\
    }' \
    -e '/^    Truncated {/c\
    Truncated {\
        [n] var partData[heap n]:0..65535=0;\
        [partData,item.Truncated.offset] partData[0]=item.Truncated.offset;\
        [partData] return -1-partData[0];\
    }' \
    -e '/^    Unsupported {/c\
    Unsupported {\
        [n] var badData[heap n]:0..65535=0;\
        [badData,item.Unsupported.format] badData[0]=item.Unsupported.format;\
        [badData] return -65537-badData[0];\
    }' "$handler" > "$src"
cat > "$decode" <<'EOF'
intent Decode(n:1..524288, data:0..65535) -> 0..65535 {
    uses [Import];
    ensures result==data;
}
proc decode implements Decode {
    [] var i:0..64=0;
    [i] while (i<64)
        invariant [i] i<=64;
        decreases [i] 64-i;
    {
        [importResult,n,data] var a:-131072..65535=importResult(n,ImportResult{Loaded:data});
        [a,data] assert a==data;
        [importResult,n,data] var b:-131072..65535=importResult(n,ImportResult{Truncated:data});
        [b,data] assert b== -1-data;
        [importResult,n,data] var c:-131072..65535=importResult(n,ImportResult{Unsupported:data});
        [c,data] assert c== -65537-data;
        [i] i=i+1;
    }
    [data] return data;
}
EOF
native "$seed" build "$app" decode --strict --separate -o "$work/repeat"
for value in 0 65535; do
    test "$(ulimit -v 12000; native "$work/repeat" 524288 "$value")" = "$value"
done
echo 'AMD64 variant constructors, branch isolation, contracts, incremental builds and cleanup passed'
