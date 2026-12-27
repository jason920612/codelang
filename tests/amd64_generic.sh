#!/bin/sh
# Two instantiations of one file must preserve independent units, views,
# source positions, proof interfaces and native cache identities.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=examples/slots_demo.clproj
template=examples/slots.cl
sample=examples/slots_demo.cl
app="$work/slots_demo.clproj"
src="$work/slots.cl"
client="$work/slots_demo.cl"
reset_input() {
    cp "$template" "$src"
    cp "$sample" "$client"
    cp "$project" "$app"
}
reject() {
    message=$1
    shift
    for flag in '' --separate; do
        code=0
        native "$seed" check "$app" --strict $flag "$@" > "$work/out" 2> "$work/error" || code=$?
        if [ "$code" != 1 ] || ! grep -Fq "$message" "$work/error"; then
            cat "$work/error" >&2
            echo "expected $message, exit $code" >&2
            exit 1
        fi
    done
}
for report in contracts modules records; do
    native "$seed" "$report" "$project" > "$work/$report"
    native "$seed" "$report" "$project" --separate > "$work/other"
    cmp "$work/$report" "$work/other"
done
cmp "$work/modules" examples/slots_demo.modules.json
grep -Fq '"instance":"Materials","element":"Material","field":"id"' "$work/modules"
grep -Fq '"items",[0,65535,"Vertex"],["n"]' "$work/contracts"
grep -Fq '"items",[0,255,"Material"],["n"]' "$work/contracts"
test "$(grep -o '"updates":\["items","index","entry.id"\]' "$work/contracts" | wc -l)" = 2
grep -Fq '"function":"Vertices_put","binding":4,"record":"entry","type":"Vertex"' "$work/records"
native "$seed" context "$project" Materials_fetch items --links > "$work/get"
grep -Fq '"file":"examples/slots.cl","line":11,"instance":"Materials","element":"Material","field":"id"' "$work/get"
grep -Fq '"depends":["items","index"],"reads":[2,3],"writes":[4]' "$work/get"
native "$seed" context "$project" lookup surfaces --links > "$work/caller"
grep -Fq '"callee":"Materials_put","builtin":false,"parameters":[{"binding":1,"name":"n","access":"read"},{"binding":2,"name":"items","access":"readwrite"}' "$work/caller"
grep -Fq '"callee":"Materials_fetch","builtin":false,"parameters":[{"binding":1,"name":"n","access":"read"},{"binding":2,"name":"items","access":"read"}' "$work/caller"
# Only the second instance is selected. No first instance has been parsed.
for flag in '' --separate; do
    native "$seed" check "$project" --module Materials --strict $flag > "$work/one"
    test "$(grep -c '^VERIFIED Materials_' "$work/one")" = 2
    if grep -q Vertices "$work/one"; then exit 1; fi
done
for target in linux-amd64 windows-amd64; do
    out="$work/$target"
    native "$seed" build "$project" lookup --strict --target "$target" -o "$out.flat"
    printf '%s\n' "$out.warm" | native "$seed" build "$project" lookup --target "$target" --strict --separate \
        --incremental --require-modules "$work/modules" -o "$out" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
    grep -Fq 'native compiled=0 code_hits=5' "$work/log"
    grep -Fq 'incremental verified=0 proof_hits=5' "$work/log"
    cmp "$out" "$out.warm"
done
for exe in "$work/linux-amd64" "$work/linux-amd64.flat"; do
    test "$(native "$exe" 0 255 1 0)" = 0
    test "$(native "$exe" 65535 0 1048576 1048575)" = 65535
    test "$(native "$exe" 35 5 111 93)" = 35
done
reset_input
sed 's/index,material.id\]/index,vertex.id]/;s/Material{material}/Vertex{vertex}/' "$sample" > "$client"
reject 'record-argument Materials_put'
sed 's/255 @Material/65535 @Material/' "$project" > "$app"
sed 's/255 @Material/65535 @Material/g; s/n,surfaces,index,material.id/n,positions,index,material.id/;s/Materials_put(n,surfaces/Materials_put(n,positions/' "$sample" > "$client"
reject 'unit-mismatch Vertex'
reset_input
sed '/^    \[Materials_put/i\    [surfaces] seal surfaces;' "$sample" > "$client"
reject 'read-only surfaces'
sed 's/Materials_put,n,surfaces,index,material.id/Materials_put,n,surfaces,index/' "$sample" > "$client"
reject 'missing-dependency material.id'
reset_input
sed 's/255 @Material/255 @Vertex/' "$project" > "$app"
reject 'slots.cl:3: Materials<Material.id> generic-field id'
status=0
native "$seed" diagnose "$app" > "$work/diagnosis" 2> "$work/error" || status=$?
test "$status" = 1
grep -Fq 'slots.cl","line":3,"instance":"Materials","element":"Material","field":"id"},"code":"generic-field"' "$work/diagnosis"
sed 's/for Material/for Missing/' "$project" > "$app"
reject 'Materials<Missing.id> generic-field id'
sed 's/0\.\.255 @Material/0.0..255.0/' "$project" > "$app"
reject 'Materials<Material.id> generic-field id'
sed 's/ for Material//' "$project" > "$app"
reject duplicate-source
sed 's/ for Vertex//' "$project" > "$app"
reject duplicate-source
reset_input
sed 's/ensures result==items\[index\];/ensures result==items[index]+1;/' "$template" > "$src"
reject 'slots.cl:8: Vertices<Vertex.id> proof-required Vertices_Fetch'
sed 's/-> Value/-> Value\/Vertex*Material/' "$template" > "$src"
reject 'generic-type Value'
sed 's/generic T(id:Value)/generic T(id:T)/' "$template" > "$src"
reject 'generic-field id'
# Even if a scalar alias has the spelling of a concrete record, the
# substitution of T is not another occurrence of the scalar alias.
sed 's/Value/Vertex/g' "$template" > "$src"
native "$seed" build "$app" lookup --strict --separate -o "$work/alias"
test "$(native "$work/alias" 812 4 3 2)" = 812
# Dotted names and the field selected by map retain their exact identity.
cat > "$app" <<'EOF'
project modules [Vertices "slots.cl" for Vertex uses [] exports [Vertices_get, Vertices_same]];
record Vertex(_id:0..255 @Vertex, Vertices_id:0..255 @Vertex);
EOF
cat > "$src" <<'EOF'
generic T(_id:Value);
intent _Get(entry:T) -> Value { uses []; ensures result==entry._id; }
proc _get implements _Get { [entry._id] return entry._id; }
intent _Same(x:Value) -> Value { uses []; ensures result==x; }
map _same implements _Same on T(_id) { [x] return x; }
EOF
native "$seed" build "$app" Vertices_get --strict --separate -o "$work/field"
test "$(native "$work/field" 4 80)" = 4
native "$seed" records "$app" > "$work/field-records"
grep -Fq '"map":"Vertex","returns":"Vertex","binding":1,"field":"_id"' "$work/field-records"
# A different parameter in the manifest must invalidate the module lock.
sed -i 's/Vertex/Other/g' "$app"
native "$seed" modules "$app" > "$work/other-modules"
sed -i 's/Other/Vertex/g' "$app"
reject module-mismatch --require-modules "$work/other-modules"
# A shared template can span a separate file's source pages, with unrelated
# code between the two instantiations. Code and diagnostics use the right owner.
reset_input
awk 'BEGIN { for(i=1;i<=1020;i++) {
    print "intent Pad" i "(n:0..1) -> 0..1 { uses []; ensures result==n; }"
    print "fn pad" i " implements Pad" i " { return [n]=n; }"
} }' > "$work/pad.cl"
sed '/^    Materials /i\    Pad "pad.cl" uses [] exports [pad1],' "$project" > "$app"
awk 'BEGIN { for(i=0;i<32768;i++) print "" }' > "$src"
cat "$template" >> "$src"
native "$seed" build "$app" lookup --strict --separate -o "$work/batch"
test "$(native "$work/batch" 199 5 12 6)" = 199
sed -i 's/255 @Material/255 @Vertex/' "$app"
reject 'slots.cl:32771: Materials<Material.id> generic-field id'
reset_input
mkfifo "$work/request" "$work/logpipe"
native "$seed" build "$app" lookup --strict --separate --incremental -o "$work/cold" \
    < "$work/request" 2> "$work/logpipe" &
pid=$!
exec 3> "$work/request" 4< "$work/logpipe"
response() {
    while IFS= read -r line <&4; do
        echo "$line"
        case "$line" in incremental*) return 0 ;; esac
    done
    return 1
}
response > "$work/first"
test "$(native "$work/cold" 123 255 17 16)" = 123
sed -i 's/255 @Material/127 @Material/g' "$app" "$client"
printf '%s\n' "$work/changed" >&3
response > "$work/change-log" || { cat "$work/change-log" >&2; exit 1; }
grep -Fq 'verify Materials_fetch' "$work/change-log"
grep -Fq 'verify Materials_put' "$work/change-log"
grep -Fq 'verify lookup' "$work/change-log"
grep -Fq 'native compiled=3 code_hits=2' "$work/change-log"
grep -Fq 'incremental verified=3 proof_hits=2' "$work/change-log"
if grep -q 'verify Vertices_' "$work/change-log"; then exit 1; fi
test "$(native "$work/changed" 744 127 4 2)" = 744
sed -i 's/127 @Material/63 @Material/g' "$app"
printf '%s\n' "$work/wrong" >&3
exec 3>&-
cat <&4 > "$work/error"
exec 4<&-
code=0
wait "$pid" || code=$?
test "$code" = 1
grep -Fq 'array-range surfaces' "$work/error"
test ! -e "$work/wrong"
echo 'AMD64 generic module instances, contracts, views, diagnostics and isolated reuse passed'
