#!/bin/sh
# Named result types, per-leaf proof and graph, ordinary and rolling builds.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
reject() {
    expected=$1
    shift
    status=0
    native "$seed" "$@" > "$work/out" 2> "$work/errors" || status=$?
    if [ "$status" != 1 ] || ! grep -qF "$expected" "$work/errors"; then
        cat "$work/errors" >&2
        echo "expected $expected from $*" >&2
        exit 1
    fi
    test ! -s "$work/out"
    test ! -e "$work/rejected"
}
project=examples/vertex_return.clproj
kernel=examples/translate_value.cl
source=examples/vertex_map.cl
app="$work/vertex_return.clproj"
op="$work/translate_value.cl"
caller="$work/vertex_map.cl"
cp "$project" "$kernel" "$source" "$work/"
native "$seed" contracts "$app" > "$work/contract"
native "$seed" contracts "$app" --separate | cmp - "$work/contract"
grep -Fq '"recordResult":{"type":"Vertex","source":"vertex","field":"position.x","preserveOthers":true}' "$work/contract"
native "$seed" records "$app" > "$work/types"
grep -Fq '"record":"Vertex","returns":"Vertex"' "$work/types"
test "$(grep -o '"preserved":true' "$work/types" | wc -l)" = 11
reject record-mismatch check "$app" --require-records examples/vertex_map.records.json
native "$seed" context "$app" edit moved.position.x --links > "$work/x"
grep -qF '"depends":["translate","source.position.x","delta"]' "$work/x"
grep -qF '"callee":"translate","builtin":false,"parameters":[{"binding":1,"name":"vertex.position.x"' "$work/x"
native "$seed" context "$app" edit mesh.normal.z --links > "$work/z"
grep -qF '"depends":["mesh.normal.z","index","moved.normal.z"]' "$work/z"
for target in linux-amd64 windows-amd64; do
    output="$work/$target"
    native "$seed" build "$app" edit --target "$target" --strict -o "$output.flat"
    printf '%s\n' "$output.warm" | native "$seed" build "$app" edit --strict --target "$target" --separate \
        --incremental --require-records "$work/types" --require-contracts "$work/contract" -o "$output" 2> "$work/log"
    grep -qF 'native compiled=0 code_hits=2' "$work/log"
    grep -qF 'verified=0 proof_hits=2' "$work/log"
    cmp "$output" "$output.warm"
done
for output in "$work/linux-amd64" "$work/linux-amd64.flat"; do
    test "$(native "$output" 0 50 50 -0.25 0.0 255)" = 100
    test "$(native "$output" 2 -50 -50 1.0 1.0 0)" = -100
done
reject record-result-context build "$app" translate --strict --separate -o "$work/rejected"
sed 's/let next \[vertex.position.x,delta\] = /[vertex.position.x,delta] var next:-100..100 @Metre=/;s/^fn /proc /;s/return \[next\] = /[next] return /' "$kernel" > "$op"
native "$seed" build "$app" edit --separate --strict -o "$work/proc"
test "$(native "$work/proc" 1 17 -23 -1.0 0.5 45)" = -6
sed 's/delta/return/g' "$kernel" > "$op"
native "$seed" check "$app" --strict >/dev/null
sed 's/vertex with position.x=next/next/' "$kernel" > "$op"
reject record-return check "$app"
sed 's/vertex with position.x=next/vertex with position.y=next/' "$kernel" > "$op"
reject record-return check "$app" --separate
sed 's/result.position.x/result/' "$kernel" > "$op"
reject record-result check "$app"
sed 's/result.position.x/result.normal.x/' "$kernel" > "$op"
reject record-result check "$app"
sed 's/let next \[vertex.position.x,delta\] = vertex.position.x+delta;/let next [vertex.position.x,delta] = vertex.position.x;/' "$kernel" > "$op"
reject unused-dependency check "$app" --separate
sed 's/position.x=next;/position.x=next-next;/' "$kernel" > "$op"
reject 'proof-required Translate' check "$app" --separate
cp "$kernel" "$op"
sed 's/\[translate,source,delta\] var moved:Vertex=translate(source,delta);/[translate,source.position.x,delta] var x:-100..100 @Metre=translate(source.position.x,delta); [source] var moved:Vertex=Vertex{source};/' "$source" > "$caller"
reject record-result-context check "$app"
sed '/\[\] color.a=255;/d' "$source" > "$caller"
reject record-field check "$app"
cp "$source" "$caller"
echo 'record Other(position:Position, normal:Direction, uv:UV, color:RGBA);' >> "$app"
sed 's/-> Vertex/-> Other/' "$kernel" > "$op"
reject record-return-type check "$app" --separate
cp "$kernel" "$op"
sed 's/source:Vertex/source:Other/' "$source" > "$caller"
reject record-binding check "$app"
cp "$source" "$caller"
echo 'record Borrowed(position:Position, data[1]:0..1);' >> "$app"
sed 's/:Vertex with/:Borrowed with/;s/-> Vertex/-> Borrowed/' "$kernel" > "$op"
reject record-return-field check "$app"
# A declaration may follow its implementation in an ordinary project.
echo 'project ["early.cl","late.cl"]; record P(result:0..10);' > "$work/plain.clproj"
echo 'intent Copy(v:P with result) -> P { uses []; ensures result.result==v.result; }' > "$work/late.cl"
echo 'fn copy implements Copy { return [v.result] = v with result=v.result; }' > "$work/early.cl"
native "$seed" check "$work/plain.clproj" --strict >/dev/null
echo 'fn copy implements Copy { return [v.result] = v.result; }' > "$work/early.cl"
reject record-return check "$work/plain.clproj"
# Publish provider metadata again after the first signature window retires.
cp "$kernel" "$op"
awk 'BEGIN { for(i=1;i<=1023;i++) {
  print "intent Pad" i "(n:0..1) -> 0..1 { uses []; ensures result==n; }"
  print "fn pad" i " implements Pad" i " { return [n]=n; }"
} }' > "$work/pad.cl"
sed '/^    Mesh /i\    Pad "pad.cl" uses [] exports [pad1],' "$project" > "$app"
native "$seed" build "$app" edit --strict --separate --require-records "$work/types" -o "$work/batch"
test "$(native "$work/batch" 0 11 -7 -0.25 0.625 9)" = 4
# Only the field identity changes. The caller still promises to change X.
cp "$project" "$app"
mkfifo "$work/in" "$work/messages"
native "$seed" build "$app" edit --strict --separate --incremental -o "$work/cold" \
    < "$work/in" 2> "$work/messages" &
pid=$!
exec 3>"$work/in" 4<"$work/messages"
while IFS= read -r line <&4; do
    case "$line" in incremental*) break ;; esac
done
sed 's/position\.x/position.y/g' "$kernel" > "$op"
printf '%s\n' "$work/rejected" >&3
exec 3>&-
cat <&4 > "$work/warm-errors"
exec 4<&-
code=0
wait "$pid" || code=$?
test "$code" = 1
grep -Fq 'proof-required Edit' "$work/warm-errors" || { cat "$work/warm-errors" >&2; exit 1; }
test ! -e "$work/rejected"
echo 'AMD64 named record results passed'
