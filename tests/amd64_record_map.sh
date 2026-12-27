#!/bin/sh
# A typed map lifts a verified scalar operation over a record. Test the
# record graph, scalar proof and emitted value together on both targets.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=examples/vertex_map.clproj
app="$work/vertex_map.clproj"
sample=examples/vertex_map.cl
src="$work/vertex_map.cl"
kernel=examples/translate.cl
op="$work/translate.cl"
reject() {
    wanted=$1
    shift
    code=0
    native "$seed" check "$app" --strict --separate "$@" > "$work/out" 2> "$work/error" || code=$?
    if [ "$code" != 1 ] || ! grep -Fq "$wanted" "$work/error"; then
        cat "$work/error" >&2
        echo "expected $wanted" >&2
        exit 1
    fi
}
native "$seed" records "$project" > "$work/records"
native "$seed" records "$project" --separate > "$work/separate"
cmp "$work/records" "$work/separate"
cmp "$work/records" examples/vertex_map.records.json
grep -Fq '"map":"Vertex","returns":"Vertex","binding":1,"field":"position.x"' "$work/records"
grep -Fq '"name":"normal.z","preserved":true,"nested":["Direction"]' "$work/records"
test "$(grep -o '"preserved":true' "$work/records" | wc -l)" = 11
native "$seed" context "$project" edit moved.position.x --links > "$work/x"
grep -Fq '"depends":["translate","source.position.x","delta"],"reads":[8,3],"writes":[20]' "$work/x"
grep -Fq '"callee":"translate","builtin":false,"parameters":[{"binding":1,"name":"x"' "$work/x"
native "$seed" context "$project" edit moved.normal.z --links > "$work/z"
grep -Fq '"depends":["source.normal.z"],"reads":[13],"writes":[25],"targets":[],"calls":[]' "$work/z"
native "$seed" context "$project" edit mesh.normal.z --links > "$work/array"
grep -Fq '"depends":["mesh.normal.z","index","moved.normal.z"],"reads":[1,25],"writes":[37]' "$work/array"
for target in linux-amd64 windows-amd64; do
    out="$work/$target"
    native "$seed" build "$project" edit --target "$target" --strict -o "$out.flat"
    printf '%s\n' "$out.warm" | native "$seed" build "$project" edit --strict --target "$target" --separate \
        --incremental --require-records "$work/records" -o "$out" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
    grep -Fq 'native compiled=0 code_hits=2' "$work/log"
    grep -Fq 'incremental verified=0 proof_hits=2' "$work/log"
    cmp "$out" "$out.warm"
done
for binary in "$work/linux-amd64" "$work/linux-amd64.flat"; do
    test "$(native "$binary" 0 50 50 -0.25 0.0 255)" = 100
    test "$(native "$binary" 2 -50 -50 1.0 1.0 0)" = -100
    test "$(native "$binary" 1 17 -23 -1.0 0.5 45)" = -6
done
cp "$project" "$app"
cp "$kernel" "$op"
cp "$sample" "$src"
# Cross a batch boundary and reuse the imported scalar contract.
awk 'BEGIN { for(i=1;i<=1023;i++) {
  print "intent Pad" i "(n:0..1) -> 0..1 { uses []; ensures result==n; }"
  print "fn pad" i " implements Pad" i " { return [n]=n; }"
} }' > "$work/pad.cl"
sed '/^    Mesh /i\    Pad "pad.cl" uses [] exports [pad1],' "$project" > "$app"
native "$seed" build "$app" edit --strict --separate --require-records "$work/records" -o "$work/batch"
test "$(native "$work/batch" 0 11 -7 -0.25 0.625 9)" = 4
# Borrowed fields may not be preserved in a new record.
cp "$project" "$app"
echo 'record Borrowed(position:Position, values[1]:0..1);' >> "$app"
sed 's/Vertex(position.x)/Borrowed(position.x)/' "$kernel" > "$op"
reject 'record-map-field position.x'
cp "$kernel" "$op"
# Same field shapes still have different identities and declared order.
sed 's/Position/Location/g' "$project" > "$app"
reject record-mismatch --require-records "$work/records"
sed 's/Position(x:/Position(tmp:/;s/, y:-100/, x:-100/;s/Position(tmp:/Position(y:/' "$project" > "$app"
sed '/position.x=start;/c\
        [] position.y=0;
      /position.y=0;/c\
        [start] position.x=start;' "$sample" > "$src"
reject record-mismatch --require-records "$work/records"
cp "$project" "$app"
echo 'record Other(position:Position, normal:Direction, uv:UV, color:RGBA);' >> "$app"
sed 's/source:Vertex/source:Other/' "$sample" > "$src"
reject 'record-binding source.position.x'
sed 's/moved:Vertex/moved:Other/' "$sample" > "$src"
reject 'record-map translate'
sed 's/translate,source,delta/translate,source/' "$sample" > "$src"
reject 'missing-dependency delta'
sed 's/translate,source,delta/source,delta/' "$sample" > "$src"
reject 'missing-dependency translate'
sed 's/translate(source,delta)/translate(source,moved.position.x)/;s/translate,source,delta/translate,source,moved.position.x/' "$sample" > "$src"
reject 'record-map-result moved.position.x'
# The projected field and a separately declared argument can coincide.
sed 's/translate,source,delta/translate,source,source.position.x/;s/translate(source,delta)/translate(source,source.position.x)/;s/result==start+delta/result==start+start/' "$sample" > "$src"
native "$seed" build "$app" edit --strict --separate -o "$work/double"
test "$(native "$work/double" 1 13 2 -0.25 0.5 9)" = 26
sed -i 's/translate,source,source.position.x/translate,source/' "$src"
reject 'missing-dependency source.position.x'
cp "$sample" "$src"
cp "$project" "$app"
sed 's/Vertex(position.x)/Vertex(normal.x)/' "$kernel" > "$op"
reject 'record-map-type translate'
sed 's/Vertex(position.x)/Vertex(position.missing)/' "$kernel" > "$op"
reject 'record-map-field position.missing'
sed 's/map translate/map move.x/' "$kernel" > "$op"
reject 'record-reference move'
sed 's/Translate(x:-100/Translate(x:0/' "$kernel" > "$op"
reject 'argument-range translate'
sed 's/Translate(x:/Translate(x[1]:/' "$kernel" > "$op"
reject 'record-map-parameter translate'
cp "$kernel" "$op"
# Changing only the field selection must invalidate this consumer's
# proof even though the scalar implementation did not change.
mkfifo "$work/request" "$work/logpipe"
native "$seed" build "$app" edit --strict --separate --incremental -o "$work/cold" \
    < "$work/request" 2> "$work/logpipe" &
pid=$!
exec 3> "$work/request" 4< "$work/logpipe"
while IFS= read -r line <&4; do
    case "$line" in incremental*) break ;; esac
done
test "$(native "$work/cold" 1 15 7 -0.5 0.5 0)" = 22
sed -i 's/Vertex(position.x)/Vertex(position.y)/' "$op"
printf '%s\n' "$work/wrong" >&3
exec 3>&-
cat <&4 > "$work/error"
exec 4<&-
code=0
wait "$pid" || code=$?
test "$code" = 1
grep -Fq 'proof-required Edit' "$work/error"
test ! -e "$work/wrong"
# Binary64, no additional arguments, and a reversed declaration order.
sed '1,4cproject modules [Mesh "vertex_map.cl" uses [] exports [edit]];' "$project" > "$app"
cat > "$src" <<'EOF'
intent Edit<i64>(light:-1.0..1.0) -> -1.0..1.0 { uses [Flip]; ensures result== -light; }
proc edit implements Edit {
    [] var v:Vertex=0;
    [light] v.normal.z=light;
    [flip,v] var w:Vertex=flip(v);
    [w.normal.z] return w.normal.z;
}
intent Flip<i64>(x:-1.0..1.0) -> -1.0..1.0 { uses []; ensures result== -x; }
map flip implements Flip on Vertex(normal.z) { [x] return -x; }
EOF
native "$seed" build "$app" edit --strict -o "$work/flip"
test "$(native "$work/flip" 0.25)" = -0.25
echo 'AMD64 typed record maps passed'
