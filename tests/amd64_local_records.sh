#!/bin/sh
# Local values retain field names, element indices, types and units.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=examples/vertex.clproj
app="$work/vertex.clproj"
src="$work/vertex.cl"
reject() {
    code=0
    native "$seed" check "$app" --strict --separate > "$work/out" 2> "$work/error" || code=$?
    if [ "$code" != 1 ] || ! grep -Fq "$1" "$work/error"; then
        cat "$work/error" >&2
        echo "expected $1" >&2
        exit 1
    fi
}
native "$seed" context "$project" edit mesh.normal.z --links > "$work/links"
grep -Fq '"matches":[24]' "$work/links"
grep -Fq '"depends":["mesh.normal.z","index","source.normal.z"],"reads":[1,12],"writes":[24]' "$work/links"
grep -Eq '"op":"at","line":[0-9]+,"inputs":\[[0-9]+\],"binding":24,"access":"write"' "$work/links"
for target in linux-amd64 windows-amd64; do
    out="$work/$target"
    native "$seed" build "$project" edit --strict --target "$target" -o "$out.flat"
    printf '%s\n' "$out.warm" | native "$seed" build "$project" edit --strict --separate --target "$target" \
        --incremental -o "$out" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
    grep -Fq 'native compiled=0 code_hits=1' "$work/log"
    cmp "$out" "$out.warm"
done
for binary in "$work/linux-amd64" "$work/linux-amd64.flat"; do
    test "$(native "$binary" 0 -99 0.5 0.25 71)" = -99
    test "$(native "$binary" 2 100 -1.0 1.0 255)" = 100
done
cp "$project" "$app"
# Read the stored binary64 field after the position change.
sed 's/ -> -100\.\.100 @Metre/ -> -1.0..1.0/;s/result==next/result==light/;s/mesh.position.x,index\] return mesh\[index\].position.x/mesh.normal.z,index] return mesh[index].normal.z/' examples/vertex.cl > "$src"
native "$seed" build "$app" edit --separate -o "$work/normal"
test "$(native "$work/normal" 2 -77 -0.75 0.625 7)" = -0.75
sed 's/mesh.normal.z,index,source.normal.z/index,source.normal.z/' examples/vertex.cl > "$src"
reject 'missing-dependency mesh.normal.z'
sed 's/index:0\.\.2/index:0..3/' examples/vertex.cl > "$src"
reject 'index-range mesh.normal.z'
sed 's/mesh\[index\].normal.z=/mesh.normal[index].z=/' examples/vertex.cl > "$src"
reject 'record-index mesh.normal.z'
sed 's/mesh.position.x,index,next/mesh.position.x,index,red/;s/position.x=next/position.x=red/' examples/vertex.cl > "$src"
reject 'unit-mismatch Metre'
sed 's/mesh\[index\].normal.z==light/mesh[index].normal.z==1.0/;s/mesh.normal.z,index,light/mesh.normal.z,index/' examples/vertex.cl > "$src"
reject 'assertion proof required'
sed 's/mesh\.position\.x,index,next/mesh.position.x,next/;s/mesh\[index\].position.x=next/mesh[2].position.x=next/' examples/vertex.cl > "$src"
reject 'proof-required Edit'
sed 's/mesh\[3\]/mesh[100]/' examples/vertex.cl > "$src"
reject 'array-size mesh.color.b'
cp examples/vertex.cl "$src"
sed 's/color:RGBA/color:RGBA, extra:Position/' "$project" > "$app"
native "$seed" check "$app" --strict > /dev/null
echo 'record TooMany(a:RGBA,b:RGBA,c:RGBA,d:RGBA);' >> "$app"
reject 'arity'
cp "$project" "$app"
echo 'record Bad(n:1..4,values[n]:0..1);' >> "$app"
reject 'record-length values'
cat > "$app" <<'EOF'
project modules [Mesh "vertex.cl" uses [] exports [readX]];
record Position(x:0..20, y:0..20);
record UV(x:0..20, y:0..20);
record Vertex(position:Position, uv:UV);
EOF
cat > "$src" <<'EOF'
intent First(p:Position) -> 0..20 { uses []; ensures result==p.x; }
fn first implements First { return [p.x]=p.x; }
intent ReadX(n:0..20) -> 0..20 { uses [First]; ensures result==n; }
proc readX implements ReadX {
    [] var item:Vertex=0;
    [n] item.position.x=n;
    [first,item.position.x,item.position.y] return first(Position{item.position});
}
EOF
native "$seed" build "$app" readX --strict -o "$work/child"
test "$(native "$work/child" 17)" = 17
# A nominal change alone must be rechecked before a warm proof lookup.
mkfifo "$work/request" "$work/logpipe"
native "$seed" build "$app" readX --strict --separate --incremental -o "$work/cold" \
    < "$work/request" 2> "$work/logpipe" &
pid=$!
exec 3> "$work/request" 4< "$work/logpipe"
while IFS= read -r line <&4; do
    case "$line" in incremental*) break ;; esac
done
test "$(native "$work/cold" 15)" = 15
sed -i 's/position:Position/position:UV/' "$app"
printf '%s\n' "$work/wrong" >&3
exec 3>&-
cat <&4 > "$work/error"
exec 4<&-
code=0
wait "$pid" || code=$?
test "$code" = 1
grep -Fq 'record-binding item.position' "$work/error"
test ! -e "$work/wrong"
sed -i 's/position:UV/position:Position/;s/readX/pick/' "$app"
cat > "$src" <<'EOF'
intent Pick(flag:0..1) -> 0..1 { uses []; ensures result==flag; }
proc pick implements Pick {
    [flag] if (flag==1) {
        [] var item:Position=0;
        [flag] item.x=flag;
        [item.x] return item.x;
    } else {
        [] var item:UV=0;
        [item.y] return item.y;
    }
}
EOF
native "$seed" build "$app" pick --strict --separate -o "$work/pick"
test "$(native "$work/pick" 0)" = 0
test "$(native "$work/pick" 1)" = 1
sed -i 's/var item:Position/var item=0; [] var item:Position/' "$src"
reject 'duplicate item'
sed -i 's/var item=0; \[\] var item:Position=0;/var item:Position=0; [] var item=0;/' "$src"
reject 'duplicate item'
echo 'AMD64 local records and indexed fields passed'
