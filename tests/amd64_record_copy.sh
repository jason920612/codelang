#!/bin/sh
# Whole numeric records have value semantics, even for two elements of
# the same array. Every projected edge retains its use-site index.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=examples/vertex_copy.clproj
sample=examples/vertex_copy.cl
app="$work/vertex_copy.clproj"
src="$work/vertex_copy.cl"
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
grep -Fq '"depends":["mesh.normal.z","index","source.normal.z"],"reads":[1,12],"writes":[24]' "$work/links"
grep -Fq '"depends":["mesh.normal.z","index"],"reads":[24,1],"writes":[36]' "$work/links"
for mode in read write; do
    grep -Eq '"op":"at","line":[0-9]+,"inputs":\[[0-9]+\],"binding":24,"access":"'"$mode"'"' "$work/links"
done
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
native "$seed" context "$project" edit source.normal.z --links > "$work/fields"
grep -Fq '"location":{"file":"examples/vertex_copy.cl","line":15},"parent":0,"arm":"body","depends":["light"],"reads":[3],"writes":[12]' "$work/fields"
sed '/position.y=0;/d' "$sample" > "$src"
reject 'record-field source.position.y'
sed 's/position.y=0/position.x=0/' "$sample" > "$src"
reject 'record-field source.position.y'
sed '/color.a=255;/d' "$sample" > "$src"
reject 'record-field source.color.a'
sed 's/color.a=255;/color.a=255; [] color.a=0;/' "$sample" > "$src"
reject 'record-extra source'
sed 's/\[red\] color.r/[] color.r/' "$sample" > "$src"
reject 'missing-dependency red'
sed 's/^\( *\)\[\] var source:/\1[red] var source:/' "$sample" > "$src"
reject 'unused-dependency red'
sed 's/\[\] color.g=0;/[source.color.b] color.g=source.color.b;/' "$sample" > "$src"
reject 'unknown-value source.color.b'
sed 's/\[\] position.y=0;/[red] position.y=red;/' "$sample" > "$src"
reject 'unit-mismatch Metre'
sed 's/var source:Vertex/var source[2]:Vertex/' "$sample" > "$src"
reject 'record-array-initializer source'
# No zero is ever needed, even for an intermediate value. Later
# fields may depend explicitly on an earlier field.
echo 'record Interval(start:1..10, stop:2..11);' >> "$app"
cat > "$src" <<'EOF'
intent Edit(n:1..10) -> 2..11 { uses []; ensures result==n+1; }
proc edit implements Edit {
    [] var span:Interval={
        [n] start=n;
        [span.start] stop=span.start+1;
    };
    [span] var saved:Interval=Interval{span};
    [saved.stop] return saved.stop;
}
EOF
native "$seed" build "$app" edit --strict --separate -o "$work/interval"
test "$(native "$work/interval" 10)" = 11
sed -i 's/\[n\] start=n;/[] start=0;/' "$src"
reject 'local-range span.start'
cp "$project" "$app"
# Copy between elements, including equal indices, then between locals.
sed '/var saved:Vertex=/c\
    [mesh,index] mesh[1]=Vertex{mesh[index]};\
    [mesh] var another:Vertex=Vertex{mesh[1]};\
    [] var saved:Vertex=0;\
    [another] saved=Vertex{another};' "$sample" > "$src"
native "$seed" build "$app" edit --strict --separate -o "$work/copy"
for i in 0 1 2; do test "$(native "$work/copy" "$i" 67 -0.75 0.5 7)" = 67; done
sed 's/ -> -100\.\.100 @Metre/ -> -1.0..1.0/;s/result==next/result==light/;s/saved.position.x\] return saved.position.x/saved.normal.z] return saved.normal.z/' "$sample" > "$src"
native "$seed" build "$app" edit --strict -o "$work/normal"
test "$(native "$work/normal" 1 -77 -0.75 0.625 7)" = -0.75
sed 's/mesh,index,source/mesh,index/' "$sample" > "$src"
reject 'missing-dependency source'
sed 's/mesh,index,source/mesh,source/' "$sample" > "$src"
reject 'missing-dependency index'
sed 's/mesh,index,source/mesh,index,source,red/' "$sample" > "$src"
reject 'unused-dependency red'
sed 's/index:0\.\.2/index:0..3/' "$sample" > "$src"
reject 'index-range mesh.position.x'
sed 's/Vertex{mesh\[index\]}/Vertex{mesh[index,1]}/' "$sample" > "$src"
reject 'record-copy'
sed '/var saved:Vertex=/a\
    [mesh,saved.color.r] saved=Vertex{mesh[saved.color.r]};' "$sample" > "$src"
reject 'record-index saved.color.r'
sed 's/mesh\[index\].position.x==0/mesh[index].position.x==1/' "$sample" > "$src"
reject 'assertion proof required'
echo 'record Other(position:Position, normal:Direction, uv:UV, color:RGBA);' >> "$app"
sed 's/saved:Vertex=Vertex/saved:Vertex=Other/' "$sample" > "$src"
reject 'record-binding saved'
sed 's/mesh\[3\]:Vertex/mesh[3]:Other/' "$sample" > "$src"
reject 'record-binding mesh.position.x'
# A nominal edit leaves all scalar expressions identical. It must be
# checked before consulting the cached proof and machine code.
cp "$sample" "$src"
mkfifo "$work/request" "$work/logpipe"
native "$seed" build "$app" edit --strict --separate --incremental -o "$work/cold" \
    < "$work/request" 2> "$work/logpipe" &
pid=$!
exec 3> "$work/request" 4< "$work/logpipe"
while IFS= read -r line <&4; do
    case "$line" in incremental*) break ;; esac
done
test "$(native "$work/cold" 1 15 -0.25 0.0 0)" = 15
sed -i 's/source:Vertex/source:Other/' "$src"
printf '%s\n' "$work/wrong" >&3
exec 3>&-
cat <&4 > "$work/error"
exec 4<&-
code=0
wait "$pid" || code=$?
test "$code" = 1
grep -Fq 'record-binding source.position.x' "$work/error"
test ! -e "$work/wrong"
# A numeric record parameter can be copied, a borrowed array cannot.
echo 'record Place(x:-100..100 @Metre, y:-100..100 @Metre, z:-100..100 @Metre);' >> "$app"
cat > "$src" <<'EOF'
intent Edit(item:Position) -> -100..100 @Metre { uses []; ensures result==item.x; }
proc edit implements Edit {
    [item] var saved:Position=Position{item};
    [saved.x] return saved.x;
}
EOF
native "$seed" build "$app" edit --strict --separate -o "$work/formal"
test "$(native "$work/formal" -5 0 9)" = -5
sed -i 's/item:Position/item:Place/' "$src"
reject 'record-binding item.x'
echo 'record Sample(x[1]:0..1);' >> "$app"
cat > "$src" <<'EOF'
intent Edit(item:Sample) -> 0..1 { uses []; ensures result==item.x[0]; }
proc edit implements Edit {
    [item] var saved:Sample=Sample{item};
    [saved.x] return saved.x[0];
}
EOF
reject 'record-storage saved.x'
# Index eligibility is independent of the record width and the order
# in which the index and the aggregate appear in the dependency list.
echo 'record R(i:0..1,x:0..1);' >> "$app"
cat > "$src" <<'EOF'
intent Edit(item:R) -> 0..1 { uses []; ensures result==item.x; }
proc edit implements Edit {
    [] var buf[2]:R=0;
    [buf,item,item.i] buf[item.i]=R{item};
    [buf.x,item.i] return buf[item.i].x;
}
EOF
reject 'record-index item.i'
sed -i 's/buf,item,item.i/buf,item/' "$src"
reject 'record-index item.i'
sed -i 's/R(i:0..1,x:0..1)/R(i:0..1)/' "$app"
sed -i 's/\.x/\.i/g' "$src"
reject 'record-index item.i'
sed -i 's/    \[buf,item\] buf\[item.i\]/    [item.i] var pos:0..1=item.i; [buf,item,pos] buf[pos]/' "$src"
native "$seed" build "$app" edit --strict --separate -o "$work/index"
test "$(native "$work/index" 1)" = 1
echo 'AMD64 whole-record copies passed'
