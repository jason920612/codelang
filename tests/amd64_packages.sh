#!/bin/sh
# Both projects share the checked-in Base and Width sources.
set -eu
seed=$1
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
reject() {
    expected=$1
    shift
    code=0
    native "$seed" "$@" > "$d/out" 2> "$d/err" || code=$?
    if [ "$code" != 1 ] || ! grep -qF "$expected" "$d/err"; then cat "$d/err" >&2; exit 1; fi
    test ! -s "$d/out" && test ! -e "$d/rejected"
}
src=examples/packages
cp -R "$src"/* "$d"
app="$d/app.clproj"
lock="$d/packages.lock.json"
for opt in '' --separate; do
    native "$seed" modules "$app" $opt > "$d/compare"
    cmp "$lock" "$d/compare"
    native "$seed" build "$d/reader.clproj" width --strict $opt -o "$d/reader$opt"
    test "$(native "$d/reader$opt" 7)" = 15
done
native "$seed" build "$src/app.clproj" extent --separate --strict -o "$d/original"
native "$seed" build "$app" extent --separate --strict -o "$d/offline"
cmp "$d/original" "$d/offline"
test "$(native "$d/offline" 7)" = 31

# The same project digest binds the manifest before using an external lock.
reject 'module-requires-full-project' check "$app" --module Width
sed '/^modules/d' "$src/app.clproj" > "$app"
reject 'package-lock-required' build "$app" extent -o "$d/rejected"
native "$seed" preview-modules "$app" --module Width > "$d/width.lock"
native "$seed" check "$app" --module Width --require-modules "$d/width.lock" >/dev/null
reject 'package-manifest-mismatch' check "$app" --require-modules "$lock"
cp "$src/app.clproj" "$app"
sed '1s/Base "1\.0"/Base "2.0"/' "$src/pkg/height.cl" > "$d/pkg/height.cl"
reject 'package-conflict Base@"1.0" <- Width <- App vs Base@"2.0" <- Height <- App' preview-modules "$app" --separate
sed '1s/Base /Width /' "$src/pkg/height.cl" > "$d/pkg/height.cl"
reject 'package-edge Base' check "$app"
sed '1s/Height /Depth /' "$src/pkg/height.cl" > "$d/pkg/height.cl"
reject 'package-name Height' check "$app"
sed '1s/1\.2//' "$src/pkg/height.cl" > "$d/pkg/height.cl"
reject 'package-version' check "$app"
cp "$src/pkg/height.cl" "$d/pkg/"
sed 's/^fn twice/unverified fn twice/' "$src/pkg/base.cl" > "$d/pkg/base.cl"
reject 'unverified-forbidden' preview-modules "$app" --separate
cp "$src/pkg/base.cl" "$d/pkg/"
# A compatible update changes the interface and the direct callers' proofs.
mkfifo "$d/in" "$d/log"
native "$seed" build "$app" extent --strict --separate --incremental -o "$d/first" < "$d/in" 2> "$d/log" &
pid=$!
exec 3>"$d/in" 4<"$d/log"
stats() {
    while IFS= read -r line <&4; do
        case "$line" in
            incremental*) echo "$line" | grep -qF "$1" || { echo "$line" >&2; exit 1; }; return ;;
            verify*|native*) ;;
            *) echo "$line" >&2; exit 1 ;;
        esac
    done
    exit 1
}
stats 'verified=4 proof_hits=0'
printf '%s\n' "$d/warm" >&3
stats 'verified=0 proof_hits=4'
cmp "$d/first" "$d/warm"
sed -i '1s/1\.0/2.0/;s/0\.\.200/0..201/;s/return \[x\] = x\*2;/return [x] = x+x;/' "$d/pkg/base.cl"
sed -i '1s/1\.0/2.0/' "$d/pkg/width.cl" "$d/pkg/height.cl"
reject 'package-mismatch Base' build "$app" extent --separate -o "$d/rejected"
native "$seed" preview-modules "$app" --separate > "$d/proposed"
grep -Fq '"version":"2.0"' "$d/proposed"
grep -Fq '"output":[0,201]' "$d/proposed"
cp "$d/proposed" "$lock"
printf '%s\n' "$d/upgraded" >&3
stats 'verified=3 proof_hits=1'
test "$(native "$d/upgraded" 7)" = 31
# A comment leaves all proof and code keys reusable, but invalidates the pin.
printf '// changed\n' >> "$d/pkg/base.cl"
printf '%s\n' "$d/rejected" >&3
exec 3>&-
cat <&4 > "$d/err"
exec 4<&-
code=0
wait "$pid" || code=$?
test "$code" = 1 && grep -qF 'package-mismatch Base' "$d/err" && test ! -e "$d/rejected" || exit 1
sed -i 's/0\.\.100/0..90/' "$d/pkg/base.cl"
reject 'argument-range twice' preview-modules "$app" --separate

# Repeated templates are read once, but instances bind distinct public types.
sed 's/project modules/project packages/' examples/slots_demo.clproj > "$d/slots_demo.clproj"
{ echo 'package Vertices "1" uses [];'; cat examples/slots.cl; } > "$d/slots.cl"
{ echo 'package Model "1" uses [Vertices "1", Materials "1"];'; cat examples/slots_demo.cl; } > "$d/slots_demo.cl"
native "$seed" preview-modules "$d/slots_demo.clproj" --separate > "$d/slots.lock"
grep -Fq '"type":"Vertex"' "$d/slots.lock"
grep -Fq '"type":"Material"' "$d/slots.lock"
grep -Fq '"record","Vertex","(","id",":","0","..","65535","@","Vertex",")"' "$d/slots.lock"
native "$seed" check "$d/slots_demo.clproj" --strict --require-modules "$d/slots.lock" >/dev/null
# Retire an entire window of private definitions, then read the saved rows.
awk 'BEGIN {
    print "package Padding \"1\" uses [];"
    for (i=1;i<=1024;i++) {
        print "intent Pad" i "() -> 0..0 { uses []; ensures result==0; }"
        print "fn pad" i " implements Pad" i " { return [] = 0; }"
    }
}' > "$d/pad.cl"
cp "$src/pkg/base.cl" "$d/pkg/base.cl"
cat > "$d/rolling.clproj" <<'EOF'
project packages [
    Padding "pad.cl" uses [] exports [pad1024],
    Base "pkg/base.cl" uses [] exports [twice]
];
modules "rolling.lock.json";
EOF
native "$seed" preview-modules "$d/rolling.clproj" --separate > "$d/rolling.lock.json"
grep -qF '"contract":{"fn":"pad1024"' "$d/rolling.lock.json"
grep -qF '"effects":{"name":"twice"' "$d/rolling.lock.json"
native "$seed" build "$d/rolling.clproj" twice --separate -o "$d/rolling"
test "$(native "$d/rolling" 8)" = 16
echo 'AMD64 offline package, conflict, typed interface and incremental checks passed'
