#!/bin/sh
# Check both executable layouts in one compiler process per target.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
addr() { sh tools/claddr.sh "$@"; }
reject() {
    wanted=$1
    shift
    code=0
    addr "$@" > "$work/out" 2> "$work/err" || code=$?
    test "$code" = 1 && grep -qF "$wanted" "$work/err" && test ! -s "$work/out" || exit 1
}
app="$work/app.clproj"
cat > "$app" <<'EOF'
project modules [
    Geo "distance.cl" uses [] exports [distance],
    Scene "scene.cl" uses [Geo] exports [draw]
];
EOF
cat > "$work/scene.cl" <<'EOF'
intent Draw(x:0..20) -> 0..400 {
    uses [Distance];
    ensures result==x*x;
}
proc draw implements Draw {
    [distance,x] return distance(x);
}
EOF
source_for() {
    cat > "$work/distance.cl" <<EOF
intent Distance(x:0..20) -> 0..400 { uses []; ensures result==x*x; }
fn distance implements Distance {
$1
}
EOF
}
mkfifo "$work/in" "$work/log"
round() {
    dest=$work/$target-$1
    if [ "$1" != first ]; then printf '%s\n' "$dest" >&3; fi
    counts=
    proof=
    while IFS= read -r line <&4; do
        case "$line" in
            native*) counts=$line ;;
            incremental*) proof=$line; break ;;
            verify*) ;;
            *) echo "$line" >&2; exit 1 ;;
        esac
    done
    test "$counts" = 'native compiled=2 code_hits=0'
    if [ "$1" = same ] || [ "$1" = lines ]; then
        echo "$proof" | grep -Fq 'verified=0 proof_hits=2'
    fi
    native "$seed" build "$app" draw --strict --separate --symbols --target "$target" -o "$dest.cold"
    cmp "$dest" "$dest.cold"
    native "$seed" build "$app" draw --strict --separate --target "$target" -o "$dest.plain"
    head -c "$(wc -c < "$dest.plain")" "$dest" | cmp "$dest.plain" -
    reject 'no CLMAP001' "$dest.plain"
    addr "$dest" > "$dest.map"
    grep -Eq "Geo.distance[[:space:]].*/distance.cl[[:space:]]$2$" "$dest.map"
    grep -Eq 'Scene.draw[[:space:]].*/scene.cl[[:space:]]6$' "$dest.map"
    leaf=$(awk '$3=="Geo.distance" {v=$1} END{print v}' "$dest.map")
    caller=$(awk '$3=="Scene.draw" {v=$1} END{print v}' "$dest.map")
    base=5368709120
    id=$(addr --id "$dest")
    addr --stack --base 0x140000000 --expect "$id" "$dest" "$((base+leaf))" "$((base+caller+1))" > "$dest.trace"
    test "$(awk '{print $3}' "$dest.trace" | paste -sd, -)" = Geo.distance,Scene.draw
    printf '%s\n' "$caller" "$leaf" "$leaf" | addr --samples "$dest" | grep -Eq '^2[[:space:]]Geo.distance$'
    test "$(addr "$dest" 0)" = '<unmapped>'
    if [ "$target" = linux-amd64 ]; then test "$(native "$dest" 9)" = 81; fi
}
for target in linux-amd64 windows-amd64; do
    source_for '    return [x] = x*x;'
    native "$seed" build "$app" draw --strict --separate --symbols --target "$target" --incremental \
        -o "$work/$target-first" < "$work/in" 2> "$work/log" &
    pid=$!
    exec 3> "$work/in" 4< "$work/log"
    round first 3
    original=$dest
    first_id=$id
    first_caller=$caller
    round same 3
    cmp "$original" "$dest"
    # Only source lines move, so the executable prefix must be identical.
    source_for '
    return [x] = x*x;'
    round lines 4
    cmp "$original.plain" "$dest.plain"
    reject 'image ID mismatch' --expect "$first_id" "$dest" "$leaf"
    source_for '    let squared [x] = x*x;
    return [squared] = squared+0;'
    round moved 4
    test "$caller" -gt "$first_caller"
    reject 'image ID mismatch' --expect "$first_id" "$dest" "$caller"
    exec 3>&- 4<&-
    wait "$pid"
done
code=0
native "$seed" check "$app" --symbols > "$work/out" 2>&1 || code=$?
test "$code" = 2
code=0
native "$seed" build "$app" draw --symbols --symbols -o "$work/reject" > "$work/out" 2>&1 || code=$?
test "$code" = 2 && test ! -e "$work/reject"
# A legal function named unmapped must not absorb runtime samples.
cat > "$work/name.cl" <<'EOF'
intent Name(x:0..9) -> 0..9 { uses []; ensures result==x; }
fn unmapped implements Name { return [x] = x; }
EOF
native "$seed" build "$work/name.cl" unmapped --strict --symbols -o "$work/named"
entry=$(addr "$work/named" | awk 'NR==1 {print $1}')
printf '0\n%s\n' "$entry" | addr --samples "$work/named" > "$work/names"
grep -Eq '^1[[:space:]]<unmapped>$' "$work/names"
grep -Eq '^1[[:space:]]unmapped$' "$work/names"
echo 'AMD64 embedded line, stack, sample and incremental map checks passed'
