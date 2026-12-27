#!/bin/sh
# The optional second argument builds a separate C provider and C caller.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=examples/foreign.clproj
app="$work/foreign.clproj"
source="$work/foreign.cl"
cp examples/foreign.cl "$project" "$work/"
native "$seed" events "$project" --separate > "$work/lock"
native "$seed" events "$project" | cmp "$work/lock" -
grep -Fq '"source":"foreign","abi":2,"symbol":"readWeights","trust":"host"' "$work/lock"
native "$seed" contracts "$project" --separate > "$work/interface"
grep -Fq '"provider":{"symbol":"readWeights","abi":2,"parameter":"weights"}' "$work/interface"
sed -n '/^intent MachineProviderContract/,/^}/p; /^fn mProviderContract /,/^}/p' compiler/machine/emit.cl > "$work/provider.cl"
native "$seed" check "$work/provider.cl" --strict > "$work/verified"
sed '/^fn mProviderContract /,/^}/s/:2,/:3,/' "$work/provider.cl" > "$work/bad.cl"
if native "$seed" check "$work/bad.cl" --strict > "$work/out" 2> "$work/err"; then exit 1; fi
grep -Eq '(postcondition|proof-required) MachineProviderContract' "$work/err"
native "$seed" context "$project" --links > "$work/graph"
grep -Fq '"foreign":{"handler":"weightedPoint","symbol":"readWeights","reads":[1,2],"writes":[3]}' "$work/graph"
for target in linux-amd64 windows-amd64; do
    program="$work/$target"
    printf '%s\n' "$program.warm" | native "$seed" build "$project" weightedPoint \
        --library --target "$target" --separate --incremental --require-contracts "$work/interface" \
        --require-events "$work/lock" -o "$program" 2>"$work/log"
    grep -Fq 'verified=0 proof_hits=1' "$work/log"
    grep -Fq 'native compiled=0 code_hits=1' "$work/log"
    cmp "$program" "$program.warm"
done
native "$seed" build "$project" weightedPoint --library --symbols -o "$work/normal.so"
awk 'BEGIN { for (i=1;i<=1024;i++) {
    print "intent Unused" i "() -> 0..0 { uses []; ensures result==0; }"
    print "fn unused" i " implements Unused" i " { return [] = 0; }"
} }' > "$work/unused.cl"
sed 's/exports \[weightedPoint\]\]/exports [weightedPoint], More "unused.cl" uses [] exports [unused1]]/' "$project" > "$app"
native "$seed" build "$app" weightedPoint --library --separate --require-events "$work/lock" -o "$work/rolling.so"
if [ "$#" -gt 1 ]; then
    "$2" -std=c11 -O2 -Wall -Wextra -Werror tests/amd64_foreign.c -ldl -o "$work/host"
    "$2" -std=c11 -O2 -Wall -Wextra -Werror -fPIC -shared tests/amd64_provider.c -o "$work/provider.so"
    for lib in linux-amd64 normal.so rolling.so; do
        native "$work/host" "$work/provider.so" "$work/$lib"
    done
fi
reject() {
    want=$1
    shift
    status=0
    native "$seed" "$@" > "$work/out" 2> "$work/log" || status=$?
    test "$status" = 1 && test ! -e "$work/bad" && test ! -s "$work/out" || exit 1
    grep -Fq "$want" "$work/log" || { cat "$work/log" >&2; exit 1; }
}
reject 'foreign event requires --library' build "$project" weightedPoint --strict -o "$work/bad"
sed 's/readWeights/otherProvider/' "$project" > "$app"
reject event-mismatch build "$app" weightedPoint --library --require-events "$work/lock" -o "$work/bad"
reject contract-mismatch build "$app" weightedPoint --library --require-contracts "$work/interface" -o "$work/bad"
sed 's/(weights)/(weights,status)/' "$project" > "$app"
reject event-import check "$app" --strict
sed 's/(weights)/(missing)/' "$project" > "$app"
reject event-parameter events "$app" --separate
cp "$project" "$app"
sed 's/requires p.x<=p.y/requires p.x<=p.y \&\& weights[1]==1.0/' examples/foreign.cl > "$source"
reject event-input-invariant check "$app" --strict
sed 's/requires p.x<=p.y;/requires p.x<=p.y; updates weights[0]=0.0;/' examples/foreign.cl > "$source"
reject event-import events "$app"
sed 's/invariant \[p.x,p.y\]/invariant []/' "$project" > "$app"
for args in 'label:string,weights:0..1' 'n:0..50,other[n]:0..1,weights:0..1' 'n:0..50,weights[n]:0..1'; do
    cat > "$source" <<EOF
intent WeightedPoint($args) -> 0..0 { uses []; ensures result==0; }
fn weightedPoint implements WeightedPoint { return [] = 0; }
EOF
    reject event-import check "$app" --strict
    reject event-import events "$app" --separate
done
cat > "$source" <<'EOF'
intent WeightedPoint(weights:0..1) -> string { uses []; ensures result=="text"; }
fn weightedPoint implements WeightedPoint { return [] = "text"; }
EOF
reject event-import events "$app" --separate
echo 'AMD64 named provider, event and contract locks, graph and unsupported signatures passed'
