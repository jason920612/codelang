#!/bin/sh
# Run from the repository root on Linux AMD64. The compiler does not
# use the shell utilities that prepare and compare these fixtures.
set -eu
seed=${1:-./clself}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=$work/p.clproj
reject() {
    expected=$1
    shift
    status=0
    native "$seed" build "$project" "$@" -o "$work/rejected" > "$work/out" 2> "$work/errors" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$expected" "$work/errors"; then
        cat "$work/errors" >&2
        echo "Expected $expected from $*" >&2
        exit 1
    fi
    test ! -s "$work/out"
    test ! -e "$work/rejected"
}
# Two chains of eight calls. Each link has a reachable 8191-node
# assertion tree plus a comparison, contract and executable return.
cat > "$work/p.clproj" <<'EOF'
project modules [
    Provider "a.cl" uses [] exports [step],
    Caller "b.cl" uses [Provider] exports [twice]
];
EOF
awk -v dir="$work" '
function zeros(n, h) {
    if (n==1) return "0"
    h=int(n/2)
    return "(" zeros(h) "+" zeros(n-h) ")"
}
BEGIN {
    tree=zeros(4096)
    for (i=0; i<16; i++) {
        dst=dir (i<8 ? "/a.cl" : "/b.cl")
        print "intent I" i "(x:0..100) -> 0..100 { uses [" (i%8 ? "I" (i-1) : "") "]; ensures result==x; }" > dst
        print "proc f" i " implements I" i " {" > dst
        print "    [] assert " tree "==0;" > dst
        print (i%8 ? "    [x,f" (i-1) "] return f" (i-1) "(x);" : "    [x] return x;") > dst
        print "}" > dst
    }
}'
# Force a nontrivial result slot in the provider and use its precondition.
cat >> "$work/a.cl" <<'EOF'
intent Step(x:0..100) -> 1..100 { uses [I7]; requires x<100; ensures result==x+1; }
fn step implements Step {
    let y [f7,x] = f7(x);
    return [y] = y+1;
}
EOF
cat >> "$work/b.cl" <<'EOF'
intent Twice(i:0..98) -> 2..100 { uses [Step,I15]; ensures result==i+2; }
proc twice implements Twice {
    [step,f15,i] return step(step(f15(i)));
}
EOF
reject 'limit expressions' twice
native "$seed" check "$project" --separate > "$work/report"
test "$(grep -c '^VERIFIED ' "$work/report")" = 18
for report in contracts effects modules; do
    native "$seed" "$report" "$project" --separate > "$work/$report.json"
done
for target in linux-amd64 windows-amd64; do
    printf '%s\n' "$work/$target-warm" | native "$seed" build "$project" twice --separate --module Caller \
        --incremental --target "$target" --require-contracts "$work/contracts.json" --require-effects "$work/effects.json" \
        --require-modules "$work/modules.json" -o "$work/$target" 2>"$work/stats"
    grep -q 'incremental verified=0 proof_hits=18' "$work/stats"
    grep -q 'native compiled=0 code_hits=18' "$work/stats"
    cmp "$work/$target" "$work/$target-warm"
done
test "$(native "$work/linux-amd64" 98)" = 100
# The selected entry may precede the final module. Its guard must survive.
native "$seed" build "$project" step --separate -o "$work/first"
test "$(native "$work/first" 99)" = 100
if native "$work/first" 100 > "$work/out" 2> "$work/errors"; then exit 1; fi
test ! -s "$work/out"
# Both modules must still be proved. No image may be published after
# an invalid assertion, even when the bad function is not reachable.
cp "$work/a.cl" "$work/a.clean"
cp "$work/b.cl" "$work/b.clean"
sed 's/==0;/==1;/' "$work/a.clean" > "$work/a.cl"
reject 'assertion' twice --separate
cp "$work/a.clean" "$work/a.cl"
sed 's/==0;/==1;/' "$work/b.clean" > "$work/b.cl"
reject 'assertion' step --separate
sed 's/i:0\.\.98/i:0..99/' "$work/b.clean" > "$work/b.cl"
reject 'precondition Step' twice --separate
sed 's/uses \[Step,I15\]/uses [I15]/' "$work/b.clean" > "$work/b.cl"
reject 'missing-dependency Step' twice --separate
sed 's/uses \[Step,I15\]/uses [Step,I15,I0]/' "$work/b.clean" > "$work/b.cl"
reject 'unused-dependency I0' twice --separate

# Typed writes across the boundary, followed by a local array and a call
# that must use the provider's original pre-state value.
sed '/^intent Forward/,$d' examples/updates.cl > "$work/a.cl"
sed -n '/^intent Forward/,$p' examples/updates.cl > "$work/b.cl"
printf '%s\n' 'project modules [A "a.cl" uses [] exports [replace], B "b.cl" uses [A] exports [localUpdate]];' > "$project"
native "$seed" build "$project" localUpdate --separate -o "$work/state"
test "$(native "$work/state" 2 3 9)" = 12
sed 's/\] data\[position\] = value;/] data[position] = value-value;/' "$work/a.cl" > "$work/wrong"
mv "$work/wrong" "$work/a.cl"
reject 'update-value' localUpdate --separate

# Strings containing braces cannot change token spans. Procedures and
# dataflow nodes may precede their intents, including a split proof.
cat > "$work/a.cl" <<'EOF'
fn braces implements Braces { return [x] = x=="{" ? "}" : x; }
intent Braces(x:string) -> string { uses []; ensures result==(x=="{" ? "}" : x); }
EOF
cp examples/square.cl "$work/b.cl"
printf '%s\n' 'project modules [A "a.cl" uses [] exports [braces], B "b.cl" uses [] exports [square]];' > "$project"
native "$seed" build "$project" braces --separate -o "$work/text"
test "$(native "$work/text" '{')" = '}'
native "$seed" build "$project" square --separate -o "$work/number"
test "$(native "$work/number" -9)" = 81
for report in contracts effects modules check; do
    native "$seed" "$report" "$project" > "$work/ordinary"
    native "$seed" "$report" "$project" --separate > "$work/by-module"
    cmp "$work/ordinary" "$work/by-module"
done
printf 'fn broken implements Braces {\n' >> "$work/b.cl"
reject 'unterminated-body' square --separate
cp examples/delivery.cl "$work/a.cl"
cp examples/square.cl "$work/b.cl"
printf '%s\n' 'project modules [A "a.cl" uses [] exports [delivery], B "b.cl" uses [] exports [square]];' > "$project"
native "$seed" build "$project" delivery --events --separate -o "$work/session"
printf 'start\nretry\nack\nack\n' | native "$work/session" 0 0 > "$work/actual"
printf '0\n0\n1\n1\n' | cmp - "$work/actual"
printf '%s\n' 'project modules [A "a.cl" uses [] exports [id]];' > "$project"
printf '%s\n' 'intent Id() -> 0..0 { uses []; ensures result==0; }' > "$work/a.cl"
reject 'a.cl:1: missing-implementation Id' id --separate
printf '%s\n' 'fn id implements Id { return [] = 0; }' > "$work/a.cl"
reject 'missing-intent' id --separate
echo 'AMD64 separate module compilation passed'
