#!/bin/sh
# Run from the repository root. Supply an AMD64 Linux clself seed.
set -eu
seed=${1:-./clself}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
native() { PATH= "$@"; }
# n zero leaves and n-1 additions. Each function has another five
# nodes from the postcondition, x and the final addition.
awk '
function zeros(n, h) {
    if (n==1) return "0"
    h=int(n/2)
    return "(" zeros(h) "+" zeros(n-h) ")"
}
BEGIN {
    tree=zeros(4094)
    for (i=0; i<16; i++) {
        extra=i==15 ? "a:0..10,b:0..10,c:0..10,d:0..10,e:0..10,f:0..10,g:0..10," : ""
        print "intent I" i "(" extra "x:0..20) -> 0..20 { uses []; ensures result == x; }"
        print "fn f" i " implements I" i " { return [x] = x+" (i==15 ? zeros(4085) : tree) "; }"
    }
}' > "$work/base"
# 15*8192 + 8174 + 17 = 131071. The final eighth argument
# occupies child[1048575], the very last cell.
cat "$work/base" - > "$work/top.cl" <<'EOF'
intent Last(x:0..10) -> 0..20 { uses [I15]; ensures result == x+x; }
fn last implements Last { return [x,f15] = f15(0,1,2,3,4,5,6,x - -x); }
EOF
native "$seed" graph "$work/top.cl" --strict > "$work/top.json"
native "$seed" graph "$work/top.json" --strict > "$work/rebuilt.json"
cmp "$work/top.json" "$work/rebuilt.json"
printf '%s\n' "$work/warm" | native "$seed" build "$work/top.cl" last --strict --incremental -o "$work/cold" 2>"$work/stats"
grep -q 'incremental verified=0 proof_hits=17' "$work/stats"
cmp "$work/cold" "$work/warm"
test "$(native "$work/warm" 7)" = 14
native "$seed" build "$work/top.json" last --strict -o "$work/fromGraph"
cmp "$work/cold" "$work/fromGraph"
# Negating the first zero adds exactly one node.
sed 's/f15(0,/f15(-(0),/' "$work/top.cl" > "$work/extra.cl"
sed 's/\["call","f15",0/["call","f15",["-",0]/' "$work/top.json" > "$work/extra.json"
for src in "$work/extra.cl" "$work/extra.json"; do
    status=0
    native "$seed" build "$src" last --strict -o "$work/rejected" 2>"$work/error" || status=$?
    test "$status" = 1
    grep -q 'limit expressions' "$work/error"
    test ! -e "$work/rejected"
done
# Force the array precondition, updates and branch choices into the
# high half of the table. Wrong results must still fail verification.
sed -n '1,30p' "$work/base" > "$work/state.cl"
cat examples/delivery.cl >> "$work/state.cl"
native "$seed" build "$work/state.cl" delivery --events -o "$work/state"
printf 'start\nretry\nack\nack\n' | native "$work/state" 0 0 > "$work/actual"
printf '0\n0\n1\n1\n' | cmp - "$work/actual"
sed 's/\[count,waiting\] count = count+waiting;/[count] count = count;/' "$work/state.cl" > "$work/wrong.cl"
status=0
native "$seed" build "$work/wrong.cl" delivery --events -o "$work/rejected" 2>"$work/error" || status=$?
test "$status" = 1
grep -Fq 'update-value completed' "$work/error"
test ! -e "$work/rejected"
# Occurrences in one procedure consume distinct literal positions,
# even when all 65536 share a single interned spelling.
awk 'BEGIN {
    print "unverified proc sink(a,b,c,d,e,f,g,h) uses [] { [] return 0; }"
    print "unverified proc pad() uses [sink] {"
    for (i=0; i<8192; i++) print "[sink] sink(\"x\",\"x\",\"x\",\"x\",\"x\",\"x\",\"x\",\"x\");"
    print "[] return 0; }"
}' > "$work/literals.cl"
native "$seed" check "$work/literals.cl" > /dev/null
echo 'AMD64 expression capacity passed'
