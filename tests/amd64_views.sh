#!/bin/sh
# Dynamic views and the induction rule share the native checked call ABI.
set -eu
seed=$1
src=examples/dynamic_views.cl
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
reject() {
    code=$1
    shift
    status=0
    native "$seed" "$@" > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$code" "$work/err"; then
        cat "$work/err" >&2
        echo "expected $code from $*" >&2
        exit 1
    fi
    test ! -e "$work/rejected"
}
change() {
    sed "$2" "$src" > "$work/bad.cl"
    reject "$1" check "$work/bad.cl"
}
native "$seed" graph "$src" > "$work/graph.json"
native "$seed" source "$work/graph.json" > "$work/restored.cl"
native "$seed" graph "$work/restored.cl" > "$work/again.json"
cmp "$work/graph.json" "$work/again.json"
native "$seed" context "$src" reflect --links > "$work/links"
grep -Fq '"reads":[1,2],"writes":[],"targets":[2]' "$work/links"
native "$seed" build "$src" window --strict --proof-costs -o "$work/window" 2> "$work/costs"
grep -Fq 'function=reflect kind=fresh' "$work/costs"
test "$(native "$work/window" 0 2)" = 0
for n in 1 17 100000; do
    test "$(native "$work/window" "$n" "$((n+2))")" = 73
done
native "$seed" build "$work/graph.json" adjacent --strict -o "$work/adjacent"
test "$(native "$work/adjacent" 100000 200000)" = 42
change update-coverage 's/each < n/each < n-1/'
change update-coverage 's/each + 1/each + 2/'
change update-index 's/] data\[each\] =/] data[each+1] =/'
change update-value 's/updates data\[each\] = 100/updates data[each] = 99/'
change update-alias 's/data\[n,n\]/data[n-1,n]/'
change slice-range 's/data\[1,n\]/data[3,n]/'
change slice-length 's/reflect,data,n/reflect,data,n,size/; s/data\[1,n\]/data[1,size]/'
change read-only '/var done = reflect/i\    [data] seal data;'
change update-element 's/updates data\[each\] = 100 - data\[each\]/updates data[each] = data[0]/'
change update-index 's/updates dest\[n-1\]/updates dest[n]/'
change update-value 's/100 - data\[each\]/101 - data[each]/'
reject 'dynamic view requires a checked caller' build "$src" reflect -o "$work/rejected"

sed '/^intent Window/,$d' "$src" > "$work/provider.cl"
# Index units, distinct concrete witness cells and a repeated address.
sed 's/100000, data\[n\]/100000 @Slot, data[n @Slot]/; s/100000 {/100000 @Slot {/; s/var each: 0\.\.100000 =/var each: 0..100000 @Slot =/' \
    "$work/provider.cl" > "$work/unit.cl"
native "$seed" check "$work/unit.cl" > /dev/null
sed '/^    updates/i\    requires n>1 \&\& data[0]!=data[n-1];' "$work/provider.cl" > "$work/guard.cl"
native "$seed" check "$work/guard.cl" > /dev/null
sed 's/data\[0\]!=/data[n-1]!=/' "$work/guard.cl" > "$work/bad.cl"
reject empty-domain check "$work/bad.cl"

# A forward declaration must see the same update mode as a backward one.
cat > "$work/forward.cl" <<'EOF'
intent Outer(n:2..2, dest[2]:0..100) -> 0..100000 {
    uses [Reflect];
    updates dest[0] = 0;
    ensures result == n;
}
proc outer implements Outer {
    [n,dest,reflect] return reflect(n,dest[0,n]);
}
EOF
cat "$work/provider.cl" >> "$work/forward.cl"
reject update-context check "$work/forward.cl"
cat > "$work/consumer.cl" <<'EOF'
intent Twice(n: 2..2) -> 0..100 {
    uses [Reflect];
    ensures result == 94;
}
proc twice implements Twice {
    [] var d[4]: 0..100 = 0;
    [d] d[0] = 9;
    [d] d[1] = 20;
    [d] d[2] = 30;
    [d] d[3] = 8;
    [reflect,n,d] var done = reflect(n,d[1,n]);
    [d] assert d[0] == 9 && d[1] == 80 && d[3] == 8;
    [d] d[2] = 6;
    [d] assert d[1] == 80;
    [reflect,n,d] done = reflect(n,d[1,n]);
    [d] assert d[1] == 20;
    [d] return d[2];
}

intent Empty(n:0..0) -> 0..100 {
    uses [Reflect];
    ensures result==42;
}
proc empty implements Empty {
    [] var d[1]:0..100=0;
    [d] d[0] = 42;
    [d,n,reflect] var done = reflect(n,d[1,n]);
    [d] return d[0];
}
EOF
cat > "$work/p.clproj" <<'EOF'
project modules [
    Provider "provider.cl" uses [] exports [reflect],
    Consumer "consumer.cl" uses [Provider] exports [twice,empty]
];
EOF
p=$work/p.clproj
native "$seed" build "$p" empty --separate -o "$work/empty"
test "$(native "$work/empty" 0)" = 42
for target in linux-amd64 windows-amd64; do
    out="$work/$target"
    printf '%s\n' "$out.warm" | native "$seed" build "$p" twice --separate --target "$target" \
        --incremental -o "$out" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
    cmp "$out" "$out.warm"
    grep -Fq 'native compiled=0' "$work/log"
done
test "$(native "$work/linux-amd64" 2)" = 94

# Import the formula after the original syntax and slots have been retired.
awk 'BEGIN {for (i=1;i<=1024;i++) {
    print "intent Unused" i "() -> 0..0 { uses []; ensures result==0; }"
    print "fn unused" i " implements Unused" i " { return [] = 0; }"
}}' > "$work/pad.cl"
sed '/^    Provider /a\    Fill "pad.cl" uses [] exports [unused1],
' "$p" > "$work/large.clproj"
mkfifo "$work/request" "$work/session"
native "$seed" build "$work/large.clproj" twice --separate --incremental -o "$work/large" \
    < "$work/request" 2> "$work/session" &
pid=$!
exec 3> "$work/request" 4< "$work/session"
while IFS= read -r line <&4; do
    case "$line" in
        incremental*) break ;;
        native*|verify*) ;;
        *) echo "$line" >&2; exit 1 ;;
    esac
done
test "$(native "$work/large" 2)" = 94
# Change both declaration and implementation to the identity function.
# The cached consumer must lose its proof before any image is published.
sed 's/100 - data\[each\]/data[each]/' "$work/provider.cl" > "$work/changed"
mv "$work/changed" "$work/provider.cl"
printf '%s\n' "$work/rejected" >&3
exec 3>&-
cat <&4 > "$work/errors"
exec 4<&-
status=0
wait "$pid" || status=$?
test "$status" = 1
grep -Fq 'assertion' "$work/errors"
test ! -e "$work/rejected"
reject assertion build "$work/large.clproj" twice --separate -o "$work/rejected"
echo 'AMD64 dynamic views and whole-slice updates passed'
