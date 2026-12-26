#!/bin/sh
# A heap builder fills its final destination without allocating a second owner.
set -eu
seed=$1
src=examples/heap_builder.cl
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
reject() {
    sed "$2" "$src" > "$work/bad.cl"
    code=0
    native "$seed" check "$work/bad.cl" > "$work/out" 2> "$work/error" || code=$?
    if [ "$code" != 1 ] || ! grep -Fq "$1" "$work/error"; then
        echo "expected $1" >&2
        cat "$work/error" >&2
        exit 1
    fi
}
native "$seed" graph "$src" > "$work/tree.json"
native "$seed" source "$work/tree.json" > "$work/restored.cl"
native "$seed" graph "$work/restored.cl" > "$work/again.json"
cmp "$work/tree.json" "$work/again.json"
native "$seed" context "$src" make --links > "$work/links"
grep -Fq '"depends":["n","item","seed"],"reads":[1,2],"writes":[4]' "$work/links"
grep -Fq '"output":{"binding":3,"name":"data","access":"readwrite","destination":4}' "$work/links"
grep -Fq '"length":1,"defines":4' "$work/links"
sed '/^intent Make/,$d' "$src" > "$work/seed.cl"
sed -n '/^intent Make/,/^\/\/ Whole-view/p' "$src" > "$work/caller.cl"
cat > "$work/module.clproj" <<'EOF'
project modules [
    Provider "seed.cl" uses [] exports [seed],
    Client "caller.cl" uses [Provider] exports [make]
];
EOF
cat "$work/caller.cl" "$work/seed.cl" > "$work/forward.cl"
native "$seed" check "$work/forward.cl" --strict
for target in linux-amd64 windows-amd64; do
    out="$work/$target"
    printf '%s\n' "$out.warm" | native "$seed" build "$work/module.clproj" make --target "$target" \
        --strict --separate --incremental -o "$out" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
    grep -Fq 'native compiled=0' "$work/log"
    cmp "$out" "$out.warm"
done
test "$(ulimit -v 12000; native "$work/linux-amd64" 1048576 93)" = 93
test "$(ulimit -v 7000; native "$work/linux-amd64" 1048576 93)" = 93
native "$seed" build "$work/tree.json" last --strict -o "$work/last"
test "$(native "$work/last" 0)" = 0
test "$(native "$work/last" 1048576)" = 100
reject 'missing-dependency seed' 's/n,item,seed\]/n,item]/'
reject 'missing-dependency Seed' 's/uses \[Seed\]/uses []/'
reject 'unknown-function absent' 's/=seed(n,item)/=absent(n,item)/'
reject 'heap-builder seed' 's/=seed(n,item)/=seed(n)/'
reject 'heap-builder seed' 's/=seed(n,item)/=seed(n,item,n)/'
reject 'heap-builder seed' 's/data\[n\]:0\.\.100) -> 0\.\.0/data[n]:0..100) -> 0..1/'
reject 'arity seed' '/if (reserve(n))/i\    [seed,n,item] var status=seed(n,item);'
reject 'array-range data' 's/var data\[heap n\]:0\.\.100=seed/var data[heap n]:0..101=seed/'
reject 'unit-mismatch Items' 's/0\.\.100=seed/0..100 @Items=seed/'
reject 'index-unit seed' 's/var data\[heap n\]:0\.\.100=seed/var data[heap n @I]:0..100=seed/'
reject 'slice-length seed' 's/=seed(n,item)/=seed(n+0,item)/'
reject 'precondition Seed' '/updates data\[n-1\]=item/i\    requires item>0;'
reject 'precondition Seed' '/updates data\[n-1\]=item/i\    requires data[0]!=0;'
reject 'assertion' 's/\[data\] assert data\[0\]==0/[data,item] assert data[0]==item/'
reject 'proof-required Make' 's/ensures result==item;/ensures result==0;/'
cat > "$work/float.cl" <<'EOF'
intent Stamp<i64>(n:1..1048576, item:-10.0..10.0, data[n]:-10.0..10.0) -> 0..0 {
    uses [];
    updates data[n-1]=item;
    ensures result==0;
}
proc stamp implements Stamp {
    [data,n,item] data[n-1]=item;
    [] return 0;
}

intent Mark<i64>(n:1..1048576, item:-10.0..10.0) -> -10.0..10.0 {
    uses [Stamp];
    ensures result==item;
}
proc mark implements Mark {
    [reserve,n] if (reserve(n)) {
        [n,item,stamp] var data[heap n]:-10.0..10.0=stamp(n,item);
        [n] if (n>1) { [data] assert data[0]==0.0; }
        [data,n] var next[move n]:-10.0..10.0=data;
        [next,n] return next[n-1];
    }
    [item] return item;
}
EOF
native "$seed" build "$work/float.cl" mark --strict -o "$work/float"
test "$(native "$work/float" 1025 -8.75)" = -8.75
cat > "$work/repeat.cl" <<'EOF'
intent Paint(n:1..1048576, data[n]:0..100) -> 0..0 {
    uses [];
    requires data[n-1]==0;
    updates data[n-1]=72;
    ensures result==0;
}
proc paint implements Paint {
    [data,n] data[n-1]=72;
    [] return 0;
}
intent Read(n:1..1048576, data[n]:0..100) -> 0..100 {
    uses [];
    ensures result==data[n-1];
}
proc read implements Read {
    [data,n] return data[n-1];
}
intent Repeat(n:1..1048576, times:0..100) -> 0..100 {
    uses [Paint,Read];
    ensures result==times;
}
proc repeat implements Repeat {
    [] var i:0..100=0;
    [i,times] while (i<times)
        invariant [i,times] i<=times;
        decreases [times,i] times-i;
    {
        [paint,n] var data[heap n]:0..100=paint(n);
        [read,n,data] var actual=read(n,data[0,n]);
        [actual] assert actual==72;
        [i] i=i+1;
    }
    [i] return i;
}
EOF
native "$seed" build "$work/repeat.cl" repeat --strict -o "$work/repeat"
test "$(ulimit -v 12000; native "$work/repeat" 1048576 100)" = 100
echo 'AMD64 checked heap builders passed'
