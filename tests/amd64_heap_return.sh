#!/bin/sh
# Named outputs transfer a fresh allocation to exactly one caller.
set -eu
seed=$1
src=examples/heap_return.cl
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
grep -Fq '"output":["heap","data"]' "$work/tree.json"
native "$seed" source "$work/tree.json" > "$work/restored.cl"
native "$seed" graph "$work/restored.cl" > "$work/again.json"
cmp "$work/tree.json" "$work/again.json"
native "$seed" context "$src" take --links > "$work/links"
grep -Fq '"output":{"binding":3,"name":"data","ownership":"return","access":"readwrite","destination":4}' "$work/links"
native "$seed" context "$src" create --links > "$work/links"
grep -Fq '"depends":["data"],"reads":[3],"writes":[4]' "$work/links"
sed '/^intent Take/,$d' "$src" > "$work/create.cl"
sed -n '/^intent Take/,/^\/\/ A pre-reserved/p' "$src" > "$work/take.cl"
cat > "$work/module.clproj" <<'EOF'
project modules [
    Provider "create.cl" uses [] exports [create],
    Client "take.cl" uses [Provider] exports [take]
];
EOF
for target in linux-amd64 windows-amd64; do
    out="$work/$target"
    printf '%s\n' "$out.warm" | native "$seed" build "$work/module.clproj" take --target "$target" \
        --strict --separate --incremental -o "$out" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
    grep -Fq 'native compiled=0' "$work/log"
    cmp "$out" "$out.warm"
done
test "$(ulimit -v 12000; native "$work/linux-amd64" 1048576 93)" = 93
# The provider itself can be the command. Its output takes no argv cells.
printf '%s\n' "$work/reused" | native "$seed" build "$work/module.clproj" create --module Provider \
    --strict --separate --incremental -o "$work/direct" 2> "$work/direct.log" || { cat "$work/direct.log" >&2; exit 1; }
grep -Fq 'native compiled=0' "$work/direct.log"
cmp "$work/direct" "$work/reused"
test "$(native "$work/reused" 4 73)" = '4 0 0 0 73'
native "$seed" build "$work/tree.json" tryTake --strict -o "$work/tryTake"
test "$(ulimit -v 12000; native "$work/tryTake" 1048576 1048576 83)" = 83
# Use a distinct failure result so the protected arm cannot mask failure.
sed '/^intent TryTake/,$ {
    s/-> 0\.\.100/-> -1..100/
    s/ensures result==item;/allows result==item || result== -1;/
    s/\[item\] return item;/[] return -1;/
}' "$src" > "$work/try.cl"
native "$seed" build "$work/try.cl" tryTake -o "$work/guard"
test "$(ulimit -v 12000; native "$work/guard" 1048576 1048576 83)" = 83
test "$(ulimit -v 7000; native "$work/guard" 1 1048576 83)" = -1
test "$(native "$work/guard" 2 1 83)" = -1
sed -e 's/intent Create(/intent Create<i64>(/' -e 's/intent Take(/intent Take<i64>(/' \
    -e 's/0\.\.100/-20.0..100.0/g' -e 's/data\[0\]==0;/data[0]==0.0;/' \
    -e '/^\/\/ A pre-reserved/,$d' "$src" > "$work/real.cl"
native "$seed" build "$work/real.cl" take --strict -o "$work/float"
test "$(native "$work/float" 1025 -8.75)" = -8.75
# A second local mapping must be freed on both return paths.
sed '/^proc create implements Create {/a\
    [n] var temp[heap n]:0..100=0;
    /return data;/i\
    [item] if (item==0) { [data] return data; }
' "$work/create.cl" > "$work/repeat.cl"
cat >> "$work/repeat.cl" <<'EOF'
intent Repeat(n:1..1048576, item:0..100) -> 0..100 {
    uses [Create];
    ensures result==item;
}
proc repeat implements Repeat {
    [] var i:0..100=0;
    [i] while (i<100)
        invariant [i] i<=100;
        decreases [i] 100-i;
    {
        [create,n,item] var owned[heap n]:0..100=create(n,item);
        [owned,n,item] assert owned[n-1]==item;
        [i] i=i+1;
    }
    [create,n,item] var saved[heap n]:0..100=create(n,item);
    [saved,n] return saved[n-1];
}
EOF
native "$seed" build "$work/repeat.cl" repeat --strict -o "$work/repeat"
for value in 0 92; do
    test "$(ulimit -v 12000; native "$work/repeat" 524288 "$value")" = "$value"
done
# Empty and full views use the same return convention.
sed -n '/^intent Fill/,$p' examples/heap_builder.cl | sed 's/-> 0\.\.0 {/-> heap data {/;s/ensures result==0;/ensures result==n;/;s/^    \[\] return 0;/    [data] return data;/' > "$work/whole.cl"
native "$seed" build "$work/whole.cl" last --strict -o "$work/whole"
test "$(native "$work/whole" 0)" = 0
test "$(native "$work/whole" 1048576)" = 100
reject 'missing-dependency data' 's/\[data\] return data;/[] return data;/'
reject 'heap-return data' 's/\[data\] return data;/[n] return n;/'
reject 'heap-return data' '/return data;/i\    [n] if (n==1) { [n] return n; }'
reject 'heap-return data' 's/item:0\.\.100, data\[n\]/item:0..100, old[n]:0..100, data[n]/;s/\[data\] return data;/[old] return old;/'
reject 'heap-result other' 's/heap data {/heap other {/'
reject 'heap-result data' 's/data\[n\]:0\.\.100/data[n]:1..100/'
reject 'heap-result data' 's/data\[n\]:0\.\.100/data[1]:0..100/'
reject 'heap-result Create' '/updates data/d'
reject 'heap-context create' '/var moved/i\    [create,n,item,data] var status=create(n,item,data[0,n]);'
reject 'arity create' 's/data\[heap n\]:0\.\.100=create/data=create/'
reject 'released data' '/var moved/a\    [data] release data;'
reject 'released moved' '/release moved/a\    [moved] release moved;'
reject 'resource data' '/return data;/i\    [data] release data;'
reject 'proof-required Create' 's/result==n;/result==n-1;/'
reject 'update-value data' 's/updates data\[n-1\]=item/updates data[n-1]=100/'
src="$work/create.cl"
reject 'empty-domain Create' '/updates data/i\    requires data[0]==1;'
# An ordinary borrowed view has no zero-entry guarantee.
reject 'assertion proof required' 's/-> heap data/-> 0..0/;s/result==n;/result==0;/;s/\[data\] return data;/[] return 0;/'
echo 'AMD64 named heap returns passed'
