#!/bin/sh
# Initial allocation and every growth can fail independently.
# The failure arms must still see the previous owner, length and data.
set -eu
seed=$1
src=examples/heap_reserve.cl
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
grep -Fq '["call","reserve","scene","m"]' "$work/tree.json"
native "$seed" source "$work/tree.json" > "$work/restored.cl"
native "$seed" graph "$work/restored.cl" > "$work/again.json"
cmp "$work/tree.json" "$work/again.json"
native "$seed" context "$src" append --links > "$work/links"
grep -Fq '"depends":["reserve","scene","m"],"reads":[5,2]' "$work/links"
grep -Fq '"callee":"reserve","builtin":true' "$work/links"
for target in linux-amd64 windows-amd64; do
    out="$work/$target"
    printf '%s\n' "$out.warm" | native "$seed" build "$work/tree.json" append --target "$target" \
        --incremental -o "$out" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
    grep -Fq 'native compiled=0' "$work/log"
    cmp "$out" "$out.warm"
done
program="$work/linux-amd64"
test "$(native "$program" 1 0 97)" = 98
test "$(native "$program" 2 2 15)" = 16
test "$(native "$program" 1024 1025 53)" = 55
test "$(native "$program" 1048575 1048576 51)" = 53
test "$(native "$program" 1 1048577 29)" = 30
test "$(native "$program" 1 9223372036854775807 97)" = 98
# Force distinct mmap failures with the same inputs. The first mapping
# cannot fit under 7 MiB. One but not both mappings fits under 15 MiB.
test "$(ulimit -v 7000; native "$program" 1048575 1048576 51)" = -1
test "$(ulimit -v 15000; native "$program" 1048575 1048576 51)" = 52
sed -n '/^intent Keep/,$p' "$src" > "$work/keep.cl"
native "$seed" build "$work/keep.cl" keep --strict -o "$work/keep"
test "$(native "$work/keep" 1 524288 1048576 76)" = 76
test "$(ulimit -v 9000; native "$work/keep" 1 524288 1048576 76)" = 76
reject 'reserve-pair' 's/var larger\[move m\]/var larger[move n]/'
reject 'reserve-pair' 's/reserve(scene,m)/reserve(m,scene)/'
reject 'reserve-pair' '/var larger/i\            [] var unrelated = 0;'
reject 'missing-dependency scene' 's/\[reserve,scene,m\]/[reserve,m]/'
reject 'missing-dependency reserve' 's/\[reserve,scene,m\]/[scene,m]/'
reject 'missing-dependency m' 's/\[reserve,scene,m\]/[reserve,scene]/'
reject 'read-only scene' '/if (reserve(scene,m))/i\        [scene] seal scene;'
reject 'released scene' '/var larger/a\            [scene] release scene;'
reject 'released scene' '/var larger/a\            [scene,n,item] assert scene[n-1]==item;'
reject 'array-size m' '/if (reserve(n))/i\        [m] var extra[heap m]:0..100=0;'
reject 'assertion' '/var larger/a\            [larger,n] assert larger[n-1]==0;'
reject 'assertion' '/var larger/a\            [n,m] assert m>n;'
reject 'assertion' '/\[scene,n,item\] assert scene/i\        [scene,n] assert scene[n-1]==0;'
reject 'index-range larger' '/var larger/a\            [larger,m] larger[m]=1;'
reject 'proof-required' 's/\[b,middle\] return b\[middle-1\]/[] return 0/'
cat > "$work/guards.cl" <<'EOF'
intent Real<i64>(n:1..256, m:257..80000, x:-10.0..10.0) -> -10.0..10.0 {
    uses [];
    ensures result==x;
}
proc real implements Real {
    [n] var a[heap n]:-10.0..10.0=0.0;
    [a,n,x] a[n-1]=x;
    [reserve,a,m] if (reserve(a,m)) {
        [a,m] var b[move m]:-10.0..10.0=a;
        [b,n] assert b[n]==0.0;
        [b,n] return b[n-1];
    }
    [a,n] return a[n-1];
}

intent Extend(n:1..1, m:2..2) -> 0..0 {
    uses [];
    ensures result==0;
}
proc extend implements Extend {
    [n] var a[heap n]:0..99=0;
    [] var i:0..1=0;
    [i,n] while (i<n)
        invariant [i,n] i<=n;
        decreases [i,n] n-i;
    {
        [a,i] a[i]=1;
        [i] i=i+1;
    }
    [reserve,a,m] if (reserve(a,m)) {
        [a,m] var b[move m]:0..99=a;
        [b] assert b[1]==0;
        [b] b[1]=2;
        [b] assert b[1]==2;
        [] return 0;
    }
    [] return 0;
}

intent Empty(n:0..0,m:1..5) -> 0..0 {uses []; ensures result==0;}
proc empty implements Empty {
    [reserve,n] if (reserve(n)) {
        [n] var old[heap n]:0..10=0;
        [reserve,old,m] if (reserve(old,m)) {
            [old,m] var next[move m]:0..10=old;
            [next] return next[0];
        }
        [old] release old;
    }
    [] return 0;
}

intent Name(reserve:1..5) -> 0..0 {uses []; ensures result==0;}
proc named implements Name {
    [reserve] if (reserve(reserve)) {
        [reserve] var data[heap reserve]:0..10=0;
        [data] return data[0];
    }
    [] return 0;
}
EOF
native "$seed" build "$work/guards.cl" real --strict -o "$work/real"
test "$(native "$work/real" 12 257 -2.75)" = -2.75
native "$seed" build "$work/guards.cl" extend --strict -o "$work/extend"
test "$(native "$work/extend" 1 2)" = 0
native "$seed" build "$work/guards.cl" empty --strict -o "$work/empty"
test "$(native "$work/empty" 0 1)" = 0
native "$seed" context "$work/guards.cl" named --links > "$work/names"
grep -Fq '"depends":["reserve"],"reads":[1]' "$work/names"
grep -Fq '"callee":"reserve","builtin":true' "$work/names"
src="$work/guards.cl"
reject 'assertion' 's/assert b\[1\]==2/assert b[1]==0/'
reject 'assertion' 's/assert b\[1\]==0/assert b[0]==0/'
cat > "$work/loan.cl" <<'EOF'
intent Read(data[1]:0..100) -> 0..100 { uses []; ensures result==data[0]; }
proc read implements Read { [data] return data[0]; }
intent Loan(n:1..1, m:2..2) -> 0..0 { uses [Read]; ensures result==0; }
proc loan implements Loan {
    [n] var old[heap n]:0..100=0;
    [read,old] var before=read(old[0,1]);
    [reserve,old,m] if (reserve(old,m)) {
        [old,m] var grown[move m]:0..100=old;
        [read,grown] var after=read(grown[0,1]);
        [after,before] assert after==before;
        [] return 0;
    }
    [before] return before;
}
EOF
src="$work/loan.cl"
native "$seed" check "$src" --strict
reject 'released old' 's/read,grown\] var after=read(grown/read,old] var after=read(old/'
cat > "$work/user.cl" <<'EOF'
intent Reserve(x:0..9) -> 0..9 { uses []; ensures result==x; }
fn reserve implements Reserve { return [x] = x; }
intent Caller(n:0..9) -> 0..9 { uses [Reserve]; ensures result==n; }
proc caller implements Caller {
    [reserve,n] return reserve(n);
}
EOF
native "$seed" build "$work/user.cl" caller --strict -o "$work/user"
test "$(native "$work/user" 7)" = 7
echo 'AMD64 recoverable heap growth passed'
