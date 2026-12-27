#!/bin/sh
# The checked prefix and the raw suffix have separate admission rules.
set -eu
seed=$1
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
# The seed and ARM frontend retain their original table layout.
# Compare bounds that follow function IDs. For markStatement normalize
# the seed's three explicit tag arguments to AMD64's string literals.
# Formatters moved between files. Compare each shared definition by name.
# Signed extents and move validation have distinct strict contracts on Mac.
compare_definitions() {
    awk '
    /^intent / {
        key=$2
        sub(/[(<].*/, "", key)
        if ((side,key) in body) exit 1
    }
    /^[[:space:]]*(\/\/|$)/ {next}
    {body[side,key]=body[side,key] $0 "\n"}
    END {
        n=split("ResolveExtent LocalGate LocalLimit PlaceLocal LocalInitializer ExactCapacity LocalProof", list, " ")
        for (i=1; i<=n; i++) {
            key=list[i]
            if (!((1,key) in body) || (2,key) in body) exit 1
            delete body[1,key]
        }
        n=split("RangeHead RangeTail ViewFault LoanFault", list, " ")
        for (i=1; i<=n; i++) {
            key=list[i]
            if (!((1,key) in body) || !((2,key) in body)) exit 1
            delete body[1,key]
            delete body[2,key]
        }
        for (id in body) {
            split(id, fields, SUBSEP)
            key=fields[2]
            if (body[1,key]!=body[2,key]) {
                print "Shared definition differs: " key
                exit 1
            }
        }
    }' side=1 "$d/legacy-shared" side=2 "$d/amd-shared"
}
# All five front ends now read the very same dependency contracts.
for project in compiler/compiler.cl compiler/self.clproj compiler/macos.clproj compiler/reference.clproj compiler/arm64.clproj; do
    grep -Eq '^    "edge_rules\.cl",?$' "$project"
done
for unit in bookkeeping format format_source trace_bindings binding_limits; do
    legacy=$unit
    if [ "$unit" = binding_limits ]; then legacy=symbols; fi
    sed -e 's/\<1408\>/1024/g' -e 's/\<1407\>/1023/g' -e 's/\<11271\>/8199/g' \
        -e 's/\<90119\>/65543/g' "compiler/machine/$unit.cl" | tr -d '\r' > "$d/reduced"
    tr -d '\r' < "compiler/$legacy.cl" > "$d/legacy"
    if [ "$unit" = bookkeeping ]; then
        grep -Fq 'action[point],"assert","seal","release");' compiler/resolve.cl
        sed -e '/^intent MarkStatement(/,/^}/ {
            s/kind: 1\.\.65535, assertion: 1\.\.65535,$/kind:string) -> 0..0 {/
            /^ *sealKind: 1\.\.65535, releaseKind: 1\.\.65535) -> 0\.\.0 {$/d
            s/kind == assertion || kind == sealKind || kind == releaseKind/kind == "assert" || kind == "seal" || kind == "release"/
        }' -e '/^proc markStatement /,/^}/ {
            /^ *\[kind,assertion,sealKind,releaseKind\] var ghost = kind == assertion || kind == sealKind || kind == releaseKind ? 1 : 0;$/d
            s/\[flowLink,ghost,skip\] flowLink\[0\] = ghost == 0 ? 0 : skip;/[flowLink,kind,skip] flowLink[0] = kind == "assert" || kind == "seal" || kind == "release" ? skip : 0;/
        }' "$d/legacy" > "$d/original"
    elif [ "$unit" = format ] || [ "$unit" = format_source ] || [ "$unit" = binding_limits ]; then
        cat "$d/legacy" >> "$d/legacy-shared"
        cat "$d/reduced" >> "$d/amd-shared"
        continue
    else
        cp "$d/legacy" "$d/original"
    fi
    cmp "$d/original" "$d/reduced"
done
compare_definitions
reject() {
    reason=$1
    shift
    rc=0
    native "$@" >"$d/out" 2>"$d/err" || rc=$?
    if [ "$rc" != 1 ] || ! grep -Fq "$reason" "$d/err"; then
        tail -n 4 "$d/err" >&2
        echo "Expected $reason, got status $rc" >&2
        exit 1
    fi
    case "$reason" in
        runtime:*) test ! -s "$d/out" && grep -Fxq "$reason" "$d/err" || exit 1 ;;
        *) test ! -e "$d/rejected" ;;
    esac
}
# Keep all 1,408 definitions reachable. Cross both ends of the checked
# boundary and pass the eighth argument of the last raw procedure.
awk 'BEGIN {
    print "intent I1(x:0..9)->0..9 { uses []; ensures result==x; }"
    print "fn p1 implements I1 { return [x] = x; }"
    for(i=2;i<=1024;i++){
        print "intent I" i "(x:0..9)->0..9 { uses [I" (i-1) "]; ensures result==x; }"
        print "fn p" i " implements I" i " { return [x,p" (i-1) "] = p" (i-1) "(x); }"
    }
}' > "$d/checked"
awk 'BEGIN {
    print "unverified proc r1(x) uses [p1,p1024] { [p1,p1024,x] return p1024(p1(x)); }"
    for(i=2;i<=382;i++) print "unverified proc r" i "(x) uses [r" (i-1) "] { [r" (i-1) ",x] return r" (i-1) "(x); }"
    print "unverified proc machine() uses [final,num] { [final,num] num(final(0,1,2,3,4,5,6,7)); [] return 0; }"
    print "unverified proc final(a,b,c,d,e,f,g,h) uses [r382] { [h,r382] return r382(h); }"
}' > "$d/raw"
cat "$d/checked" "$d/raw" > "$d/max.cl"
native "$seed" check "$d/max.cl" > "$d/out"
grep -Fq 'EXEMPT 384 procedures, 0 buffers; dependencies checked' "$d/out"
reject 'unverified-forbidden r1' "$seed" check "$d/max.cl" --strict
native "$seed" context "$d/max.cl" machine > "$d/reach"
grep -Fq '"r382","machine","final"]' "$d/reach"
native "$seed" context "$d/max.cl" final --links > "$d/links"
grep -Fq '"id":8,"name":"h","kind":"parameter"' "$d/links"
grep -Fq '"calls":["r382"]' "$d/links"
native "$seed" graph "$d/max.cl" > "$d/graph"
native "$seed" source "$d/graph" > "$d/back.cl"
for op in graph contracts effects exemptions; do
    native "$seed" "$op" "$d/max.cl" > "$d/expected"
    native "$seed" "$op" "$d/back.cl" > "$d/result"
    cmp "$d/expected" "$d/result"
done
grep -Fq '"final":{"statements":1,"expressions":2,"dependencySlots":5}' "$d/result"
printf '%s\n' "$d/warm" | native "$seed" build "$d/max.cl" machine --allow-procedures \
    --incremental -o "$d/cold" 2>"$d/stats"
grep -Fq 'incremental verified=0 proof_hits=1024 ' "$d/stats"
grep -Fq 'native compiled=384 code_hits=1024' "$d/stats"
native "$seed" build "$d/graph" machine --allow-procedures -o "$d/from-graph"
cmp "$d/cold" "$d/warm"
cmp "$d/cold" "$d/from-graph"
test "$(native "$d/cold")" = 7

# Arguments on the raw caller's stack can be forwarded only when
# unchanged. A nested text conversion must still pass the decoded pointer.
cat > "$d/guard.cl" <<'EOF'
intent MovePair(src[2]:0..9, dst[2]:0..9, n:0..9) -> 0..9 {
    uses [];
    requires n>0;
    updates dst[1]=src[0];
    ensures result==src[1];
}
proc movePair implements MovePair {
    [src,dst] dst[1]=src[0];
    [src] return src[1];
}
intent Length(s:string) -> 0..4096 { uses []; ensures result==#s; }
fn lengthOf implements Length { return [s] = #s; }
buffer cells[4];
unverified proc machine() uses [arg,number,cells,movePair,lengthOf,num,decode] {
    [arg,number] var i=number(arg(1));
    [arg,number] var j=number(arg(2));
    [cells,arg,number] cells[1]=number(arg(3));
    [cells,arg,number] cells[3]=number(arg(3));
    [cells] cells[0]=5;
    [cells] cells[2]=6;
    [cells,i,j,movePair,lengthOf,arg,decode] var v=movePair(cells[i,2],cells[j,2],lengthOf(decode(arg(4))));
    [num,cells,j,v] num(10*v+cells[j+1]);
    [] return 0;
}
EOF
native "$seed" build "$d/guard.cl" machine --allow-procedures -o "$d/guard"
test "$(native "$d/guard" 0 2 9 pass)" = 95
test "$(native "$d/guard" 2 0 8 pass)" = 86
# All five escapes decode to one byte each. The ten source bytes would
# exceed the checked length range if the raw argument were forwarded.
test "$(native "$d/guard" ' +0' +02 09 '\\\"\n\r\t')" = 95
reject 'runtime: invalid escape' "$d/guard" 0 2 9 '\x'
reject 'runtime: invalid escape' "$d/guard" 0 2 9 '\'
for n in '-' '5x' '9223372036854775808' '-9223372036854775809' '99999999999999999999'; do
    reject 'runtime: integer range or syntax' "$d/guard" 0 2 "$n" pass
done
# Physical bounds precede overlap, then element ranges, then the predicate.
reject 'runtime: buffer bounds' "$d/guard" -1 2 10 ''
reject 'runtime: buffer bounds' "$d/guard" 0 3 10 ''
reject 'runtime: update-alias' "$d/guard" 0 1 10 ''
reject 'runtime: update-alias' "$d/guard" 2 1 10 ''
reject 'runtime: argument-range' "$d/guard" 0 2 10 ''
reject 'runtime: precondition' "$d/guard" 0 2 8 ''

# The entry and 383 recursive frames fill the raw depth counter.
# A checked call at that depth is legal. A second descent needs every
# previous frame to have returned its slot. One more raw call must fail.
cat > "$d/depth.cl" <<'EOF'
intent Echo(v:0..8) -> 0..8 { uses []; ensures result==v; }
fn echo implements Echo { return [v] = v; }
unverified proc descend(n) uses [descend,echo] {
    [n] if (n==0) { [echo] return echo(7); }
    [descend,n] return descend(n-1);
}
unverified proc machine() uses [descend,num] {
    [num,descend] num(descend(382));
    [num,descend] num(descend(382));
    [] return 0;
}
EOF
native "$seed" build "$d/depth.cl" machine --allow-procedures -o "$d/edge"
test "$(native "$d/edge")" = 77
sed 's/descend(382)/descend(383)/g' "$d/depth.cl" > "$d/over.cl"
native "$seed" build "$d/over.cl" machine --allow-procedures -o "$d/over"
rc=0
native "$d/over" > "$d/out" 2>"$d/err" || rc=$?
test "$rc" = 1
test ! -s "$d/out"
grep -Fxq 'runtime: call depth' "$d/err"

# The first excess declaration must not enter any table. Retain the
# independent limits of 1,024 contracts and 1,024 raw procedures.
sed 's/\[h,r382\]/[h]/' "$d/max.cl" > "$d/bad.cl"
reject 'missing-dependency r382' "$seed" build "$d/bad.cl" machine --allow-procedures -o "$d/rejected"
printf 'unverified proc extra() uses [] { [] return 0; }\n' >> "$d/max.cl"
reject 'limit' "$seed" build "$d/max.cl" machine --allow-procedures -o "$d/rejected"
printf 'intent Extra()->0..0 { uses []; ensures result==0; }\nfn extra implements Extra { return [] = 0; }\n' >> "$d/checked"
reject 'limit' "$seed" check "$d/checked"
awk 'BEGIN {
    for(i=1;i<=1024;i++) print "unverified proc r" i "() uses [] { [] return 0; }"
}' > "$d/raw.cl"
native "$seed" check "$d/raw.cl" > "$d/out"
grep -Fq 'EXEMPT 1024 procedures' "$d/out"
printf 'unverified proc extra() uses [] { [] return 0; }\n' >> "$d/raw.cl"
reject 'limit' "$seed" check "$d/raw.cl"

# Extend the real compiler across the original 1,024-entry boundary.
# One symlink keeps generated baselines and test sources outside the tree.
ln -s "$PWD/compiler" "$d/tree"
p="$d/expanded.clproj"
# Use the existing last slot even when all 64 project slots are occupied.
sed '/^\];/,$d; s|^    "|    "tree/|; s|"tree/machine/cli.cl"|"extra.cl"|' compiler/self.clproj > "$p"
printf '%s\n' '];' >> "$p"
awk 'BEGIN {
    for(i=1;i<=6;i++){
        print "intent ExtraCheck" i "(x:0..9)->0..9 { uses []; ensures result==x; }"
        print "fn extraCheck" i " implements ExtraCheck" i " { return [x] = x; }"
    }
}' > "$d/extra.cl"
cat compiler/machine/cli.cl >> "$d/extra.cl"
native "$seed" contracts "$p" > "$d/api.json"
native "$seed" effects "$p" > "$d/eff.json"
native "$seed" exemptions "$p" > "$p.limits.json"
cmp "$p.limits.json" compiler/self.clproj.limits.json
printf '%s\n' 'contracts "api.json"; effects "eff.json";' >> "$p"
printf '%s\n' "$d/again" | native "$seed" build "$p" machine --allow-procedures \
    --self --incremental -o "$d/expanded" 2>"$d/stats"
grep -Fq 'incremental verified=0 proof_hits=' "$d/stats"
# The compiler calls every raw procedure in this manifest. Recompile
# those, and reuse every reachable checked body regardless of size.
raw=$(grep -c '"statements"' "$p.limits.json")
built=$(sed -n 's/^native compiled=\([0-9]*\) code_hits=0$/\1/p' "$d/stats")
test "$built" -gt "$raw"
grep -Fxq "native compiled=$raw code_hits=$((built-raw))" "$d/stats"
cmp "$d/expanded" "$d/again"
native "$d/expanded" build "$p" machine --allow-procedures --self -o "$d/next"
cmp "$d/expanded" "$d/next"
native "$d/next" build compiler/self.clproj machine --allow-procedures --self -o "$d/rebuilt"
cmp "$seed" "$d/rebuilt"
printf '{}\n' > "$p.limits.json"
reject 'exemption-mismatch' "$seed" build "$p" machine --allow-procedures --self -o "$d/rejected"
echo 'AMD64 checked and raw procedure capacity, reachability, reports, reuse and self-hosting passed'
