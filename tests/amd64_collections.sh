#!/bin/sh
# Strict direct-address collections, prefix IDs, growth and iteration.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
app=stdlib/collections.clproj
reject() {
    message=$1
    file=$2
    code=0
    native "$seed" check "$file" --strict --separate > "$work/out" 2> "$work/err" || code=$?
    if [ "$code" != 1 ] || ! grep -Fq "$message" "$work/err"; then
        cat "$work/err" >&2
        echo "expected $message, exit $code" >&2
        exit 1
    fi
}
expect() {
    wanted=$1
    program=$2
    shift 2
    actual=$(native "$work/$program" "$@")
    test "$actual" = "$wanted" || { echo "$program $*: expected $wanted, got $actual" >&2; exit 1; }
}
refuse() {
    program=$1
    shift
    code=0
    native "$work/$program" "$@" > "$work/out" 2> "$work/error" || code=$?
    test "$code" = 2 && test ! -s "$work/out" || exit 1
}
printf '%s\n' "$work/material" | native "$seed" build "$app" material --strict --separate --incremental -o "$work/cold" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
cmp "$work/cold" "$work/material"
grep -Fq 'incremental verified=0 proof_hits=14' "$work/log"
grep -Fq 'native compiled=0 code_hits=5' "$work/log"
for entry in uniqueEdges growMap manyDuplicates lookupCost edgeKey; do
    native "$seed" build "$app" "$entry" --strict --separate -o "$work/$entry"
done
expect 7 material 0
expect 29 material 1
expect 37 material 2
expect -1 material 3
expect 29 material 4
expect 1 uniqueEdges
expect 0 edgeKey 0 0
expect 1047627 edgeKey 1446 1446
expect 1046181 edgeKey 1446 0
expect 1046181 edgeKey 0 1446
refuse edgeKey 1447 0
expect 1 manyDuplicates 1000000
expect 0 growMap 16 0 0
expect 11 growMap 16 17 11
expect 4294967295 growMap 4096 1048576 4294967295
(ulimit -v 7000; expect 57 growMap 16 1048576 57)
expect 10000000 lookupCost 1048576 1048575 10000000
refuse lookupCost 1024 1024 1
# Compare the contents, count and revision after every operation with an
# independent four-element array. Generate assertions, not a runtime oracle.
cp stdlib/map.cl "$work"
cat > "$work/mixed.clproj" <<'EOF'
project modules [
    Map "map.cl" uses [] exports [mapGet, mapChange, mapVisit],
    Mixed "mixed.cl" uses [Map] exports [mixed]
];
EOF
cat > "$work/mixed.cl" <<'EOF'
intent Mixed<i64>() -> 1..1 {
    uses [MapChange, MapGet, MapVisit];
    ensures result==1;
}
proc mixed implements Mixed {
    [] var cells[4]:0..4294967296=0;
    [] var meta[2]:0..2147483647=0;
    [] var n=4;
    [] var code=0;
    [] var value=0;
EOF
LC_ALL=C awk '
function change(k,v,   code,j,old) {
    old=slot[k]
    if (old==v) code=0
    else {
        if (v<0) code=3
        else if (old<0) code=1
        else code=2
        slot[k]=v
        version++
    }
    count=0
    for(j=0;j<4;j++) if(slot[j]>=0) count++
    printf "    [mapChange,n,cells,meta] code=mapChange(n,cells[0,n],meta,%d,%.0f);\n",k,v
    printf "    [code,meta] assert code==%d && meta[0]==%d && meta[1]==%d;\n",code,count,version
    for(j=0;j<4;j++) {
        printf "    [mapGet,n,cells] value=mapGet(n,cells[0,n],%d);\n",j
        printf "    [value] assert value== %.0f;\n",slot[j]
    }
    printf "    [mapVisit,n,cells,meta] value=mapVisit(n,cells[0,n],meta,%d,%d);\n",version,k
    printf "    [value] assert value== %.0f;\n",slot[k]
}
BEGIN {
    for(i=0;i<4;i++) slot[i]=-1
    change(0,7)
    change(1,0)
    change(0,7)
    change(3,4294967295)
    change(1,-1)
    change(1,-1)
    change(3,17)
    change(2,4294967295)
    x=37
    for(i=0;i<56;i++) {
        x=(x*109+193)%65521
        k=x%4
        change(k,i%5==0 ? -1 : i%7==0 ? slot[k] : int(x/4))
    }
    print "    [] return 1;\n}"
}' >> "$work/mixed.cl"
cat >> "$work/mixed.cl" <<'EOF'

// A count outside the table is invalid. A failed change must leave
// the supplied entries and revision untouched.
intent InvalidCount<i64>() -> 1..1 {
    uses [MapChange];
    ensures result==1;
}
proc invalidCount implements InvalidCount {
    [] var n=1;
    [] var cells[1]:0..4294967296=0;
    [] var meta[2]:0..2147483647=0;
    [cells] cells[0]=1;
    [meta] meta[0]=2;
    [mapChange,n,cells,meta] var code=mapChange(n,cells[0,n],meta,0,9);
    [code,cells,meta] assert code== -2 && cells[0]==1 && meta[0]==2 && meta[1]==0;
    [] return 1;
}
EOF
native "$seed" build "$work/mixed.clproj" mixed --strict --separate -o "$work/mixed"
expect 1 mixed
# Change just one claim in the independent reference.
sed -i '0,/meta\[0\]==1/s//meta[0]==2/' "$work/mixed.cl"
reject assertion "$work/mixed.clproj"
echo 'AMD64 map, set, trie and 64 reference transitions passed'
