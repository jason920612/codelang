#!/bin/sh
# Check the saved head, the two search passes and forwarding into
# a borrowed dynamic array. The bootstrap front end has fixed views.
set -eu
seed=${1:-./clself}
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
trap 'exit 1' HUP INT TERM
check() { PATH='' "$seed" check "$1" --strict > "$d/out"; }
reject() {
    sed "$1" "$d/source.cl" > "$d/bad.cl"
    status=0
    check "$d/bad.cl" 2> "$d/err" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$2" "$d/err"; then
        cat "$d/err" >&2
        echo "Expected $2 for $1" >&2
        exit 1
    fi
}

sed -n '/^intent HistoryPrevious</,/^}/p; /^fn historyPrevious /,/^}/p;
        /^intent HistorySecond</,/^}/p; /^fn historySecond /,/^}/p;
        /^intent StoreStart(/,/^proc finishWrites /p;
        /^proc finishWrites /,/^}/ { /^proc finishWrites /!p; }' compiler/history.cl > "$d/source.cl"
cat >> "$d/source.cl" <<'EOF'
intent SearchLimits<i64>() -> 0..0 {
    uses [FinishWrites,StoreStart,StoreIndex,StoreStep];
    ensures result==0;
}
proc searchLimits implements SearchLimits {
    [] var heads[8]:0..32767=0;
    [] var saved[8]:0..1073741823=0;
    [] var left[8]:0..16=0;
    [] var declared[8]:0..16=0;
    [heads] heads[0]=2;
    [heads] heads[7]=32767;
    [declared] declared[0]=2;
    [declared] declared[7]=1;
    [finishWrites,heads,saved,left,declared] var missing=finishWrites(heads,saved,left,declared,8192);
    [missing,heads] assert missing==0 && heads[0]==0 && heads[7]==0;
    [saved] assert saved[0]==65538 && saved[1]==0 && saved[7]==1073741823;
    [storeStart] assert storeStart(0)==0 && storeStart(1)==32769;
    [storeIndex,saved] assert storeIndex(saved[7])==32767;
    [] var oldest=16384*1073741824+33*32768+33;
    [] var newest=16385*1073741824+34*32768+32767;
    [storeStep,storeIndex,saved,newest] var first=storeStep(saved[0]/32768,storeIndex(saved[0]),newest,-1);
    [first] assert first==65537;
    [storeStep,storeIndex,first,oldest] var retry=storeStep(first/32768,storeIndex(first),oldest,0);
    [retry] assert retry==2;
    [storeStep,storeIndex,retry,newest] var second=storeStep(retry/32768,storeIndex(retry),newest,0);
    [second] assert second==1;
    [storeStep,storeIndex,second,oldest] assert storeStep(second/32768,storeIndex(second),oldest,0)==0;
    [storeStep,oldest,newest] assert storeStep(0,1,oldest,1)== -33 && storeStep(2,2,newest,1)== -32767;
    [left] left[7]=1;
    [heads] heads[0]=1;
    [finishWrites,heads,saved,left,declared] var absent=finishWrites(heads,saved,left,declared,8192);
    [absent,saved] assert absent==8199 && saved[7]==0 && saved[0]==32769;
    [] return 0;
}
EOF
check "$d/source.cl"
reject 's/return first\*32768+first;/return first*32768;/' 'proof-required StoreStart'
reject 's/return \[current\] = current%32768;/return [current] = current\/32768;/' 'output-range storeIndex'
reject 's/\[first\] return first;/[first] return first*32768+first;/' 'proof-required StoreStep'
reject 's/return first\*32768+prior;/return first*0+prior;/' 'proof-required StoreStep'
reject 's/storeStart(head\[j\])/storeStart(head[0])/' 'update-value saved'
reject 's/storeIndex(saved\[7\])/storeIndex(saved[7]-32767)/' 'precondition StoreIndex'
reject 's/storeStep(2,2,newest,1)/storeStep(2,1,newest,1)/' 'precondition StoreStep'
echo 'Saved heads, terminal rows and one retry passed'

# Neither actual position initially has a known equality with index
# zero. The retry must split on choose and validate both write orders.
cat > "$d/source.cl" <<'EOF'
intent Route(choose:0..1, pair[2]:0..100) -> 0..0 {
    uses [];
    updates pair[0]=20;
    updates pair[1]=21;
    ensures result==0;
}
proc route implements Route {
    [choose,pair] pair[choose]=20+choose;
    [choose,pair] pair[1-choose]=21-choose;
    [] return 0;
}
EOF
check "$d/source.cl"
reject 's/21-choose/21/' 'update-value pair'
reject 's/pair\[1\]=21/pair[1]=23/' 'update-value pair'
if [ "${2:-}" = --run ]; then
    PATH='' "$seed" build "$d/source.cl" route --strict -o "$d/route"
    test "$(PATH='' "$d/route" 0 0 0)" = '0 20 21'
    test "$(PATH='' "$d/route" 1 0 0)" = '0 20 21'
fi
echo 'Both symbolic write orders passed'
if [ "${2:-}" = --bootstrap ]; then exit 0; fi

sed -n '/^intent CallArity(/,/^proc namedView /p;
        /^proc namedView /,/^}/ { /^proc namedView /!p; }' compiler/machine/views.cl > "$d/source.cl"
sed -n '/^intent ViewFault(/,/^}/p; /^proc viewFault /,/^}/p' compiler/machine/binding_limits.cl >> "$d/source.cl"
check "$d/source.cl"
reject 's/supplied+1==required ? "" : "arity";/supplied==required ? "" : "arity";/' 'proof-required CallArity'
reject 's/actual>16383/actual>16384/' 'proof-required EachForward'
reject 's/return kind=="id" ? -1 : 1024;/return kind=="id" ? 1024 : -1;/' 'proof-required NamedView'
reject 's/if (physical<0)/if (physical==0)/' 'proof-required ViewFault'

sed -n '/^intent Reflect(/,/^}/p; /^proc reflect /,/^}/p' examples/dynamic_views.cl > "$d/source.cl"
cat >> "$d/source.cl" <<'EOF'
intent Replace(n:1..4,idx:0..3,data[n]:0..100) -> 1..4 {
    uses [];
    requires idx<n;
    updates data[idx]=77;
    ensures result==n;
}
proc replace implements Replace {
    [data,idx] data[idx]=77;
    [n] return n;
}
intent Relay(n:1..4,i:0..3,dest[n]:0..100) -> 1..4 {
    uses [Replace];
    requires i<n;
    updates dest[i]=77;
    ensures result==n;
}
proc relay implements Relay {
    [replace,n,i,dest] return replace(n,i,dest[0,n]);
}
EOF
check "$d/source.cl"
reject 's/uses \[Replace\]/uses [Reflect]/;s/\[replace,n,i,dest\] return replace(n,i,/[reflect,n,dest] return reflect(n,/' 'update-context each requires local storage'
reject 's/dest\[0,n\]/dest[0,i]/' 'slice-length i'
reject 's/dest\[0,n\]/dest/' 'slice-length dest'
reject 's/\[replace,n,i,dest\] return replace(n,i,/[replace,n,dest] return replace(n,/' 'arity replace'
echo 'Named index forwarding and whole-view restrictions passed'
if [ "${2:-}" = --run ]; then
    PATH='' "$seed" build "$d/source.cl" relay --strict -o "$d/relay"
    test "$(PATH='' "$d/relay" 1 0 11)" = '1 77'
    test "$(PATH='' "$d/relay" 4 3 12 30 40 50)" = '4 12 30 40 77'
    echo 'Forwarded first and last cells matched'
fi
