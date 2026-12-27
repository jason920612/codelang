#!/bin/sh
# Check the ownership contract independently, then verify the caller on
# a chain of moves with disjoint, overlapping and unrelated writes.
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

sed -n '/^intent HistoryEntry</,/^}/p; /^fn historyEntry /,/^}/p' compiler/history.cl > "$d/source.cl"
awk '/^intent AllocationOwner</ { active=1 }
     active { print }
     /^proc moveHistory / { last=1 }
     last && /^}/ { exit }' compiler/machine/flow.cl >> "$d/source.cl"
cat >> "$d/source.cl" <<'EOF'
intent Chain<i64>() -> 0..0 {
    uses [AllocationOwner,MoveHistory,HeapAction];
    ensures result==0;
}
proc chain implements Chain {
    [allocationOwner] assert allocationOwner(16384,-1)==16384;
    [allocationOwner] assert allocationOwner(24583,-16383)==24583;
    [allocationOwner] assert allocationOwner(16383,9223372036854775807)==16383;
    [heapAction] assert heapAction("id")==1 && heapAction("call")==2 && heapAction("num")==0;
    [] var src[1]:-16383..32767=0;
    [] var dst[1]:-16383..32767=0;
    [] var tagCell[1]:-16383..0=0;
    [] var rec[1]:0..158313568272383=0;
    [] var countRows[1]:0..32767=0;
    [src] src[0]= -9;
    [countRows] countRows[0]=32766;
    [moveHistory,src,dst,rec,countRows,tagCell] var first=moveHistory(src,dst,rec,countRows,1,tagCell,0,12);
    [first,src,dst,countRows,tagCell] assert first==1 && src[0]==0 && dst[0]==32767 && countRows[0]==32767 && tagCell[0]== -12;
    [rec] var marker=rec[0];
    [tagCell] var prior=tagCell[0];
    [moveHistory,dst,src,rec,countRows,tagCell,prior] var denied=moveHistory(dst,src,rec,countRows,1,tagCell,prior,13);
    [denied,src,dst,countRows,tagCell,rec,marker] assert denied==0 && src[0]==0 && dst[0]==32767 && countRows[0]==32767 && tagCell[0]== -12 && rec[0]==marker;
    [moveHistory,dst,src,rec,countRows,tagCell,prior] var ok=moveHistory(dst,src,rec,countRows,0,tagCell,prior,13);
    [ok,src,dst,countRows,tagCell,rec,marker] assert ok==1 && dst[0]==0 && src[0]==32767 && countRows[0]==32767 && tagCell[0]== -12 && rec[0]==marker;
    [allocationOwner,tagCell] assert allocationOwner(14,tagCell[0])==12;
    [] return 0;
}
EOF
check "$d/source.cl"
reject 's/descriptor>=16384 || tag>=0/descriptor>16384 || tag>=0/' 'proof-required AllocationOwner'
reject 's/\[destOrigin,full,allocationOwner,fromId,priorOrigin\]/[destOrigin,full,allocationOwner,fromId]/;s/-allocationOwner(fromId,priorOrigin)/-allocationOwner(fromId,0)/' 'update-value destOrigin'
reject 's/\[source,full\] source\[0\]=full==1 ? source\[0\] : 0;/[source] source[0]=0;/' 'update-value source'
reject 's/full==1 ? dest\[0\] : marker/full==1 ? 0 : marker/' 'update-value dest'
reject 's/full==1 ? destOrigin\[0\] : -allocationOwner/full==1 ? 0 : -allocationOwner/' 'update-value destOrigin'
reject 's/kind=="id" ? 1 : kind=="call" ? 2 : 0;/kind=="id" ? 2 : kind=="call" ? 1 : 0;/' 'proof-required HeapAction'

cat > "$d/source.cl" <<'EOF'
intent Relay(n:3..10000, index:0..9998, other:0..9999) -> 0..0 {
    uses [];
    requires index<n-1 && other<n-1;
    ensures result==0;
}
proc relay implements Relay {
    [n] var tree[heap n]:0..100=0;
    [tree,other] tree[other]=15;
    [tree,index] var saved=tree[index];
    [tree,n] var second[move n]:0..100=tree;
    [second,n] second[n-1]=20;
    [second,n] var third[move n]:0..100=second;
    [third,index,saved] assert third[index]==saved;
    [third,other] third[other]=22;
    [third,index] var updated=third[index];
    [third,index] third[index]=77;
    [third,n] var fourth[move n]:0..100=third;
    [fourth,index] assert fourth[index]==77;
    [fourth,n] assert fourth[n-1]==20;
    [fourth] release fourth;
    [n] var fresh[heap n]:0..100=0;
    [fresh,other] fresh[other]=33;
    [fresh,n] var finalOwner[move n]:0..100=fresh;
    [finalOwner,index] var current=finalOwner[index];
    [other,index] if (other==index) {
        [saved] assert saved==15;
        [updated] assert updated==22;
        [current] assert current==33;
    }
    [] return 0;
}
EOF
check "$d/source.cl"
reject 's/\[updated\] assert updated==22;/[updated,saved] assert updated==saved;/' 'assertion proof required'
reject 's/\[fourth,index\] assert fourth\[index\]==77;/[fourth,index,saved] assert fourth[index]==saved;/' 'assertion proof required'
reject 's/\[current\] assert current==33;/[current,saved] assert current==saved;/' 'assertion proof required'
echo 'Move origins, transfer failure and saved versions passed'
