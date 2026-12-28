#!/bin/sh
# Verify each loan rule in isolation and exercise both write directions
# at the final pair of a full call through a second borrowed slice.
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


sed -n '/^intent WriteAccess(/,/^}/p; /^proc requireWrite /,/^}/p' compiler/checked.cl > "$d/source.cl"
awk '/^intent NextLoanPair\(/ { active=1 }
     active { print }
     /^proc wholeConflict / { last=1 }
     last && /^}/ { exit }' compiler/addresses.cl >> "$d/source.cl"
cat >> "$d/source.cl" <<'EOF'
intent PairLimits<i64>() -> 0..0 {
    uses [NextLoanPair,LoanOffsets,OutputAccess,WholeConflict];
    ensures result==0;
}
proc pairLimits implements PairLimits {
EOF
# Enumerate rows independently of the compiler's packed cursor.
awk 'BEGIN { for (j=1;j<=7;j++) for (i=0;i<j;i++)
    printf "    [nextLoanPair] assert nextLoanPair(%d,%d)==%d;\n",i,j,(i==j-1 ? (j+1)*8 : j*8+i+1)
}' >> "$d/source.cl"
cat >> "$d/source.cl" <<'EOF'
    [loanOffsets] assert loanOffsets(1,1,0,1,32737,65471)==33*32768+32767;
    [loanOffsets] assert loanOffsets(1024,1024,16,0,804781823,804781823)==1073741823;
    [loanOffsets] assert loanOffsets(0,1,0,1,0,32736)==0 && loanOffsets(1,1,0,0,32736,32736)==0;
    [loanOffsets] assert loanOffsets(1,1,1,0,32735,65473)== -1 && loanOffsets(1,1,1,0,32736,65473)==0;
    [loanOffsets] assert loanOffsets(1,1,0,1,32736,32737)== -1 && loanOffsets(1,1,1,0,32737,32736)== -1;
    [wholeConflict] assert wholeConflict(7,6,1,24583,24583,"id","slice")==1 && wholeConflict(7,6,1,1,1,"slice","id")==1;
    [wholeConflict] assert wholeConflict(7,6,1,1,1,"slice","slice")==0 && wholeConflict(6,6,1,1,1,"id","id")==0;
    [wholeConflict] assert wholeConflict(7,6,0,1,1,"id","id")==0 && wholeConflict(7,6,1,1,2,"id","id")==0;
    [] var tally[1]:0..131071=0;
    [tally] tally[0]=131070;
    [outputAccess,tally] var localOk=outputAccess(tally,16383,0,1,0,1,0,1);
    [localOk,tally] assert localOk==1 && tally[0]==131070;
    [outputAccess,tally] var denied=outputAccess(tally,16384,0,1,0,1,0,1);
    [denied,tally] assert denied==0 && tally[0]==131070;
    [outputAccess,tally] var low=outputAccess(tally,16384,1,0,0,1,-1,1);
    [low,tally] assert low==2 && tally[0]==131070;
    [outputAccess,tally] var high=outputAccess(tally,24583,16,0,0,1,0,2);
    [high,tally] assert high==2 && tally[0]==131070;
    [outputAccess,tally] var allowed=outputAccess(tally,24583,16,0,-1,1,-1,1);
    [allowed,tally] assert allowed==1 && tally[0]==131071;
    [] return 0;
}
EOF
check "$d/source.cl"
reject 's/return j\*8+(i+1);/return j*8+(i+2);/' 'proof-required NextLoanPair'
reject 's/leftWrites+rightWrites==0) {/leftWrites*rightWrites==0) {/' 'proof-required LoanOffsets'
reject 's/+loan\[0\];/+loan[0]*0;/' 'update-value tally'
reject 's/=="slice" && secondKind/=="slice" || secondKind/' 'proof-required WholeConflict'
echo 'All 28 pair transitions, view limits and write counts passed'

cat > "$d/source.cl" <<'EOF'
intent CopyLast(a:0..1,b:0..1,c:0..1,d:0..1,e:0..1,f:0..1,src[1]:0..100,dst[1]:0..100) -> 0..0 {
    uses [];
    updates dst[0]=src[0];
    ensures result==0;
}
proc copyLast implements CopyLast {
    [src,dst] dst[0]=src[0];
    [] return 0;
}
intent Forward(data[4]:0..100) -> 0..0 {
    uses [CopyLast];
    updates data[2]=data[1];
    ensures result==0;
}
proc forward implements Forward {
    [copyLast,data] return copyLast(0,0,0,0,0,0,data[1,1],data[2,1]);
}
intent Relay(value:0..100) -> 0..100 {
    uses [Forward];
    ensures result==value;
}
proc relay implements Relay {
    [] var cells[6]:0..100=0;
    [cells,value] cells[2]=value;
    [forward,cells] var done=forward(cells[1,4]);
    [cells] assert cells[1]==0 && cells[4]==0 && cells[0]==0 && cells[5]==0;
    [cells] return cells[3];
}
EOF
check "$d/source.cl"
reject 's/data\[1/data[2/g' 'update-alias dst'
reject '/updates data\[2\]/d' 'read-only data'
reject 's/cells\[6\]:0..100/cells[6]:0..99/; s/value:0..100/value:0..99/' 'array-range cells'
reject 's/updates data\[2\]/updates data[3]/' 'update-index data'
reject 's/updates data\[2\]=data\[1\]/updates data[2]=data[2]/' 'update-value data'
reject '/return copyLast/i\
    [copyLast,data] var again=copyLast(0,0,0,0,0,0,data[1,1],data[2,1]);
' 'update-multiple data'

# A nonzero result distinguishes the actual write from the initializer.
run() {
    if [ "$1" = --run ]; then
        PATH='' "$seed" build "$d/source.cl" relay --strict -o "$d/$2"
        for value in 0 37 100; do
            test "$(PATH='' "$d/$2" "$value")" = "$value"
        done
    fi
}
run "${2:-}" forward
sed 's/src\[1\]:0..100,dst\[1\]/dst[1]:0..100,src[1]/; s/data\[1,1\],data\[2,1\]/data[2,1],data[1,1]/' "$d/source.cl" > "$d/reversed.cl"
mv "$d/reversed.cl" "$d/source.cl"
check "$d/source.cl"
reject 's/data\[1/data[2/g' 'update-alias src'
run "${2:-}" reversed
echo 'Nested forwarding in both directions passed'
