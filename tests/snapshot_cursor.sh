#!/bin/sh
# Verify the live snapshot cursor and exercise the actual last slot.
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

sed -n '/^intent RemainingSteps(/,/^}/p; /^fn withinBudget /,/^}/p' compiler/contracts.cl > "$d/source.cl"
sed -n '/^intent ChargeSteps(/,/^}/p; /^proc chargeSteps /,/^}/p' compiler/bookkeeping.cl >> "$d/source.cl"
sed -n '/^intent ProbeRead(/,/^}/p; /^proc probeRead /,/^}/p' compiler/radix.cl >> "$d/source.cl"
cat >> "$d/source.cl" <<'EOF'
intent ProbeLimits() -> 0..0 {
    uses [ProbeRead];
    ensures result == 0;
}
proc probeLimits implements ProbeLimits {
    [] var spent[1]:0..1000000=0;
    [] var published[3]:0..131056=0;
    [probeRead,spent,published] var empty=probeRead(spent,0,published);
    [empty,spent] assert empty==0 && spent[0]==0;
    [published] published[0]=1024;
    [published] published[1]=1024;
    [published] published[2]=131056;
    [spent] spent[0]=999998;
    [probeRead,spent,published] var first=probeRead(spent,0,published);
    [first,spent] assert first==1 && spent[0]==999999;
    [probeRead,spent,published] var end=probeRead(spent,1024,published);
    [end,spent] assert end==0 && spent[0]==999999;
    [probeRead,spent,published] var last=probeRead(spent,1023,published);
    [last,spent] assert last==1024 && spent[0]==1000000;
    [probeRead,spent,published] var exhausted=probeRead(spent,0,published);
    [exhausted,spent] assert exhausted==0 && spent[0]==1000000;
    [] return 0;
}
EOF
check "$d/source.cl"
reject 's/chargeSteps(meter,1)/chargeSteps(meter,0)/' 'update-value meter'
reject 's/position >= reads\[0\]/position > reads[0]/' 'update-value meter'
reject 's/ok == 1 ? position+1/ok == 1 ? position/' 'proof-required ProbeRead'
reject 's/probeRead(spent,1023,published)/probeRead(spent,1024,published)/' 'assertion proof required'

# A symbolic read after the table fills can only keep its range. The
# existing first and last reads remain usable despite hint collisions.
cat > "$d/source.cl" <<'EOF'
intent Filled(index:0..1023, data[1024]:0..9) -> 0..9 {
    uses [];
    ensures result==data[0];
}
proc filled implements Filled {
    [data] var saved=data[0];
    [data] var scratch:0..9=data[1];
EOF
awk 'BEGIN {for(i=2;i<=1023;i++) printf "    [data] scratch=data[%d];\n", i}' >> "$d/source.cl"
cat >> "$d/source.cl" <<'EOF'
    [data,index] var extra=data[index];
    [extra] assert extra<=9;
    [data,scratch] assert scratch==data[1023];
    [data,saved] assert data[0]==saved;
    [saved] return saved;
}
EOF
check "$d/source.cl"
reject 's/\[extra\] assert extra<=9;/[extra,saved] assert extra==saved;/' 'assertion proof required'
reject 's/assert scratch==data\[1023\]/assert scratch==data[959]/' 'assertion proof required'
reject 's/assert data\[0\]==saved/assert data[64]==saved/' 'assertion proof required'

if [ "${2:-}" = --budget ]; then
    PATH='' "$seed" check "$d/source.cl" --strict --proof-steps 526869 > "$d/out"
    status=0
    PATH='' "$seed" check "$d/source.cl" --strict --proof-steps 526868 > "$d/out" 2> "$d/err" || status=$?
    test "$status" = 1 && grep -Fq 'proof-budget' "$d/err" || { cat "$d/err" >&2; exit 1; }
fi
echo 'Snapshot cursor, full table and colliding hints passed'
if [ "${2:-}" = --bootstrap ]; then exit 0; fi

sed -n '/^intent FreshOwner(/,/^}/p; /^fn freshOwner /,/^}/p' compiler/machine/flow.cl > "$d/source.cl"
awk '/^intent GrowthZero</ { active=1 }
     active { print }
     /^proc zeroHistory / { last=1 }
     last && /^}/ { exit }' compiler/machine/flow.cl >> "$d/source.cl"
cat >> "$d/source.cl" <<'EOF'
intent ReplayBounds() -> 0..0 {
    uses [MappingDepth,GrowthZero,ZeroHistory];
    ensures result==0;
}
proc replayBounds implements ReplayBounds {
    [mappingDepth] assert mappingDepth(32767)== -1 && mappingDepth(0)== -1;
    [mappingDepth] assert mappingDepth(-1)== -2 && mappingDepth(-31)== -32;
    [growthZero] assert growthZero(0,5,-2)==0 && growthZero(5,5,3)==1;
    [growthZero] assert growthZero(0,5,3)==0 && growthZero(0,5,2)==1;
    [zeroHistory] assert zeroHistory(0,16383,0)==1 && zeroHistory(-8192,16383,0)==0;
    [zeroHistory] assert zeroHistory(0,16393,9)==1 && zeroHistory(0,16394,9)==0;
    [zeroHistory] assert zeroHistory(0,16392,8)==0 && zeroHistory(1,16393,9)==0;
    [] return 0;
}
EOF
check "$d/source.cl"
reject 's/side<3/side<=3/' 'proof-required GrowthZero'
reject 's/fallback-1 : -1/fallback-1 : -2/' 'proof-required MappingDepth'
reject 's/head!=0/head>0/' 'postcondition ZeroHistory'
reject 's/descriptor<16384 ? 1 : freshOwner/descriptor<=16384 ? 1 : freshOwner/' 'proof-required ZeroHistory'
reject 's/mappingDepth(-31)/mappingDepth(-32)/' 'argument-range mappingDepth'
echo 'Growth, borrowed inputs and mapping depth passed'

# Even counts restore the original. The 33rd transform has a valid
# mathematical result too, but must be rejected before deeper replay.
sed -n '1,/^proc reflect /p; /^proc reflect /,/^}/ { /^proc reflect /!p; }' examples/dynamic_views.cl > "$d/source.cl"
cat >> "$d/source.cl" <<'EOF'
intent Replayed(n:1..1,value:0..100) -> 0..100 {
    uses [Reflect];
    ensures result==value;
}
proc replayed implements Replayed {
    [] var cells[1]:0..100=0;
    [cells,value] cells[0]=value;
    [] var count:0..100000=0;
EOF
awk 'BEGIN {for(i=0;i<32;i++) print "    [reflect,cells,n] count=reflect(n,cells[0,n]);"}' >> "$d/source.cl"
cat >> "$d/source.cl" <<'EOF'
    [cells] return cells[0];
}
EOF
check "$d/source.cl"
reject 's/result==value/result==100-value/' 'postcondition Replayed'
reject 's/result==value/result==100-value/; /\[cells\] return cells/i\
    [reflect,cells,n] count=reflect(n,cells[0,n]);
' 'proof-budget nested element transforms'
echo 'Replay checks for 32 and 33 nested transforms passed'
