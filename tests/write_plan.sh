#!/bin/sh
# Check update planning at both ends of the declaration tables.
# Exercise the complete write path with --run on native compilers.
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

awk '/^intent UpdatePosition\(/ { active=1 }
     active { print }
     /^proc nextUpdateCheck / { last=1 }
     last && /^}/ { exit }' compiler/history.cl > "$d/source.cl"
cat >> "$d/source.cl" <<'EOF'
intent PlanBounds() -> 0..0 {
    uses [UpdateSlot,StageWrite,UpdateCheck,NextUpdateCheck];
    ensures result==0;
}
proc planBounds implements PlanBounds {
    [updateSlot] assert updateSlot(1,0,1)==16 && updateSlot(1,1,1)==16;
    [updateSlot] assert updateSlot(1024,15,16)==16399 && updateSlot(1024,31,16)==16399;
    [] var indices[16]:0..32767=0;
    [] var rows[16]:0..32767=0;
    [stageWrite,indices,rows] var single=stageWrite(indices,rows,0,1,0,33,32767);
    [single,indices,rows] assert single==2 && indices[0]==33 && rows[0]==32767;
    [stageWrite,indices,rows] var before=stageWrite(indices,rows,14,16,65472,41,43);
    [stageWrite,indices,rows] var last=stageWrite(indices,rows,15,16,65472,32767,33);
    [before,last] assert before==15 && last==16;
    [indices,rows] assert indices[15]==32767 && rows[15]==33 && indices[14]==41 && rows[14]==43;
    [indices,rows] assert indices[0]==33 && rows[0]==32767;
    [stageWrite,indices,rows] var exit=stageWrite(indices,rows,15,16,0,40,50);
    [exit] assert exit==32;
    [updateCheck] assert updateCheck(1,1,0,1)==16;
    [nextUpdateCheck] assert nextUpdateCheck(1,0)==32;
    [updateCheck] assert updateCheck(1024,15,14,16)==16399 && updateCheck(1024,16,0,16)==16384;
    [updateCheck] assert updateCheck(1024,16,15,16)==16399;
    [nextUpdateCheck] assert nextUpdateCheck(15,14)==256 && nextUpdateCheck(16,14)==271 && nextUpdateCheck(16,15)==272;
    [] return 0;
}
EOF
check "$d/source.cl"
reject 's/if (pass >= total)/if (pass > total)/' 'output-range updatePosition'
reject 's/= owner\*16+position;/= owner*16+position+1;/' 'output-range updateRow'
reject '/^proc updateSlot /,/^}/s/return updateRow(owner,position);/return updateRow(owner,position%8);/' 'proof-required UpdateSlot'
reject '/^proc stageWrite /,/^}/s/= valueId;/= valueId-1;/' 'update-value values'
reject 's/frame==0 && position+1==total/frame!=0 \&\& position+1==total/' 'proof-required StageWrite'
reject 's/var position = groupId == total ? priorId : groupId;/var position = groupId == total ? priorId : priorId;/' 'proof-required UpdateCheck'
reject 's/return groupId\*16+(priorId+1);/return groupId*16+(priorId+2);/' 'proof-required NextUpdateCheck'
echo 'Staging, publication and matching contracts passed'

cp tests/write_cycle.cl "$d/source.cl"
check "$d/source.cl"
reject 's/updates data\[15\]/updates data[14]/' 'update-overlap data'
reject '/\[data\] data\[15\]=data\[14\];/d' 'update-required data'
reject '/updates data\[15\]/p' 'update-limit Rotate'
reject 's/\[data\] data\[15\]=data\[14\];/[data] data[15]=data[13];/' 'update-value data'
reject 's/updates window\[1\]=window\[16\];/updates window[1]=window[15];/' 'update-value window'
reject 's/updates table\[flag\[0\]\]/updates table[1-flag[0]]/' 'update-index table'
reject 's/=table\[1-flag\[0\]\];/=table[flag[0]];/' 'update-value table'
echo 'Sixteen reversed writes and cross-argument entry indices passed'
if [ "${2:-}" = --run ]; then
    for entry in cycle choose; do
        PATH='' "$seed" build "$d/source.cl" "$entry" --strict -o "$d/$entry"
    done
    for value in 0 47 100; do
        test "$(PATH='' "$d/cycle" "$value")" = "$value"
    done
    test "$(PATH='' "$d/choose" 0)" = 173
    test "$(PATH='' "$d/choose" 1)" = 21
    echo 'Native results matched both entry contracts'
fi
