#!/bin/sh
# Compare the two signed history tags, their independent limits and the
# budget guard. Pass --each for compilers supporting whole-slice writes.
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
sed -n '/^intent RegionParent</,/^}/p; /^fn regionParent /,/^}/p; /^intent MaskMatch</,/^}/p; /^proc maskMatch /,/^}/p' compiler/loops.cl >> "$d/source.cl"
sed -n '/^intent HistoryPrevious</,/^}/p; /^fn historyPrevious /,/^}/p' compiler/history.cl >> "$d/source.cl"
awk '/^intent HistoryWindow\(/ { active=1 }
     active { print }
     /^proc historyParent / { last=1 }
     last && /^}/ { exit }' compiler/history.cl >> "$d/source.cl"
cat >> "$d/source.cl" <<'EOF'
intent MixedHistory<i64>() -> 0..0 {
    uses [WalkStep, HistoryParent, MaskMatch];
    ensures result == 0;
}
proc mixedHistory implements MixedHistory {
    [] var counts[3]: 0..32767 = 0;
    [counts] counts[0] = 8191;
    [counts] counts[1] = 32767;
    [] var spent[1]: 0..1000000 = 0;
    [walkStep,spent,counts] var store = walkStep(spent,-1,counts,32767);
    [store] assert store == 268435454;
    [walkStep,spent,counts,store] var mask = walkStep(spent,store,counts,-8191);
    [mask] assert mask == 268402686;
    [walkStep,spent,counts,mask] var again = walkStep(spent,mask,counts,32767);
    [again] assert again == -1;
    [walkStep,spent,counts,mask] var older = walkStep(spent,mask,counts,1);
    [older] assert older == 268369920;
    [walkStep,spent,counts,older] var usedMask = walkStep(spent,older,counts,-8191);
    [usedMask] assert usedMask == -1;
    [walkStep,spent,counts,older] var last = walkStep(spent,older,counts,-1);
    [last] assert last == 0;
    [walkStep,spent,counts,last] var repeated = walkStep(spent,last,counts,1);
    [repeated] assert repeated == -1;
    [spent] assert spent[0] == 7;
    [spent] spent[0] = 1000000;
    [walkStep,spent,counts] var denied = walkStep(spent,-1,counts,1);
    [denied,spent] assert denied == -1 && spent[0] == 1000000;
    [historyParent] assert historyParent(1,2199023255552) == -14336;
    [historyParent] assert historyParent(-1,2199023255552) == -16383;
    [maskMatch] assert maskMatch(0,0,2199025352706) == 0;
    [maskMatch] assert maskMatch(1,1,2199025352706) == -1;
    [maskMatch] assert maskMatch(2,2,2199025352706) == 0;
    [] return 0;
}
EOF
check "$d/source.cl"
reject 's/head > writes/head >= writes/' 'proof-required TakeHistory'
reject 's/-head > regions/-head >= regions/' 'proof-required TakeHistory'
reject 's/chargeSteps(meter,1)/chargeSteps(meter,0)/' 'update-value meter'
reject 's/\[takeHistory,meter,prior,head\]/[takeHistory,meter,prior,head,counts]/;s/prior%32768,head);/counts[1],head);/' 'proof-required WalkStep'
reject 's/\[takeHistory,meter,prior,head\]/[takeHistory,meter,prior,head,counts]/;s/prior\/32768,prior%32768,head);/counts[0],prior%32768,head);/' 'proof-required WalkStep'
reject 's/right < span\/2097152/right <= span\/2097152/' 'proof-required MaskMatch'
reject 's/again == -1/again == 0/' 'assertion proof required'
reject 's/usedMask == -1/usedMask == 0/' 'assertion proof required'

# The second loop and a disjoint write separate the read from the first
# loop. The saved value belongs to the version before the final overwrite.
cat > "$d/source.cl" <<'EOF'
intent Preserved(n: 0..6, index: 0..3, value: 1..9) -> 0..9 {
    uses [];
    ensures result == (index == 1 ? value : 0);
}
proc preserved implements Preserved {
    [] var cells[4]: 0..9 = 0;
    [cells,value] cells[1] = value;
    [n] var a: 0..6 = n;
    [a] while (a > 0)
        invariant [a] a >= 0;
        decreases [a] a;
    {
        [cells] cells[0] = 2;
        [a] a = a-1;
    }
    [cells] cells[2] = 3;
    [n] var b: 0..6 = n;
    [b] while (b > 0)
        invariant [b] b >= 0;
        decreases [b] b;
    {
        [cells] cells[3] = 5;
        [b] b = b-1;
    }
    [cells,index] var saved = cells[index];
    [cells] cells[1] = 0;
    [index] if (index == 1) { [saved] return saved; }
    [] return 0;
}
EOF
check "$d/source.cl"
reject 's/cells\[0\] = 2/cells[1] = 2/' 'proof-required Preserved'
reject 's/cells\[3\] = 5/cells[1] = 5/' 'proof-required Preserved'
echo 'Alternating store and loop histories, terminal slots and meter passed'

if [ "${2:-}" = --each ]; then
    sed -n '1,/^proc reflect /p; /^proc reflect /,/^}/ { /^proc reflect /!p; }' examples/dynamic_views.cl > "$d/source.cl"
    cat >> "$d/source.cl" <<'EOF'
intent Repeated(value: 0..100, n: 1..2, m: 2..4) -> 0..100 {
    uses [Reflect];
    ensures result == value;
}
proc repeated implements Repeated {
    [] var cells[4]: 0..100 = 0;
    [cells,value] cells[1] = value;
    [reflect,cells,n] var first = reflect(n,cells[1,n]);
    [cells] cells[0] = 10;
    [reflect,cells,m] var second = reflect(m,cells[0,m]);
    [cells] return cells[1];
}
EOF
    check "$d/source.cl"
    reject 's/reflect(n,cells\[1,n\])/reflect(n,cells[2,n])/' 'proof-required Repeated'
    echo 'Nested element transforms inherited the read window'
fi
