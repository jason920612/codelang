#!/bin/sh
# Verify the step ledger with real proofs, not a mock cache or scheduler.
set -eu
seed=${1:-./clself}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
fail_with() {
    expected=$1
    shift
    status=0
    native "$seed" "$@" > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != "$expected" ]; then
        tail -n 5 "$work/err" >&2
        echo "Expected $expected, got $status" >&2
        exit 1
    fi
}
for n in 0 01 1000001 -1 10x 99999999999999999999; do
    fail_with 2 check examples/square.cl --proof-steps "$n"
done
fail_with 2 check examples/square.cl --proof-steps 1 --proof-steps 2
fail_with 2 check examples/square.cl --proof-costs --proof-costs
fail_with 2 graph examples/square.cl --proof-costs
fail_with 2 check examples/square.cl --proof-steps

# Check the two published update contracts together, including rejection.
sed -n '/^intent FirstBox</,/^}/p; /^proc firstBox /,/^}/p; /^intent SecondBox</,/^}/p; /^proc secondBox /,/^}/p' \
    compiler/machine/bookkeeping.cl > "$work/partition.cl"
cat >> "$work/partition.cl" <<'EOF'
// Prove the handoff without enumerating the signed 64-bit domain.
intent CoverSplit<i64>(floor: -9223372036854775808..9223372036854775807,
                       original: -9223372036854775808..9223372036854775807,
                       point: -9223372036854775808..9223372036854775807,
                       length: 0..1024) -> 0..1 {
    uses [FirstBox,SecondBox];
    ensures result == (length == 0 && floor < point && point <= original ? 1 : 0);
}
proc coverSplit implements CoverSplit {
    [] var lower[1]: -9223372036854775808..9223372036854775807 = 0;
    [lower,floor] lower[0] = floor;
    [] var upper[1]: -9223372036854775808..9223372036854775807 = 0;
    [upper,original] upper[0] = original;
    [firstBox,upper,floor,point,length] var accepted = firstBox(upper,floor,point,length);
    [accepted] if (accepted == 0) {
        [upper,original] assert upper[0] == original;
        [] return 0;
    }
    [upper] var last = upper[0];
    [last,floor] assert floor <= last;
    [secondBox,lower,upper,original] var status = secondBox(lower,upper,original);
    [status,lower,upper,last,point,original] assert status == 0 && lower[0] == last + 1 &&
        lower[0] == point && lower[0] <= upper[0] && upper[0] == original;
    [] return 1;
}
EOF
native "$seed" check "$work/partition.cl" --strict > "$work/out"
sed 's/lower\[0\] == last + 1/lower[0] == last/' "$work/partition.cl" > "$work/bad.cl"
fail_with 1 check "$work/bad.cl" --strict
grep -Fq 'assertion proof required' "$work/err"

# A proof needs the split even when its native fragment can be reused.
sed -n '/^intent MachineSplitVisible/,/^}/p; /^fn mSplitVisible /,/^}/p' compiler/machine/emit.cl > "$work/keys.cl"
native "$seed" build "$work/keys.cl" mSplitVisible --strict -o "$work/visible"
for mode in 0 1 2 3 4 5; do
    case $mode in 0|1|4) visible=1 ;; *) visible=0 ;; esac
    test "$(native "$work/visible" "$mode" 65535)" = "$visible"
    test "$(native "$work/visible" "$mode" 0)" = 0
done
sed '/^fn mSplitVisible /,/^}/s/mode==5/mode==4/' "$work/keys.cl" > "$work/bad.cl"
fail_with 1 check "$work/bad.cl" --strict
grep -Eq '(postcondition|proof-required) MachineSplitVisible' "$work/err"

# Exhaust a real expression on its own line, without claiming a witness.
cat > "$work/value.cl" <<'EOF'
intent Value(x:0..9) -> 0..11 { uses []; ensures result==x+2; }
fn value implements Value {
    return [x] = x+2;
}
EOF
fail_with 1 diagnose "$work/value.cl" --strict --proof-costs --proof-steps 1
grep -Fq '"line":3},"code":"proof-budget","detail":"steps"' "$work/out"
grep -Fq 'function=value kind=failed steps=1 paths=1 used=1 limit=1 scope=project error=proof-budget' "$work/err"
! grep -q counterexample "$work/out"
sed 's/x+2;/x+1;/' "$work/value.cl" | sed '3s/x+1/x+2/' > "$work/bad.cl"
fail_with 1 diagnose "$work/bad.cl" --strict --proof-costs
grep -Fq '"code":"postcondition"' "$work/out"
grep -Fq '"counterexample":{"x":0}' "$work/out"
grep -Fq 'error=postcondition' "$work/err"

# Distinct thresholds leave other edges live but give a fresh literal
# no starting edge for the reverse scan. The old scan needed 255 steps.
cat > "$work/bucket.cl" <<'EOF'
intent Bucket(x:0..99) -> 0..4 {
    uses [];
    ensures result==(x<20 ? 0 : x<40 ? 1 : x<60 ? 2 : x<80 ? 3 : 4);
}
proc bucket implements Bucket {
    [x] if (x<20) { [] return 0; }
    [x] if (x<40) { [] return 1; }
    [x] if (x<60) { [] return 2; }
    [x] return x<80 ? 3 : 4;
}
EOF
native "$seed" check "$work/bucket.cl" --strict --proof-costs --proof-steps 240 > "$work/out" 2> "$work/err"
grep -Eq 'function=bucket kind=fresh steps=[0-9]+ paths=9 ' "$work/err"
sed 's/if (x<60)/if (x<61)/' "$work/bucket.cl" > "$work/bad.cl"
fail_with 1 diagnose "$work/bad.cl" --strict
grep -Eq '"code":"(postcondition|proof-required)"' "$work/out"

# These two equality chains need both search directions to bridge the gap.
# Each literal appears again in a different row. Cover both endpoint orders.
cat > "$work/gap.cl" <<'EOF'
intent Gap<i64>(a: -9223372036854775808..9223372036854775807,
        b: -9223372036854775808..9223372036854775807,
        x: -9223372036854775808..9223372036854775807,
        y: -9223372036854775808..9223372036854775807) -> 0..0 {
    uses [];
    ensures result == 0;
}
proc gap implements Gap {
    [a,b,x,y] if (a == x && b == y && x == -20 && 50 == y) {
        [a,b] assert a < b;
        [a,b] assert b > a;
        [a] assert a == -20;
        [b] assert b == 50;
    }
    [] return 0;
}
EOF
native "$seed" check "$work/gap.cl" --strict > "$work/out"
for change in 's/x == -20/x < -20/' 's/50 == y/50 <= y/' 's/b > a/b < a/'; do
    sed "$change" "$work/gap.cl" > "$work/bad.cl"
    fail_with 1 diagnose "$work/bad.cl" --strict
    grep -Fq '"code":"assertion"' "$work/out"
done
echo 'Constant comparisons and both order search directions passed'

# Compare the live guards with the inclusive bounds over the full input
# ranges. In particular, neither guard may be assumed as a precondition.
same_domain() {
    name=$1
    block=$(sed -n "/^intent $name[<(]/,/^}/p" "compiler/machine/$2.cl")
    signature=$(printf '%s\n' "$block" | sed 's/) ->.*/) -> 0..1 {/; /) ->/q')
    condition=$(printf '%s\n' "$block" | sed -n '/^    requires /,$p' |
        sed 's/^    requires //; /;$/ { s/;$//; q; }')
    test -n "$signature" && test -n "$condition" || exit 1
    cat >> "$work/domains.cl" <<EOF
$signature
    uses [];
    ensures result==($4 ? 1 : 0);
}
fn same$name implements $name {
    return [$3] = $condition ? 1 : 0;
}
EOF
}
same_domain CatalogStage modules tag,batch,before,last 'before<=last && tag[0]<=batch'
same_domain ModuleBrace modules level,opening,closing,position,stop \
    'opening!=closing && level<=position[0] && position[0]<stop'
same_domain MatchBranch modules path,half \
    '2*half<=path[2] && path[2]<=2*half+1 && path[1]<path[2] &&
     path[0]>=1 && path[0]+2*half<=16383 && path[0]+2*path[2]<=16385'
same_domain SourceAdvance modules progress,bytes,ch \
    'ch<0 || progress[1]<=progress[0] && progress[0]<bytes'
same_domain MachineMarker lowering record,place,bytes 'record%262144>=65536 && place+4<=bytes'
native "$seed" check "$work/domains.cl" --strict > "$work/out"
test "$(grep -c '^VERIFIED same' "$work/out")" = 5
# Excluding even widths must break the equality, even though every
# remaining width still describes a valid tree.
sed 's/2\*half<=path\[2\]/2*half<path[2]/' "$work/domains.cl" > "$work/bad.cl"
fail_with 1 check "$work/bad.cl" --strict
grep -Fq 'proof-required MatchBranch' "$work/err"
echo 'All five bootstrap guards preserve their full input domains'

# A three-literal dispatch needs one path per match plus the default.
# The contract repeats the tests with flipped operands and polarity.
cat > "$work/dispatch.cl" <<'EOF'
intent Dispatch(name:string) -> 0..3 {
    uses [];
    ensures result==(name=="mm" ? 1 : name=="aa" ? 2 : name=="zz" ? 3 : 0);
}
proc dispatch implements Dispatch {
    [name] if ("mm"==name) { [] return 1; }
    [name] if (name=="aa") { [] return 2; }
    [name] if ("zz"!=name) { [] return 0; }
    [] return 3;
}
EOF
native "$seed" check "$work/dispatch.cl" --strict --proof-costs --proof-steps 100 > "$work/out" 2> "$work/err"
grep -Eq 'function=dispatch kind=fresh steps=[0-9]+ paths=4 ' "$work/err"
sed 's/return 2;/return 1;/' "$work/dispatch.cl" > "$work/bad.cl"
fail_with 1 diagnose "$work/bad.cl" --strict
grep -Fq '"code":"proof-required"' "$work/out"
! grep -q counterexample "$work/out"
sed 's/return 0;/return 1;/' "$work/dispatch.cl" > "$work/bad.cl"
fail_with 1 diagnose "$work/bad.cl" --strict
grep -Fq '"counterexample":{"name":""}' "$work/out"

# A failed equality test implies neither lexicographic direction.
# Both mutations must be rejected, even after a replay of the same test.
cat > "$work/order.cl" <<'EOF'
intent Order(name:string) -> 0..2 {
    uses [];
    ensures result==(name=="mm" ? 0 : name<"mm" ? 1 : 2);
}
proc order implements Order {
    [name] if (name=="mm") { [] return 0; }
    [name] if (name<"mm") { [] return 1; }
    [] return 2;
}
EOF
native "$seed" check "$work/order.cl" --strict > "$work/out"
for change in 's/return 1;/return 2;/' 's/return 2;/return 1;/'; do
    sed "$change" "$work/order.cl" > "$work/bad.cl"
    fail_with 1 diagnose "$work/bad.cl" --strict
    grep -Fq '"code":"proof-required"' "$work/out"
done

# Two independently checked modules. Repeat a real, nontrivial contract
# under distinct names. The public call crosses the module boundary.
project="$work/p.clproj"
cat > "$project" <<'EOF'
project modules [
    Core "a.cl" uses [] exports [step],
    App "b.cl" uses [Core] exports [twice]
];
EOF
# Use the measured cost so a cheaper proof still crosses the project
# budget, while both module subtotals stay within it.
sed -n '/^intent ZeroMultiple</,/^}/p; /^fn zeroMultiple /,/^}/p' compiler/uniqueness.cl > "$work/scale.cl"
native "$seed" build "$work/scale.cl" zeroMultiple --strict --proof-costs -o "$work/scale" 2>"$work/scale.cost"
steps=$(awk '$3=="function=zeroMultiple" {split($5,s,"="); print s[2]}' "$work/scale.cost")
test "$steps" -gt 0
each=$((500000/steps+1))
count=$((2*each+2))

# Equal and opposite quotient errors or remainders in the same group
# must never cancel. Probe both sides of the four-coordinate split.
z='0 0 0 0'
m=18014398509481984
multiple() {
    want=$1
    shift
    got=$(native "$work/scale" "$@")
    if [ "$got" != "$want" ]; then
        echo "Expected $want for scale $*, got $got" >&2
        exit 1
    fi
}
for scale in 1 -1 "$m" "-$m"; do
    multiple 1 "$scale" $z "$scale" 0 0 0 $z 0 0 0 "$((-scale))" $z 1 0 0 0 $z 0 0 0 -1
    multiple 0 "$scale" $z $z $z $z $z 1 0 0 0 $z 0 0 0 -1
    multiple 0 "$scale" $z $z $z $z $z 1 -1 0 0 $z $z
done
multiple 0 2 1 0 0 -1 $z $z $z $z $z $z $z
multiple 0 -2 $z 1 0 0 0 $z 0 0 0 -1 $z $z $z $z
multiple 0 2 $z 1 0 0 0 $z $z $z 1 0 0 0 $z $z
j=0
while [ "$j" -lt 16 ]; do
    left=''
    right=''
    i=0
    while [ "$i" -lt 16 ]; do
        v=0
        if [ "$i" = "$j" ]; then v=$m; fi
        left="$left $v"
        right="$right $((-v))"
        i=$((i+1))
    done
    multiple 1 -1 $left $right
    multiple 0 1 $left $right
    multiple 0 -1 $left $left
    j=$((j+1))
done
sed '/^fn zeroMultiple /,$s/fact\[15\] \/ scale - wanted\[15\]/fact[15] \/ scale - wanted[14]/' "$work/scale.cl" > "$work/omitted.cl"
fail_with 1 check "$work/omitted.cl" --strict
grep -Fq 'proof-required ZeroMultiple' "$work/err"
echo 'Exact multiples, signed remainders and all 16 coefficient positions passed'

awk -v dir="$work" -v each="$each" '
    {body=body $0 "\n"}
    END {
        for (j=1;j<=2*each;j++) {
            dst=dir (j<=each ? "/a.cl" : "/b.cl")
            src=body
            gsub("ZeroMultiple","Rule" j,src)
            gsub("zeroMultiple","rule" j,src)
            printf "%s",src >dst
        }
    }
' "$work/scale.cl"
cat >> "$work/a.cl" <<'EOF'
intent Step(x:0..99) -> 1..100 { uses []; ensures result==x+1; }
fn step implements Step { return [x] = x+1; }
EOF
cat >> "$work/b.cl" <<'EOF'
intent Twice(x:0..98) -> 2..100 { uses [Step]; ensures result==x+2; }
fn twice implements Twice { return [x,step] = step(step(x)); }
EOF
fail_with 1 check "$project" --separate --proof-costs
grep -Fq 'scope=project error=proof-budget' "$work/err"
fail_with 1 check "$project" --proof-steps 1000000
grep -Fq proof-budget "$work/err"
native "$seed" build "$project" twice --separate --proof-steps 1000000 --proof-costs -o "$work/full" 2>"$work/full.cost"
test "$(native "$work/full" 37)" = 39
awk -v count="$count" '/^proof-cost / {
        split($5,cost,"="); split($7,used,"=")
        subtotal[$2]+=cost[2]
        if ($4!="kind=fresh" || $9!="scope=module" || used[2]!=subtotal[$2]) exit 1
        total+=cost[2]; n++
    }
    END {
        if (n!=count || total<=1000000 || subtotal["module=Core"]>1000000 || subtotal["module=App"]>1000000) exit 1
        print "Combined proof cost",total,"Core",subtotal["module=Core"],"App",subtotal["module=App"]
    }' "$work/full.cost"
printf '%s\n' "$work/warm" | native "$seed" build "$project" twice --separate --proof-steps 1000000 --proof-costs \
    --incremental -o "$work/cold" 2>"$work/session.cost"
grep -Fq "incremental verified=0 proof_hits=$count " "$work/session.cost"
grep ' kind=cache ' "$work/session.cost" | sed 's/kind=cache/kind=fresh/' > "$work/restored"
cmp "$work/full.cost" "$work/restored"
cmp "$work/full" "$work/cold"
cmp "$work/full" "$work/warm"

# A successful request publishes its complete snapshot. Changing a
# provider's contract invalidates that provider and its direct caller.
mkfifo "$work/request" "$work/reply"
read_round() {
    : > "$work/round"
    while IFS= read -r msg <&4; do
        printf '%s\n' "$msg" >> "$work/round"
        case $msg in
            "incremental verified=$1 proof_hits=$2 "*) return 0 ;;
            incremental*) break ;;
        esac
    done
    cat "$work/round" >&2
    return 1
}
rejected_round() {
    printf '%s\n' "$work/rejected" >&3
    exec 3>&-
    cat <&4 > "$work/refused"
    exec 4<&-
    status=0
    wait "$pid" || status=$?
    test "$status" = 1
    test ! -e "$work/rejected"
    grep -Fq "$1" "$work/refused"
}
sed '/^intent Forward/,$d' examples/updates.cl > "$work/a.cl"
sed -n '/^intent Forward/,$p' examples/updates.cl > "$work/b.cl"
printf '%s\n' 'project modules [A "a.cl" uses [] exports [replace], B "b.cl" uses [A] exports [localUpdate]];' > "$project"
native "$seed" build "$project" localUpdate --separate --proof-steps 200 --proof-costs --incremental \
    -o "$work/start" <"$work/request" 2>"$work/reply" &
pid=$!
exec 3>"$work/request" 4<"$work/reply"
read_round 3 0
sed 's/uses \[\];/uses []; requires position>=0;/' "$work/a.cl" > "$work/updated"
cp "$work/updated" "$work/a.cl"
printf '%s\n' "$work/changed" >&3
read_round 2 1
grep -Fq 'module=A function=replace kind=fresh' "$work/round"
grep -Fq 'module=B function=forward kind=fresh' "$work/round"
grep -Fq 'module=B function=localUpdate kind=cache' "$work/round"
native "$seed" build "$project" localUpdate --separate --proof-steps 200 -o "$work/check"
cmp "$work/check" "$work/changed"
test "$(native "$work/changed" 2 3 9)" = 12
# The changed write is legal in A, but violates Forward's write contract.
sed 's/data\[position\] = value;/data[position] = 0;/;s/\[data,position,value\]/[data,position]/' "$work/updated" > "$work/a.cl"
rejected_round 'update-value'
grep -Fq 'module=B function=forward kind=failed' "$work/refused"
fail_with 1 build "$project" localUpdate --separate --proof-steps 200 --proof-costs -o "$work/rejected"
grep -Fq 'update-value' "$work/err"
test ! -e "$work/rejected"

# Make the first function cost six steps instead of one. With an
# eight-step cap, the unchanged caller-independent three-step proof no
# longer fits. Neither a warm hit nor a cold proof may publish an image.
cat > "$work/pair.cl" <<'EOF'
intent First(x:0..7) -> 0..7 { uses []; ensures result==x; }
fn first implements First { return [x] = x; }
intent Later(x:0..7) -> 0..11 { uses []; ensures result==x+3; }
fn later implements Later { return [x] = x+3; }
EOF
native "$seed" build "$work/pair.cl" later --strict --proof-steps 8 --proof-costs --incremental \
    -o "$work/ok" <"$work/request" 2>"$work/reply" &
pid=$!
exec 3>"$work/request" 4<"$work/reply"
read_round 2 0
sed 's/= x;/= x+0;/' "$work/pair.cl" > "$work/new"
mv "$work/new" "$work/pair.cl"
rejected_round 'proof-budget cached steps'
grep -Fq 'function=later kind=cache-denied steps=0 paths=0 used=6 limit=8 scope=project error=proof-budget required=3' "$work/refused"
fail_with 1 build "$work/pair.cl" later --strict --proof-steps 8 --proof-costs -o "$work/rejected"
grep -Fq 'function=later kind=failed steps=2 paths=1 used=8 limit=8 scope=project error=proof-budget' "$work/err"
test ! -e "$work/rejected"
native "$seed" check "$work/pair.cl" --strict --proof-steps 9 > "$work/exact"

# A proof split changes the step ledger, even though its two exhaustive
# subdomains must still compile to the same program. A bad split must
# fail even immediately after a cache hit.
sed -n '/^intent MachineTextPacket/,/^}/p; /^fn mTextPacket /,/^}/p' compiler/machine/images.cl > "$work/current"
sed 's/split first at 4093/split platform at 2/' "$work/current" > "$work/text.cl"
native "$seed" build "$work/text.cl" mTextPacket --strict --proof-costs --incremental \
    -o "$work/platform" <"$work/request" 2>"$work/reply" &
pid=$!
exec 3>"$work/request" 4<"$work/reply"
read_round 1 0
baseline=$(awk '$3=="function=mTextPacket" {split($5,x,"=");print x[2]}' "$work/round")
cp "$work/current" "$work/text.cl"
printf '%s\n' "$work/offset" >&3
read_round 1 0
grep 'function=mTextPacket kind=fresh' "$work/round" > "$work/offset.cost"
grep -Fxq 'native compiled=0 code_hits=1' "$work/round"
actual=$(awk '{split($5,x,"=");print x[2]}' "$work/offset.cost")
test "$actual" -lt "$baseline"
cmp "$work/platform" "$work/offset"
printf '%s\n' "$work/reused" >&3
read_round 0 1
grep 'function=mTextPacket kind=cache' "$work/round" | sed 's/kind=cache/kind=fresh/' | cmp - "$work/offset.cost"
cmp "$work/offset" "$work/reused"
sed 's/split first at 4093/split first at 4097/' "$work/current" > "$work/text.cl"
rejected_round 'invalid-proof first'
native "$seed" check "$work/current" --strict --proof-steps "$actual" > "$work/exact"
fail_with 1 check "$work/current" --strict --proof-steps "$((actual-1))"
grep -Fq 'proof-budget' "$work/err"
echo 'AMD64 proof cost, module budget and cache accounting passed'
