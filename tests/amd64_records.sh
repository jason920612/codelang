#!/bin/sh
# Nominal record parameters, explicit field dependencies and direct AMD64 calls.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
reject() {
    message=$1
    shift
    status=0
    native "$seed" "$@" >"$work/out" 2>"$work/error" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$message" "$work/error"; then
        cat "$work/error" >&2
        echo "Expected $message, got exit $status" >&2
        exit 1
    fi
    test ! -s "$work/out"
    test ! -e "$work/rejected"
}
project=examples/parcel.clproj
native "$seed" records "$project" --separate > "$work/fields"
cmp examples/parcel.records.json "$work/fields"
native "$seed" contracts "$project" > "$work/contracts"
native "$seed" context "$project" --links --require-records "$work/fields" > "$work/project"
grep -Fq "\"recordFields\":$(cat "$work/fields")" "$work/project"
native "$seed" context "$project" receive item.label --links > "$work/label"
grep -Fq '"matches":[1]' "$work/label"
grep -Fq '"depends":["available","item.label","item.units"]' "$work/label"
grep -Fq '"callee":"available","builtin":false,"parameters":[{"binding":1,"name":"box.label"' "$work/label"
native "$seed" context "$project" receive shelf.stock --links > "$work/stock"
grep -Fq '"targets":[3]' "$work/stock"
grep -Fq '"binding":3,"access":"write"' "$work/stock"
reject 'unknown-variable item.price' context "$project" receive item.price --links
reject record-manifest-required graph "$project"
native "$seed" build "$project" receive --strict -o "$work/flat"
native "$seed" build "$project" receive --module Desk --separate \
    --require-records "$work/fields" --require-contracts "$work/contracts" -o "$work/batch"
for image in flat batch; do
    test "$(native "$work/$image" carton 7 20 9)" = '7 27 9'
    test "$(native "$work/$image" '' 7 20 9)" = '0 20 9'
    test "$(native "$work/$image" 'item.units' 50 50 100)" = '50 100 100'
done

cp examples/parcel_rules.cl "$work/"
app=$work/parcel.clproj
cp "$project" "$app"
bad() {
    sed "$2" examples/parcel.cl > "$work/parcel.cl"
    reject "$1" build "$app" receive --separate -o "$work/rejected"
}
bad 'missing-dependency item.units' 's/available,item.label,item.units/available,item.label/'
bad 'missing-dependency item.label' 's/available,item.label,item.units/available,item/'
bad 'record-argument available' 's/Parcel{item}/item.label,item.units/'
bad 'record-binding item' 's/item:Parcel/item:Parcel,item:Shelf/'
bad 'record-reference item' 's/item:Parcel/item.label:string,item.units:0..50 @Pieces/'
bad 'update-index' 's/updates shelf.stock\[Bin.Front\]/updates shelf.stock[Bin.Back]/'
bad 'update-value' 's/+accepted;/+0;/;s/shelf.stock,accepted/shelf.stock/'
bad 'record-binding item' 's/item:Parcel/item:Parcel,item:0..1/'
bad 'record-binding item' 's/item:Parcel/item:0..1,item:Parcel/'
cp examples/parcel.cl "$work/"
for line in 'record Empty();' 'record Many(x:string,x:0..1);' 'record Bin(v:0..1);' \
            'record Wrong(n:0..2 @Bin);' 'record Bad(v:1..0);'; do
    cp "$project" "$app"
    echo "$line" >> "$app"
    reject '' check "$app"
done
# Unused records must be validated independently of manifest order.
sed '/^enum Bin/i record Wrong(n:0..2 @Bin);' "$project" > "$app"
reject 'enum-range Bin' check "$app"
# A whole-program rename preserves runtime behavior, but changes the record lock.
for file in parcel.clproj parcel.cl parcel_rules.cl; do
    sed 's/Parcel/Shipment/g' "examples/$file" > "$work/$file"
done
native "$seed" check "$app" --require-contracts "$work/contracts" --separate > "$work/out"
reject record-mismatch build "$app" receive --require-records "$work/fields" -o "$work/rejected"

# A projection may borrow a writable field. Both the target and the
# caller retain the same update obligation, including the unchanged cell.
cat > "$work/write.cl" <<'EOF'
intent Stamp(x:Row) -> 0..9 {
    uses [];
    updates x.cells[0] = x.code;
    ensures result==x.code;
}
proc stamp implements Stamp {
    [x.cells,x.code] x.cells[0] = x.code;
    [x.code] return x.code;
}
intent Forward(y:Row) -> 0..9 {
    uses [Stamp];
    updates y.cells[0] = y.code;
    ensures result==y.code;
}
proc forward implements Forward {
    [stamp,y.cells,y.code] var n = stamp(Row{y});
    [n] return n;
}
EOF
echo 'project ["write.cl"]; record Row(cells[2]:0..9,code:0..9);' > "$app"
native "$seed" build "$app" forward --strict -o "$work/mutable"
test "$(native "$work/mutable" 1 2 7)" = '7 7 2'
native "$seed" context "$app" forward y.cells --links > "$work/map"
grep -Fq '"name":"x.cells","access":"readwrite"' "$work/map"
sed 's/y:Row/y:"Row"/' "$work/write.cl" > "$work/quoted.cl"
echo 'project ["quoted.cl"]; record Row(cells[2]:0..9,code:0..9);' > "$app"
reject '' check "$app"

# Equal ranges must not mask a permutation. The implementation precedes
# its declaration to exercise deferred validation of a requested type.
cat > "$work/provider.cl" <<'EOF'
intent Fold(z:Pair) -> 0..99 { uses []; ensures result==z.left*10+z.right; }
fn fold implements Fold { return [z.left,z.right] = z.left*10+z.right; }
EOF
cat > "$work/source" <<'EOF'
fn pack implements Pack { return [fold,a.left,a.right] = fold(Pair{a}); }
intent Pack(a:Pair) -> 0..99 { uses [Fold]; ensures result==a.left*10+a.right; }
EOF
cat > "$work/original" <<'EOF'
project modules [
    Rules "provider.cl" uses [] exports [fold],
    Client "client.cl" uses [Rules] exports [pack]
];
record Pair(left:0..9,right:0..9);
record Reversed(right:0..9,left:0..9);
EOF
cp "$work/original" "$app"
cp "$work/source" "$work/client.cl"
sed 's/z:Pair/z:Reversed/' "$work/provider.cl" > "$work/bad"
cp "$work/provider.cl" "$work/good"
cp "$work/bad" "$work/provider.cl"
reject 'record-argument fold' check "$app"
cp "$work/good" "$work/provider.cl"
sed 's/fold,a.left,a.right/fold,Pair{a}/' "$work/source" > "$work/client.cl"
reject 'missing-dependency' check "$app"
sed 's/fold,a.left,a.right/Pair{a},fold/' "$work/source" > "$work/client.cl"
reject 'expected' check "$app"
mkfifo "$work/request" "$work/reply"
round() {
    while IFS= read -r line <&4; do
        case "$line" in
          native*) test "$line" = "native compiled=$1 code_hits=$2" || { echo "$line" >&2; return 1; } ;;
          incremental*) case "$line" in "incremental verified=$1 proof_hits=$2 "*) return 0 ;; esac ;;
          *) echo "$line" >&2 ;;
        esac
    done
    return 1
}
# Check both whole records and a projection whose implementation
# precedes the declaration. A changed child type must invalidate a
# warm build even if every expanded field and every source file match.
sed 's/a:Pair/a:Box/;s/a\./a.info./g;s/Pair{a}/Pair{a.info}/' \
    "$work/source" > "$work/nested-client"
cp "$work/original" "$work/nested-app"
echo 'record Box(info:Pair);' >> "$work/nested-app"
for mode in ordinary separate nested nested-separate; do
    case "$mode" in *separate) set -- --separate ;; *) set -- ;; esac
    case "$mode" in
      nested*) base=$work/nested-app; client=$work/nested-client ;;
      *) base=$work/original; client=$work/source ;;
    esac
    cp "$base" "$app"
    cp "$client" "$work/client.cl"
    native "$seed" build "$app" pack "$@" --incremental -o "$work/first" \
        <"$work/request" 2>"$work/reply" &
    pid=$!
    exec 3>"$work/request" 4<"$work/reply"
    round 2 0
    test "$(native "$work/first" 1 2)" = 12
    printf '%s\n' "$work/same" >&3
    round 0 2
    cmp "$work/first" "$work/same"
    sed 's/Pair(left:0..9,right:0..9)/Pair(right:0..9,left:0..9)/' "$base" > "$app"
    printf '%s\n' "$work/changed" >&3
    round 2 0
    test "$(native "$work/changed" 1 2)" = 21
    native "$seed" build "$app" pack "$@" -o "$work/fresh"
    cmp "$work/fresh" "$work/changed"
    case "$mode" in
      nested*)
        sed 's/info:Pair/info:Reversed/' "$app" > "$work/wrong"
        cp "$work/wrong" "$app"
        error='record-binding a.info' ;;
      *)
        sed 's/Pair{a}/Reversed{a}/' "$work/source" > "$work/client.cl"
        error='record-binding a' ;;
    esac
    printf '%s\n' "$work/rejected" >&3
    exec 3>&-
    cat <&4 > "$work/error"
    exec 4<&-
    status=0
    wait "$pid" || status=$?
    test "$status" = 1
    grep -Fq "$error" "$work/error"
    test ! -e "$work/rejected"
    rm "$work/first" "$work/same" "$work/changed" "$work/fresh"
done
echo 'AMD64 record binding, updates and incremental checks passed'

# The event and record locks describe the same flattened bindings.
sample=examples/admission.clproj
native "$seed" events "$sample" > "$work/service"
grep -Fq '"parameter":"input.line","status":"input.status"' "$work/service"
grep -Fq '"invariant":["state.count","state.capacity"]' "$work/service"
grep -Fq '"updates":"state.count"' "$work/service"
native "$seed" records "$sample" --separate > "$work/types"
native "$seed" context "$sample" --links --require-records "$work/types" \
    --require-events "$work/service" > "$work/graph"
grep -Fq "\"recordFields\":$(cat "$work/types")" "$work/graph"
native "$seed" context "$sample" admit input.status --links > "$work/refs"
grep -Fq '"matches":[4]' "$work/refs"
native "$seed" build "$sample" admit --module Gate --separate --require-events "$work/service" \
    --require-records "$work/types" -o "$work/gate"
printf 'enter\nskip\nenter\r\nenter\n' | native "$work/gate" 1 3 > "$work/out"
printf '2\n2\n3\n3\n3\n' | cmp - "$work/out"
status=0
native "$work/gate" 4 3 </dev/null > "$work/out" || status=$?
test "$status" = 2
test ! -s "$work/out"
status=0
printf 'enter\nenter' | native "$work/gate" 0 3 > "$work/out" || status=$?
test "$status" = 2
printf '1\n-1\n' | cmp - "$work/out"

# The manifest does not have to put types before the handler.
app=$work/gate.clproj
cp examples/admission.cl "$work/"
sed '2,3d' "$sample" > "$app"
reject 'record boundary' build "$app" admit --events -o "$work/rejected"
sed -n '2,3p' "$sample" >> "$app"
native "$seed" build "$app" admit --separate --require-events "$work/service" -o "$work/reordered"
cmp "$work/gate" "$work/reordered"
event_bad() {
    sed "$2" "$sample" > "$app"
    reject "$1" build "$app" admit --separate -o "$work/rejected"
}
event_bad 'missing-dependency state.capacity' 's/, state.capacity//'
event_bad 'missing-dependency state.count' 's/state.count,/state,/'
event_bad 'duplicate state.count' 's/state.capacity/state.count/'
event_bad 'unused-dependency input.line' 's/state.capacity/state.capacity, input.line/'
event_bad 'event-parameter' 's/input.line, input.status/input.status/'
event_bad 'event-parameter' 's/input.line, input.status/input.status, input.line/'
event_bad 'event-parameter' 's/input.status/input.unknown/'
event_bad 'event-parameter' 's/Request(line/Request(extra:0..1, line/'
event_bad 'event-parameter' 's/@InputStatus/@Other/'
event_bad 'event-enum Line' 's/Line, End/End, Line/'
event_bad 'expected' 's/input.line/"input".line/'
event_bad 'event-parameter input.line.extra' 's/input.line/input.line.extra/'
event_bad 'expected' 's/Line, End/Line.Dot, End/'
event_bad 'expected' 's/exports \[admit\]/exports [admit.fake]/'
event_bad 'expected' 's/reads \[stdin\]/reads [stdin.fake]/'
cp "$sample" "$app"
sed 's/requires state/requires input.status==InputStatus.Line \&\& state/' \
    examples/admission.cl > "$work/admission.cl"
reject event-input-invariant check "$app"
# The weakened bounds satisfy the isolated update and output contracts
# but would let a full gate admit another person.
sed -e 's/<state.capacity/<1000000/g' -e 's/count,state.capacity/count/' \
    examples/admission.cl > "$work/admission.cl"
sed '2,3d' "$sample" > "$work/plain.clproj"
native "$seed" check "$work/plain.clproj" > "$work/out"
reject 'event-invariant Admit' check "$app" --separate
cp examples/admission.cl "$work/admission.cl"
# A new type name changes only the record lock. Reordering the invariant
# in the manifest changes only the event lock.
sed 's/Request/Message/g' "$sample" > "$app"
sed 's/Request/Message/g' examples/admission.cl > "$work/admission.cl"
native "$seed" check "$app" --require-events "$work/service" > "$work/out"
reject record-mismatch build "$app" admit --require-records "$work/types" -o "$work/rejected"
cp examples/admission.cl "$work/admission.cl"
sed 's/state.count, state.capacity/state.capacity, state.count/' "$sample" > "$app"
native "$seed" check "$app" --require-records "$work/types" > "$work/out"
reject event-mismatch build "$app" admit --require-events "$work/service" -o "$work/rejected"

# Each of two separate parameters may also be a whole record.
sed -e 's/Request(line:string, status/Request(line:string); record Kind(status/' \
    -e 's/input.status/tag.status/g' "$sample" > "$app"
sed -e 's/input:Request/input:Request, tag:Kind/' -e 's/input.status/tag.status/g' \
    examples/admission.cl > "$work/admission.cl"
native "$seed" build "$app" admit -o "$work/whole"
printf 'enter\n' | native "$work/whole" 0 1 > "$work/out"
printf '1\n1\n' | cmp - "$work/out"
cp examples/admission.cl "$work/admission.cl"

# A complete one-field record works as a single event, including the
# longest legal qualified name. Contextual dots never join quoted text.
name=$(printf '%058d' 0 | tr 0 x)
cat > "$work/read.cl" <<EOF
intent Read($name:One) -> 0..9 { uses []; ensures result==$name.code; }
fn readOne implements Read { return [$name.code] = $name.code; }
EOF
cat > "$app" <<EOF
project ["read.cl"];
record One(code:0..9);
events readOne($name . code) reads [stdin] writes [stdout] invariant [];
EOF
native "$seed" build "$app" readOne -o "$work/single"
test "$(printf '9\n' | native "$work/single")" = 9
sed 's/ . code/ . extra/' "$app" > "$work/long.clproj"
reject record-field-limit check "$work/long.clproj"

# A warm hit must still bind the event to the exact current field list.
for mode in ordinary separate; do
    if [ "$mode" = ordinary ]; then set --; else set -- --separate; fi
    cp "$sample" "$app"
    native "$seed" build "$app" admit "$@" --incremental -o "$work/cold" \
        <"$work/request" 2>"$work/reply" &
    pid=$!
    exec 3>"$work/request" 4<"$work/reply"
    round 1 0
    printf '%s\n' "$work/warm" >&3
    round 0 1
    if [ "$mode" = separate ]; then cmp "$work/gate" "$work/cold"; fi
    cmp "$work/cold" "$work/warm"
    if [ "$mode" = ordinary ]; then
        sed 's/, state.capacity//' "$sample" > "$app"
        error='missing-dependency state.capacity'
    else
        sed 's/input.line, input.status/input.status/' "$sample" > "$app"
        error='event-parameter'
    fi
    printf '%s\n' "$work/rejected" >&3
    exec 3>&-
    cat <&4 > "$work/error"
    exec 4<&-
    status=0
    wait "$pid" || status=$?
    test "$status" = 1
    grep -Fq "$error" "$work/error"
    test ! -e "$work/rejected"
    rm "$work/cold" "$work/warm"
done
echo 'AMD64 record event fields, parameter boundaries and warm checks passed'

# A three-level parameter crosses a module boundary as two projections.
# The array is writable only at the contracted index.
sample=examples/shipment.clproj
native "$seed" records "$sample" --separate > "$work/nested"
cmp examples/shipment.records.json "$work/nested"
native "$seed" context "$sample" --links --require-records "$work/nested" > "$work/all"
grep -Fq "\"recordFields\":$(cat "$work/nested")" "$work/all"
native "$seed" context "$sample" unload job.cargo.box.units --links > "$work/leaf"
grep -Fq '"matches":[2]' "$work/leaf"
grep -Fq '"name":"shelf.stock","access":"readwrite"' "$work/leaf"
native "$seed" build "$sample" unload --strict --separate --module Warehouse \
    --require-records "$work/nested" -o "$work/ship"
test "$(native "$work/ship" box 6 7 8)" = '6 13 8'
test "$(native "$work/ship" '' 6 7 8)" = '0 7 8'
native "$seed" contracts "$sample" > "$work/ship-lock"
cp examples/parcel.cl examples/parcel_rules.cl examples/shipment.cl "$work/"
sed 's/Cargo/Freight/g' "$sample" > "$app"
native "$seed" check "$app" --require-contracts "$work/ship-lock" > "$work/out"
reject record-mismatch check "$app" --require-records "$work/nested"
sed 's/box:Parcel/box:Twin/' "$sample" > "$app"
echo 'record Twin(label:string, units:0..50 @Pieces);' >> "$app"
reject 'record-binding job.cargo.box' build "$app" unload --separate -o "$work/rejected"
cp "$sample" "$app"
sed 's/,job.cargo.box.units,/,job.cargo.box,/' examples/shipment.cl > "$work/shipment.cl"
reject 'missing-dependency job.cargo.box.units' check "$app"
sed 's/Parcel{job.cargo.box}/Parcel{job.cargo.box./' examples/shipment.cl > "$work/shipment.cl"
reject 'record-projection Parcel' check "$app"
cp examples/shipment.cl "$work/"
invalid_type() {
    cp "$sample" "$app"
    echo "$2" >> "$app"
    reject "$1" build "$app" unload -o "$work/rejected"
}
invalid_type 'record-type Unknown' 'record Broken(a:Unknown);'
invalid_type 'record-cycle' 'record Loop(a:Loop);'
invalid_type 'record-cycle' 'record First(a:Second); record Second(b:First);'
invalid_type 'duplicate-field a' 'record Repeated(a:Parcel,a:Shelf);'
invalid_type 'arity' 'record Large(a:Shipment,b:Shipment,c:Shipment);'
invalid_type 'arity' 'record Large(a:Shelf,b:Shelf,c:Shelf,d:Shelf,e:Shelf,f:Shelf,g:Shelf,h:Shelf,i:Shelf);'
invalid_type 'record-syntax' 'record Broken(a:Shelf,b:",");'

# T{x}.p.q and T{x.p}.q must not share a descriptor.
cat > "$work/view.cl" <<'EOF'
intent View(x:T) -> 0..99 { uses []; ensures result==x.p.q*10+x.q; }
fn view implements View { return [x.p.q,x.q] = x.p.q*10+x.q; }
fn wrap implements Wrap { return [view,x.p.p.q,x.p.q] = view(T{x.p}); }
intent Wrap(x:W) -> 0..99 { uses [View]; ensures result==x.p.p.q*10+x.p.q; }
EOF
echo 'project ["view.cl"]; record T(p:R,q:0..9); record W(p:T); record R(q:0..9);' > "$app"
native "$seed" build "$app" wrap -o "$work/deep"
test "$(native "$work/deep" 1 2)" = 12

# The qualified name limit includes the root and every separator.
echo 'project ["leaf.cl"];' > "$app"
path=x
i=1
while [ "$i" -lt 31 ]; do
    echo "record T$i(a:T$((i+1)));" >> "$app"
    i=$((i+1))
    path=$path.a
done
echo 'record T31(a:0..9);' >> "$app"
cat > "$work/leaf.cl" <<EOF
intent Leaf(x:T1) -> 0..9 { uses []; ensures result==$path.a; }
fn leaf implements Leaf { return [$path.a] = $path.a; }
EOF
native "$seed" build "$app" leaf -o "$work/max"
test "$(native "$work/max" 9)" = 9
sed 's/(x:T1)/(xx:T1)/' "$work/leaf.cl" > "$work/long-leaf.cl"
sed 's/"leaf.cl"/"long-leaf.cl"/' "$app" > "$work/over.clproj"
reject record-field-limit check "$work/over.clproj"

# Event fields must consume the whole outer parameter, including when
# the request itself begins with a text and status pair.
sed 's/state\./state.gate./g;s/input\./input.req./g' examples/admission.clproj > "$app"
echo 'record State(gate:GateState); record Envelope(req:Request);' >> "$app"
sed 's/state\./state.gate./g;s/input\./input.req./g;s/state:GateState/state:State/;s/input:Request/input:Envelope/' \
    examples/admission.cl > "$work/admission.cl"
native "$seed" build "$app" admit --separate -o "$work/nested-gate"
printf 'enter\nenter\n' | native "$work/nested-gate" 1 2 > "$work/out"
printf '2\n2\n2\n' | cmp - "$work/out"
sed 's/Envelope(req/Envelope(header:0..1,req/' "$app" > "$work/split.clproj"
reject event-parameter build "$work/split.clproj" admit -o "$work/rejected"
echo 'AMD64 nested record fields, child projections and events passed'
