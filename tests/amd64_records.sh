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
for mode in ordinary separate; do
    if [ "$mode" = ordinary ]; then set --; else set -- --separate; fi
    cp "$work/original" "$app"
    cp "$work/source" "$work/client.cl"
    native "$seed" build "$app" pack "$@" --incremental -o "$work/first" \
        <"$work/request" 2>"$work/reply" &
    pid=$!
    exec 3>"$work/request" 4<"$work/reply"
    round 2 0
    test "$(native "$work/first" 1 2)" = 12
    printf '%s\n' "$work/same" >&3
    round 0 2
    cmp "$work/first" "$work/same"
    sed 's/Pair(left:0..9,right:0..9)/Pair(right:0..9,left:0..9)/' "$work/original" > "$app"
    printf '%s\n' "$work/changed" >&3
    round 2 0
    test "$(native "$work/changed" 1 2)" = 21
    native "$seed" build "$app" pack "$@" -o "$work/fresh"
    cmp "$work/fresh" "$work/changed"
    sed 's/Pair{a}/Reversed{a}/' "$work/source" > "$work/client.cl"
    printf '%s\n' "$work/rejected" >&3
    exec 3>&-
    cat <&4 > "$work/error"
    exec 4<&-
    status=0
    wait "$pid" || status=$?
    test "$status" = 1
    grep -Fq 'record-binding a' "$work/error"
    test ! -e "$work/rejected"
    rm "$work/first" "$work/same" "$work/changed" "$work/fresh"
done
echo 'AMD64 record binding, updates and incremental checks passed'
