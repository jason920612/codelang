#!/bin/sh
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project="$work/main.clproj"
reject() {
    reason=$1
    shift
    status=0
    native "$seed" "$@" > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$reason" "$work/err"; then
        cat "$work/err" >&2
        echo "Expected $reason from $*" >&2
        exit 1
    fi
    test ! -e "$work/rejected"
}
# A four-thousand-function chain reaches the last native code row and
# reuses all 4,096 proofs. No transitive body can fit in the last batch.
awk -v dir="$work" -v width=256 -v total=4096 'BEGIN {
    print "project modules ["
    for (i=1;i<=total;i++) {
        prev=i-1
        if(prev%width==0){
          m=1+int(prev/width)
          file="m" m ".cl"
          print (prev ? "," : "") "M" m " \"" file "\" uses [" (prev ? "M" (m-1) : "") "] exports [f" (i+width-1>total ? total : i+width-1) "]"
          path=dir "/" file
        }
        print "intent I" i "(x:0..9) -> " i ".." (i+9) " { uses [" (prev ? "I" prev : "") "]; ensures result==x+" i "; }" > path
        print "fn f" i " implements I" i " { return [x" (prev ? ",f" prev : "") "] = " (prev ? "f" prev "(x)" : "x") "+1; }" > path
    }
    print "];"
}' > "$project"
reject limit check "$project"
for report in contracts modules effects; do
    native "$seed" "$report" "$project" --separate > "$work/$report"
done
test "$(grep -o '"fn":' "$work/contracts" | wc -l)" -eq 4096
test "$(grep -o '"calls":' "$work/effects" | wc -l)" -eq 4096
test "$(native "$seed" diagnose "$project" --separate)" = '{"ok":true,"contracted":4096,"exemptions":[]}'
test "$(native "$seed" records "$project" --separate)" = '[]'
for target in linux-amd64 windows-amd64; do
    out="$work/$target"
    native "$seed" build "$project" f4096 --separate --target "$target" -o "$out"
    printf '%s\n' "$out.warm" | native "$seed" build "$project" f4096 --module M16 --separate --target "$target" \
        --incremental --require-contracts "$work/contracts" --require-modules "$work/modules" \
        --require-effects "$work/effects" -o "$out.cold" 2> "$work/log" || { tail -6 "$work/log" >&2; exit 1; }
    grep -Fq 'native compiled=0 code_hits=4096' "$work/log"
    grep -Fq 'incremental verified=0 proof_hits=4096' "$work/log"
    cmp "$out" "$out.cold"
    cmp "$out" "$out.warm"
done
test "$(native "$work/linux-amd64" 7)" = 4103
# No publication after a failure in a later file, even with an early entry.
printf '%s\n' 'intent Extra() -> 0..0 { uses []; ensures result==0; }' >> "$work/m16.cl"
reject limit build "$project" f256 --separate -o "$work/rejected"

# Recycle a full window in between the provider and consumer. The middle
# file has no imports, and no implementation in it is reachable.
awk 'BEGIN {for (i=1;i<=1024;i++) {
    print "intent Unused" i "() -> 0..0 { uses []; ensures result==0; }"
    print "fn unused" i " implements Unused" i " { return [] = 0; }"
}}' > "$work/pad.cl"
for sample in parcel task_board; do
    sed '/^    Rules /a\    Fill "pad.cl" uses [] exports [unused1],
' "examples/$sample.clproj" > "$project"
    cp "examples/$sample.cl" "$work/"
    if [ "$sample" = parcel ]; then
        cp examples/parcel_rules.cl "$work/"
        native "$seed" records "$project" --separate > "$work/fields"
        cmp examples/parcel.records.json "$work/fields"
        native "$seed" build "$project" receive --separate --require-records "$work/fields" -o "$work/parcel"
        test "$(native "$work/parcel" carton 7 20 9)" = '7 27 9'
    else
        cp examples/task_rules.cl "$work/"
        native "$seed" build "$project" dispatch --separate -o "$work/board"
        test "$(native "$work/board" 1 0 1)" = '1 2 0'
    fi
done
sed '/^intent Forward/,$d' examples/updates.cl > "$work/a.cl"
sed -n '/^intent Forward/,$p' examples/updates.cl > "$work/b.cl"
cat > "$project" <<'EOF'
project modules [
    A "a.cl" uses [] exports [replace],
    Fill "pad.cl" uses [] exports [unused1],
    B "b.cl" uses [A] exports [localUpdate]
];
EOF
native "$seed" build "$project" localUpdate --separate -o "$work/state"
test "$(native "$work/state" 2 3 9)" = 12
sed 's/return old + cells\[position\]/return old + old/' "$work/b.cl" > "$work/bad"
sed 's/\[old,cells,position\]/[old]/' "$work/bad" > "$work/b.cl"
reject 'proof-required LocalUpdate' build "$project" replace --separate -o "$work/rejected"

# The provider and the caller share one live set. A full set cannot
# silently discard a required external signature or reset an export.
sed '/^intent Unused1()/s/uses \[\]/uses [Replace]/' \
    "$work/pad.cl" > "$work/overflow.cl"
sed 's/Fill "pad.cl" uses \[\]/Fill "overflow.cl" uses [A]/' "$project" > "$work/full.clproj"
reject 'limit module signatures' build "$work/full.clproj" replace --separate -o "$work/rejected"
# Verify that a nontrivial dataflow result slot in the provider is
# rebound and that the caller sees its original guard.
cat > "$work/a.cl" <<'EOF'
intent Step(x:0..9) -> 1..9 { uses []; requires x<9; ensures result==x+1; }
fn step implements Step { let y [x] = x+1; return [y] = y; }
EOF
cat > "$work/b.cl" <<'EOF'
intent Twice(x:0..7) -> 2..9 { uses [Step]; ensures result==x+2; }
fn twice implements Twice { return [x,step] = step(step(x)); }
EOF
sed 's/replace/step/; s/localUpdate/twice/' "$project" > "$work/step.clproj"
native "$seed" build "$work/step.clproj" twice --separate -o "$work/two"
test "$(native "$work/two" 7)" = 9
sed 's/x:0\.\.7/x:0..8/' "$work/b.cl" > "$work/bad"
mv "$work/bad" "$work/b.cl"
reject 'precondition Step' build "$work/step.clproj" twice --separate -o "$work/rejected"

# An event handler and its guard can live in a retired window.
cp examples/delivery.cl "$work/"
cat > "$project" <<'EOF'
project modules [
    Handler "delivery.cl" uses [] exports [delivery],
    Fill "pad.cl" uses [] exports [unused1]
];
events delivery(event) reads [stdin] writes [stdout] invariant [pending,completed];
EOF
native "$seed" events "$project" --separate > "$work/event"
native "$seed" events examples/delivery.clproj > "$work/original"
cmp "$work/original" "$work/event"
native "$seed" build "$project" delivery --events --separate --require-events "$work/event" -o "$work/session"
printf 'start\nretry\nack\nack\n' | "$work/session" 0 0 > "$work/result"
printf '0\n0\n1\n1\n' | cmp - "$work/result"

# Grow and shrink the catalog behind the same three reachable functions.
# Unrelated entries must not evict their code. A private edit still
# changes exactly one body, and a tighter public contract invalidates callers.
cp examples/shop/checkout.cl examples/shop/pricing.cl "$work/"
cat > "$project" <<'EOF'
project modules [
    Pricing "pricing.cl" uses [] exports [netPrice],
    Checkout "checkout.cl" uses [Pricing] exports [payable],
    Fill "small.cl" uses [] exports [unused1],
    More "more.cl" uses [] exports [extra1]
];
EOF
head -n 2 "$work/pad.cl" > "$work/small.cl"
head -n 2 "$work/pad.cl" | sed 's/Unused/Extra/g;s/unused/extra/g' > "$work/more.cl"
mkfifo "$work/request" "$work/logpipe"
native "$seed" build "$project" payable --separate --incremental -o "$work/base" \
    < "$work/request" 2> "$work/logpipe" &
pid=$!
exec 3> "$work/request" 4< "$work/logpipe"
round() {
    if [ "$1" != base ]; then printf '%s\n' "$work/$1" >&3; fi
    counts=
    while IFS= read -r line <&4; do
        case "$line" in
            native*) counts=$line ;;
            incremental*) break ;;
            verify*) ;;
            *) echo "$line" >&2; exit 1 ;;
        esac
    done
    echo "$1 $counts $line"
    test "$counts" = "native compiled=$4 code_hits=$5"
    case "$line" in "incremental verified=$2 proof_hits=$3 "*) ;; *) exit 1 ;; esac
    native "$seed" build "$project" payable --separate -o "$work/$1.full"
    cmp "$work/$1" "$work/$1.full"
    test "$(native "$work/$1" 25 8 3)" = 20
}
round base 5 0 3 0
head -n 506 "$work/pad.cl" > "$work/small.cl"
round over256 252 5 0 3
round warm257 0 257 0 3
head -n 1018 "$work/pad.cl" > "$work/small.cl"
round over512 256 257 0 3
round warm513 0 513 0 3
cp "$work/pad.cl" "$work/small.cl"
round medium 515 513 0 3
round mediumWarm 0 1028 0 3
sed 's/Unused/Extra/g;s/unused/extra/g' "$work/pad.cl" > "$work/more.cl"
round large 1023 1028 0 3
round largeWarm 0 2051 0 3
head -n 2 "$work/pad.cl" | sed 's/Unused/Extra/g;s/unused/extra/g' > "$work/more.cl"
round mediumAgain 0 1028 0 3
sed 's/= a-b;/= a-b+0;/' examples/shop/pricing.cl > "$work/pricing.cl"
round changed 1 1027 1 2
native "$seed" contracts "$project" --separate > "$work/old"
sed '/^intent NetPrice/,/^}/s/uses \[Subtract\];/uses [Subtract]; requires price>0;/' \
    examples/shop/pricing.cl > "$work/pricing.cl"
printf '%s\n' "$work/rejected" >&3
exec 3>&-
cat <&4 > "$work/errors"
exec 4<&-
status=0
wait "$pid" || status=$?
test "$status" = 1
grep -Fq 'precondition NetPrice' "$work/errors"
test ! -e "$work/rejected"
sed 's/price:0\.\.100/price:1..100/' examples/shop/checkout.cl > "$work/checkout.cl"
reject contract-mismatch build "$project" payable --separate --require-contracts "$work/old" -o "$work/rejected"
sed 's/uses \[Pricing\]/uses []/' "$project" > "$work/noimport.clproj"
reject missing-import build "$work/noimport.clproj" payable --separate -o "$work/rejected"
echo 'AMD64 separate catalog, reports, incremental edits and imported state passed'
