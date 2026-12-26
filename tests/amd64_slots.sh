#!/bin/sh
# Public functions keep their proof and native rows when a private
# implementation is inserted. A changed private call label must miss.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
cp examples/shop/shop.clproj examples/shop/checkout.cl "$work/"
project=$work/shop.clproj
mkfifo "$work/request" "$work/log"
cat > "$work/helper.cl" <<'EOF'
intent Spare(x:0..9) -> 1..10 { uses []; ensures result==x+1; }
fn spare implements Spare { return [x] = x+1; }
EOF
round() {
    path=$work/$target-$1
    if [ "$1" != first ]; then printf '%s\n' "$path" >&3; fi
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
    case "$line" in
        "incremental verified=$2 proof_hits=$3 "*) ;;
        *) exit 1 ;;
    esac
    native "$seed" build "$project" payable --target "$target" --module Checkout --separate -o "$path.cold"
    cmp "$path.cold" "$path"
    if [ "$target" = linux-amd64 ]; then
        test "$(native "$path" 25 8 3)" = 20
        test "$(native "$path" 8 25 3)" = 3
    fi
}
for target in linux-amd64 windows-amd64; do
    cp examples/shop/pricing.cl "$work/pricing.cl"
    native "$seed" build "$project" payable --module Checkout --target "$target" --separate --incremental \
        -o "$work/$target-first" <"$work/request" 2>"$work/log" &
    pid=$!
    exec 3> "$work/request" 4< "$work/log"
    round first 3 0 3 0
    # An unreachable private function shifts the local ID of payable.
    cat examples/shop/pricing.cl "$work/helper.cl" > "$work/pricing.cl"
    round append 1 3 0 3
    # Moving that function ahead of sub changes the private link ID.
    # Only payable still has the same direct machine-code dependency.
    cat "$work/helper.cl" examples/shop/pricing.cl > "$work/pricing.cl"
    round move 3 1 2 1
    round warm 0 4 0 3
    sed 's/= a-b;/= a-b+0;/' examples/shop/pricing.cl > "$work/changed"
    cat "$work/helper.cl" "$work/changed" > "$work/pricing.cl"
    round private 1 3 1 2
    # Even a fully cached caller must recheck a changed provider contract.
    sed '/^intent NetPrice/,/^}/s/uses \[Subtract\];/uses [Subtract]; requires price>0;/' \
        "$work/changed" > "$work/guard"
    cat "$work/helper.cl" "$work/guard" > "$work/pricing.cl"
    printf '%s\n' "$work/rejected" >&3
    exec 3>&-
    cat <&4 > "$work/errors"
    exec 4<&-
    status=0
    wait "$pid" || status=$?
    test "$status" = 1
    grep -Fq 'precondition NetPrice' "$work/errors"
    test ! -e "$work/rejected"
done
# The ninth lookup indexes the current list. Recycle its slots with a
# different order, then omit one name from that same row in module B.
cat > "$work/long.clproj" <<'EOF'
project modules [A "a.cl" uses [] exports [alpha], B "b.cl" uses [] exports [beta]];
EOF
for f in a b; do
    name=alpha
    list=k,j,i,h,g,f,e,d,c,b,a
    if [ "$f" = b ]; then name=beta; list=j,k,h,i,g,f,e,d,c,b,a; fi
    {
        echo "intent I$f() -> 11..11 { uses []; ensures result==11; }"
        echo "proc $name implements I$f {"
        for x in a b c d e f g h i j k; do echo "[] var $x = 1;"; done
        echo "[$list] return a+b+c+d+e+f+g+h+i+j+k; }"
    } > "$work/$f.cl"
done
native "$seed" build "$work/long.clproj" beta --separate -o "$work/list"
test "$(native "$work/list")" = 11
sed 's/,b,a\]/,b]/' "$work/b.cl" > "$work/wrong"
mv "$work/wrong" "$work/b.cl"
status=0
native "$seed" build "$work/long.clproj" beta --separate -o "$work/rejected" 2>"$work/err" || status=$?
test "$status" = 1
grep -Fq 'b.cl:14: missing-dependency a' "$work/err"
test ! -e "$work/rejected"
echo 'AMD64 separate public and private link slots passed'
