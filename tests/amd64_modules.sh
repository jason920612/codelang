#!/bin/sh
# Optional AMD64 integration checks. All compiler and application invocations
# run without an external toolchain. The shell only supplies the fixtures.
set -eu
seed=${1:-./clself}
mode=${2:-}
case "$mode" in ''|--separate) ;; *) exit 2 ;; esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() {
    if [ "$1" = "$seed" ] && [ -n "$mode" ]; then
        PATH='' "$@" "$mode"
    else
        PATH='' "$@"
    fi
}
project=$work/shop.clproj
cp examples/shop/*.cl examples/shop/shop.clproj "$work/"
reject() {
    expected=$1
    shift
    status=0
    native "$seed" "$@" > "$work/out" 2> "$work/errors" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$expected" "$work/errors"; then
        cat "$work/errors" >&2
        echo "Expected $expected from $*" >&2
        exit 1
    fi
    test ! -s "$work/out"
    test ! -e "$work/rejected"
}
change() { sed "$1" examples/shop/shop.clproj > "$project"; }

native "$seed" modules "$project" --module Checkout > "$work/map"
grep -Fq '"uses":["Pricing"],"exports":["payable"]' "$work/map"
if grep -q 'Offers' "$work/map"; then exit 1; fi
native "$seed" build "$project" payable -o "$work/full"
test "$(native "$work/full" 80 30 6)" = 56
native "$seed" build "$project" savings --module Offers -o "$work/save"
test "$(native "$work/save" 3 9)" = 3
reject 'module-entry sub' build "$project" sub -o "$work/rejected"
reject 'module-entry netPrice' build "$project" netPrice --module Checkout -o "$work/rejected"
reject 'unknown-module' check "$project" --module Missing
reject 'expected-modules' check "$work/pricing.cl" --module Pricing

# A partial build must not open unrelated files or skip a selected lock.
native "$seed" contracts "$project" --module Checkout > "$work/api.json"
native "$seed" effects "$project" --module Checkout > "$work/reads.json"
mv "$work/offers.cl" "$work/hidden"
native "$seed" build "$project" payable --module Checkout \
    --require-contracts "$work/api.json" --require-effects "$work/reads.json" -o "$work/only"
cmp "$work/full" "$work/only"
mv "$work/hidden" "$work/offers.cl"
reject 'contract-mismatch' check "$project" --module Offers --require-contracts "$work/api.json"
reject 'effect-mismatch' check "$project" --module Offers --require-effects "$work/reads.json"
printf 'contracts "api.json";\n' >> "$project"
reject 'module-requires-full-project' check "$project" --module Checkout
change 's/uses \[Pricing\] exports \[payable\]/uses [] exports [payable]/'
reject 'missing-import netPrice' build "$project" payable -o "$work/rejected"
change 's/uses \[Pricing\] exports \[savings\]/uses [Checkout] exports [savings]/'
reject 'missing-import netPrice' check "$project" --module Offers
change 's/uses \[Pricing\] exports \[savings\]/uses [Pricing,Checkout] exports [savings]/'
reject 'unused-import Checkout' check "$project"
change 's/exports \[netPrice\]/exports [sub]/'
reject 'private-function netPrice' check "$project"
# A later provider is unreachable in either mode. If its implementation
# is also private, report the visibility error first.
printf '%s\n' 'project modules [Checkout "checkout.cl" uses [] exports [payable],Pricing "pricing.cl" uses [] exports [sub]];' > "$project"
reject 'private-function netPrice' build "$project" payable -o "$work/rejected"
printf '%s\n' 'project modules [Checkout "checkout.cl" uses [] exports [payable],Pricing "pricing.cl" uses [] exports [netPrice]];' > "$project"
reject 'missing-import netPrice' build "$project" payable -o "$work/rejected"
change 's/exports \[netPrice\]/exports [netPrice,notHere]/'
reject 'missing-export Pricing' check "$project"
change 's/exports \[payable\]/exports [payable,sub]/'
reject 'wrong-export-owner sub' check "$project"
change 's/uses \[Pricing\]/uses [Pricing,Pricing]/'
reject 'duplicate-import' check "$project"
change 's/uses \[\]/uses [Pricing]/'
reject 'unknown-or-late-module' check "$project"
change 's/uses \[\]/uses [Checkout]/'
reject 'unknown-or-late-module' check "$project"
change 's/Offers "/Pricing "/'
reject 'duplicate-module' check "$project"
change 's/offers.cl/checkout.cl/'
reject 'duplicate-source' check "$project"
change 's/exports \[savings\]/exports [netPrice]/'
reject 'duplicate-export' check "$project"
change 's/exports \[savings\]/exports [savings,savings]/'
reject 'duplicate-export' check "$project"
change 's|offers.cl|../offers.cl|'
reject 'source-path' check "$project" --module Checkout

# A reviewed graph locks public names independently of body contracts.
cp examples/shop/shop.clproj "$project"
native "$seed" modules "$project" > "$work/surface.json"
native "$seed" check "$project" --require-modules "$work/surface.json" > /dev/null
native "$seed" check "$project" --module Checkout --require-modules "$work/map" > /dev/null
reject 'module-mismatch' check "$project" --module Offers --require-modules "$work/map"
printf 'modules "surface.json";\n' >> "$project"
native "$seed" check "$project" > /dev/null
reject 'module-requires-full-project' check "$project" --module Checkout
change 's/exports \[netPrice\]/exports [netPrice,sub]/'
reject 'module-mismatch' build "$project" sub --require-modules "$work/surface.json" -o "$work/rejected"
printf 'modules "surface.json";\n' >> "$project"
reject 'module-mismatch' build "$project" sub -o "$work/rejected"
native "$seed" preview-modules "$project" > "$work/candidate" 2> "$work/note"
grep -Fq 'candidate only' "$work/note"
grep -Fq '"exports":["sub","netPrice"]' "$work/candidate"
printf 'project ["pricing.cl"];\n' > "$project"
reject 'expected-modules' check "$project" --module Pricing
# Function and intent declarations cannot straddle module boundaries.
printf 'project modules [A "a.cl" uses [] exports [a],B "b.cl" uses [] exports [b]];\n' > "$project"
printf 'intent A() -> 1..1 { uses []; ensures result==1; }\n' > "$work/a.cl"
printf 'fn a implements A { return [] = 1; }\nintent B() -> 2..2 { uses []; ensures result==2; }\nfn b implements B { return [] = 2; }\n' > "$work/b.cl"
reject 'split-module-definition' check "$project"

# No opt-outs or ambiguous contracts, even without --strict.
printf 'project modules [Only "other.cl" uses [] exports [gap]];\n' > "$project"
cp examples/guarantees.cl "$work/other.cl"
reject 'unique-intent-required' check "$project"
printf 'unverified proc gap() uses [] { [] return 0; }\n' > "$work/other.cl"
reject 'unverified-forbidden' check "$project"

# The last declared module selects a non-contiguous set. None of the
# 1022 skipped source files exists. Selecting all members must try to read them.
awk 'BEGIN {
    print "project modules [Pricing \"pricing.cl\" uses [] exports [netPrice],"
    for(i=2;i<=1023;i++) print "M" i " \"m" i ".cl\" uses [] exports [f" i "],"
    print "Checkout \"checkout.cl\" uses [Pricing] exports [payable]];"
}' > "$project"
native "$seed" build "$project" payable --module Checkout -o "$work/last"
cmp "$work/only" "$work/last"
status=0
native "$seed" check "$project" > "$work/out" 2>"$work/errors" || status=$?
test "$status" = 2
grep -Fq 'm2.cl: cannot read file' "$work/errors"

# Cross the former 64-file boundary with a real call. Every selected
# member still needs its own dependency declarations.
awk -v dir="$work" 'BEGIN {
    print "project modules ["
    for(i=1;i<=65;i++) {
        file="chain" i ".cl"
        prev=i-1
        print (i>1 ? "," : "") "M" i " \"" file "\" uses [" (prev ? "M" prev : "") "] exports [f" i "]"
        path=dir "/" file
        print "intent I" i "(x:0..9) -> 0..9 { uses [" (prev ? "I" prev : "") "]; ensures result==x; }" > path
        print "fn f" i " implements I" i " { return [x" (prev ? ",f" prev : "") "] = " (prev ? "f" prev "(x)" : "x") "; }" >> path
        close(path)
    }
    print "];"
}' > "$project"
native "$seed" build "$project" f64 --module M64 -o "$work/chain"
test "$(native "$work/chain" 7)" = 7
native "$seed" build "$project" f65 --module M65 -o "$work/expanded"
test "$(native "$work/expanded" 7)" = 7
sed 's/\[x,f64\]/[x]/' "$work/chain65.cl" > "$work/changed"
mv "$work/changed" "$work/chain65.cl"
reject 'chain65.cl:2: missing-dependency f64' build "$project" f65 --module M65 -o "$work/rejected"

# Source changes can reuse callers. A visibility change with all bodies
# unchanged still fails before the next executable is created.
cp examples/shop/shop.clproj "$project"
mkfifo "$work/request" "$work/log"
native "$seed" build "$project" payable --module Checkout --incremental \
    -o "$work/first" < "$work/request" 2> "$work/log" &
pid=$!
exec 3> "$work/request" 4< "$work/log"
round() {
    counts=
    while IFS= read -r line <&4; do
        case $line in
            native*) counts=$line ;;
            incremental*) break ;;
            verify*) ;;
            *) echo "$line" >&2; exit 1 ;;
        esac
    done
    test "$counts" = "native compiled=$1 code_hits=$2"
    case $line in
        "incremental verified=$1 proof_hits=$2 "*) ;;
        *) echo "$line" >&2; exit 1 ;;
    esac
}
round 3 0
sed 's/= a-b;/= a-b+0;/' examples/shop/pricing.cl > "$work/pricing.cl"
printf '%s\n' "$work/next" >&3
round 1 2
native "$seed" build "$project" payable --module Checkout -o "$work/cold"
cmp "$work/next" "$work/cold"
change 's/exports \[netPrice\]/exports [sub]/'
printf '%s\n' "$work/rejected" >&3
exec 3>&-
cat <&4 > "$work/errors"
exec 4<&-
status=0
wait "$pid" || status=$?
test "$status" = 1
grep -Fq 'private-function netPrice' "$work/errors"
test ! -e "$work/rejected"
echo 'AMD64 modular builds passed'
