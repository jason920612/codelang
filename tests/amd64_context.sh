#!/bin/sh
# Compare native graph views with the original Codelang front end, then
# exercise the AMD64-only module and event policies. No external compiler.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
compare() {
    native "$work/reference" context "$@" > "$work/expected"
    native "$seed" context "$@" > "$work/actual"
    cmp "$work/expected" "$work/actual"
}
contains() { grep -Fq "$1" "$work/actual" || { echo "missing $1" >&2; exit 1; }; }
reject() {
    status=$1
    message=$2
    shift 2
    if native "$seed" "$@" > "$work/output" 2> "$work/error"; then
        echo "accepted $*" >&2
        exit 1
    else
        test "$?" -eq "$status"
    fi
    test ! -s "$work/output"
    grep -Fq "$message" "$work/error" || { cat "$work/error" >&2; exit 1; }
}
native "$seed" build compiler/compiler.cl main --allow-procedures -o "$work/reference"
compare examples/checkout.cl checkout --strict
contains '"waves":[["saved"],["due"],["result"]]'
contains '"dependencies":[{"name":"sub"'
compare examples/checkout.cl sub
contains '"dependents":[{"name":"checkout"'
compare examples/inventory.cl twoOrders stock --links --strict
contains '"matches":[5]'
contains '"binding":5,"access":"readwrite"'
contains '"reads":[5,3],"writes":[5,4],"targets":[],"calls":["take"]'
contains '"parameters":[{"binding":1,"name":"stock","access":"readwrite"}'
compare examples/inventory.cl twoOrders stock
compare examples/inventory.cl twoOrders --locals
compare examples/slices.cl swapAt --links
contains '"op":"slice"'
contains '"binding":1,"access":"readwrite"'
native "$seed" graph examples/inventory.cl > "$work/input.json"
compare "$work/input.json" --locals
contains '{"version":1,"functions":['
compare "$work/input.json" --links
contains '{"version":2,"functions":['

# Bind each use to its own declaration even if branches reuse the slot.
cat > "$work/scopes.cl" <<'EOF'
intent Branch(n:0..1) -> 0..1 { uses []; ensures result==n; }
proc branch implements Branch {
    [n] if (n==0) {
        [n] var temp = n;
        [temp] return temp;
    } else {
        [n] var temp = n;
        [temp] return temp;
    }
}
EOF
compare "$work/scopes.cl" branch temp --links --strict
contains '"matches":[3,4]'
contains '"arm":"then","depends":["temp"],"reads":[3]'
contains '"arm":"else","depends":["temp"],"reads":[4]'
cat > "$work/raw.cl" <<'EOF'
buffer total[1];
unverified proc add(n) uses [total] {
    [total,n] total[0] = total[0]+n;
    [total] return total[0];
}
EOF
compare "$work/raw.cl" total
contains '"kind":"buffer"'
contains '"dependents":[{"name":"add"'
compare "$work/raw.cl" add total --links
contains '"unverified":true'
contains '"reads":[2,1],"writes":[2]'
reject 1 unverified-forbidden context "$work/raw.cl" --links --strict

shop=examples/shop/shop.clproj
native "$seed" modules "$shop" --module Checkout > "$work/modules"
native "$seed" context "$shop" netPrice --module Checkout --require-modules "$work/modules" > "$work/actual"
contains '"dependents":[{"name":"payable"'
if grep -Fq '"savings"' "$work/actual"; then exit 1; fi
native "$seed" context "$shop" --links --module Checkout > "$work/actual"
contains '"function":"payable"'
contains '"callee":"netPrice"'
contains '"file":"examples/shop/pricing.cl"'
reject 1 unknown-symbol context "$shop" savings --module Checkout
reject 1 module-mismatch context "$shop" --locals --require-modules "$work/modules"
events=examples/delivery.clproj
native "$seed" events "$events" > "$work/events"
grep -Fq '"invariant":["pending","completed"]' "$work/events"
native "$seed" context "$events" delivery pending --links --require-events "$work/events" > "$work/actual"
contains '"id":2,"name":"pending","kind":"parameter"'
contains '"id":3,"name":"event","kind":"parameter"'
contains '"targets":[2]'
contains '"kind":"requires"'
contains '"kind":"updates"'
reject 1 event-mismatch context "$events" delivery --locals --require-events "$work/modules"
reject 1 contract-mismatch context examples/checkout.cl --links --require-contracts "$work/modules"
reject 1 effect-mismatch context examples/checkout.cl --locals --require-effects "$work/modules"
sed 's/price, saved, sub/price, saved/' examples/checkout.cl > "$work/bad.cl"
reject 1 'missing-dependency sub' context "$work/bad.cl" --links
reject 1 unknown-variable context examples/checkout.cl checkout missing --links
reject 2 'clself context' context examples/checkout.cl
reject 2 'clself context' context examples/checkout.cl --locals --links
reject 2 'clself context' context examples/checkout.cl checkout due --locals
reject 2 'clself context' context examples/checkout.cl --links --links
reject 2 'clself context' context examples/checkout.cl --links --incremental
reject 2 'clself context' context "$shop" --locals --separate
reject 2 'clself context' check examples/checkout.cl --links

# Cover the last binding in a full table. Starting at 1 and stopping at
# 1024 must produce the same final row as a direct lookup.
awk 'BEGIN {
    for (i=1;i<=1024;i++) {
        print "intent I" i "(x:0..1) -> 0..1 { uses []; ensures result==x; }"
        print "fn f" i " implements I" i " { return [x] = x; }"
    }
}' > "$work/many.cl"
native "$seed" context "$work/many.cl" --locals --strict > "$work/batch"
native "$seed" context "$work/many.cl" f1024 --locals --strict > "$work/last"
test "$(grep -o '"function":"f[0-9]*"' "$work/batch" | wc -l)" -eq 1024
tail -c "$(($(wc -c < "$work/last") + 2))" "$work/batch" > "$work/tail"
printf '%s]}\n' "$(cat "$work/last")" | cmp - "$work/tail"

# Stream more than the capture buffer without making a disk index.
native "$seed" context compiler/self.clproj --links > "$work/actual"
test "$(wc -c < "$work/actual")" -gt 4194304
contains '"function":"machine","variable":null,"unverified":true'
contains '"function":"mQueryMode","variable":null,"unverified":false'
echo 'AMD64 context, bindings and call links passed'
