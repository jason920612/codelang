#!/bin/sh
set -eu
seed=${1:-./clself}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
src=tests/order_bounds.cl
native() { PATH='' "$@"; }
native "$seed" check "$src" --strict > "$work/proof"
for name in orderedSize smallChain lowerLimit bothEnds branchSize; do
    grep -Fq "VERIFIED $name implements" "$work/proof"
done
reject() {
    sed "$2" "$src" > "$work/bad.cl"
    status=0
    native "$seed" check "$work/bad.cl" --strict > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "local-range $1" "$work/err"; then
        cat "$work/err" >&2
        echo "Expected local-range $1" >&2
        exit 1
    fi
}
reject size 's/wanted>room/wanted<room/g'
reject size 's/room>1048576/room>1048577/g'
reject count 's/x>y || z<y/x>y || z>y/g'
reject count 's/x>y || z<y/x<y || z<y/g'
reject local 's/y>=x/y>x/g'
reject within 's/x<lower/x>lower/g'
reject within 's/x>upper/x<upper/g'
reject stale 's/^    \[\] return 0;$/    [x] var stale:0..31=x; [stale] return stale;/'
echo 'Transitive ranges, opposing orders and branch isolation checked'
# Only the AMD64 clself front end exposes step counters.
test "${2:-}" = --budget || exit 0
native "$seed" check "$src" --strict --proof-costs > "$work/proof" 2> "$work/cost"
cost=$(sed -n 's/.* used=\([0-9][0-9]*\) .*/\1/p' "$work/cost" | tail -1)
test "$cost" -gt 1
native "$seed" check "$src" --strict --proof-steps "$cost" > "$work/proof"
if native "$seed" check "$src" --strict --proof-steps "$((cost-1))" > "$work/out" 2> "$work/err"; then exit 1; fi
grep -Fq 'proof-budget' "$work/err"
echo 'Exact proof budget checked'
