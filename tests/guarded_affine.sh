#!/bin/sh
# Replaying the outer branch must discard every coefficient recovered
# under its sibling. The product in the rejected branch can overflow.
set -eu
seed=${1:-./clself}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
src=tests/guarded_affine.cl
native() { PATH='' "$@"; }
native "$seed" check "$src" --strict > "$work/proof"
for name in guardedExtent guardedSigned guardedPair guardedSpace guardedDelta guardedLast; do
    grep -Fq "VERIFIED $name implements" "$work/proof"
done
reject() {
    sed "$2" "$src" > "$work/bad.cl"
    status=0
    native "$seed" check "$work/bad.cl" --strict > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$1" "$work/err"; then
        cat "$work/err" >&2
        echo "Expected $1" >&2
        exit 1
    fi
}
reject 'proof-required GuardedExtent' 's/8\*room+8;/8*room+7;/'
reject 'proof-required GuardedSigned' 's/return product+3;/return product+2;/'
reject 'proof-required GuardedPair' 's/2\*x-2\*y/2*y-2*x/'
reject 'output-range guardedSpace' 's/needed>1024-prior) {/needed>1025-prior) {/'
reject 'output-range guardedDelta' 's/return y-x;/return x-y;/'
reject 'assertion proof required' 's/assert x-1<y;/assert x<y;/'
reject 'assertion proof required' 's/assert y>x-1;/assert y>x;/'
reject 'assertion proof required' 's/assert x-1<y;/assert 2*x-1<y;/'
reject 'assertion proof required' 's/x>y || y>1048576/x<y || y>1048576/g'
reject 'overflow i64 multiplication' 's/if (room>1048576) { \[\] return 0;/if (room>1048576) { [room] return 8*room;/'
reject 'assertion proof required' 's/3\*n/(3*n)\/2*2/'
# Neither operand order should lose the variable part of the inner sum.
sed 's/(n+1)\*3/3*(n+1)/g;s/8\*room+8/room*8+8/' "$src" > "$work/reversed.cl"
native "$seed" check "$work/reversed.cl" --strict > "$work/proof"
echo 'Guarded i64 arithmetic, independent parameters and invalid branches checked'
