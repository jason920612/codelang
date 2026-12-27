#!/bin/sh
set -eu
seed=${1:-./clself}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
src=tests/quotient_shift.cl
native() { PATH='' "$@"; }
native "$seed" check "$src" --strict > "$work/proof"
for name in shiftByThree shiftByUnit negativeScale signedResidual guardValue guardOuter minOffset; do
    grep -Fq "VERIFIED $name implements" "$work/proof"
done
reject() {
    sed "$2" "$src" > "$work/bad.cl"
    status=0
    native "$seed" check "$work/bad.cl" --strict > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$1" "$work/err"; then
        cat "$work/err" >&2
        echo "Expected $1 after $2" >&2
        exit 1
    fi
}
reject 'assertion proof required' 's/n\*8+24/n*8+23/'
reject 'assertion proof required' 's/left=product-d/left=d-product/'
reject 'assertion proof required' 's/left\/d==n-1/left\/d==n+1/'
reject 'assertion proof required' 's/positive=m\*8+r/positive=m*8-r/'
reject 'assertion proof required' 's/negative=m\*(-8)-r/negative=m*(-8)+r/'
# Equal intervals on unrelated parameters do not establish identity.
reject 'assertion proof required' 's/d:-100\.\.-2)/d:-100..-2, other:-100..-2)/;s/\[product,d\] var left=product-d/[product,other] var left=product-other/'
reject 'division-by-zero' 's/d:-100\.\.-2/d:-100..0/'
reject 'overflow i64 multiplication' 's/n:-1152921504606846976/n:-1152921504606846977/'
reject 'overflow i64 addition or subtraction' 's/6972) ->/6973) ->/'
reject 'overflow division' 's/if(p<= -9223372036854775807)/if(p< -9223372036854775807)/'
reject 'output-range guardValue' 's/>80/>88/g'
echo 'Exact signed quotient offsets, truncated residuals and guarded bounds checked'
