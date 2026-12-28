#!/bin/sh
# Verify the shared key arithmetic separately from decimal parsing.
set -eu
seed=$1
mode=${2:-check}
case "$mode" in check|--run|--all) ;; *) exit 2 ;; esac
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
src=$work/key.cl
awk '
    /^intent Real(None|Alignment|Radius|Quantum|Integral)</ { take=1 }
    take { print }
    /^(fn|proc) / { body=take }
    /^}/ && body { body=0; take=0 }
' compiler/machine/real.cl > "$src"
native "$seed" check "$src" --strict > "$work/report"
reject() {
    sed "$2" "$src" > "$work/bad.cl"
    status=0
    native "$seed" check "$work/bad.cl" --strict > "$work/report" 2> "$work/failure" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "proof-required $1" "$work/failure"; then
        cat "$work/failure" >&2
        echo "expected a failed proof for $1" >&2
        exit 1
    fi
}
reject RealIntegral 's/return realNone();/return realNone()-1;/'
reject RealIntegral 's/return -9223372036854775808;/return -9223372036854775807;/'
reject RealIntegral 's/return mant\*2\/realQuantum/return mant\/realQuantum/'
reject RealIntegral 's/shift==10 ? 1024/shift==10 ? 512/'
reject RealAlignment 's/realQuantum(1-/realQuantum(2-/'
reject RealRadius 's/realQuantum(2-biased)/realQuantum(3-biased)/'
echo 'Verified signed truncation, alignment, radius and six rejected mutations'
[ "$mode" != check ] || exit 0

for fn in realIntegral realAlignment realRadius; do
    native "$seed" build "$src" "$fn" --strict -o "$work/$fn"
done
count=0
expect() {
    wanted=$1
    fn=$2
    shift 2
    actual=$(native "$work/$fn" "$@")
    if [ "$actual" != "$wanted" ]; then
        echo "$fn $*: expected $wanted, got $actual" >&2
        exit 1
    fi
    count=$((count+1))
}
unit=4503599627370496
marker=9223372036854775807
limit=$((1086*unit))
expect 0 realIntegral 1
expect 0 realIntegral -1
expect -9223372036854775808 realIntegral "-$limit"
expect "$marker" realIntegral "$((-limit-1))"
expect "$marker" realIntegral "$((limit+1))"
# For each relevant exponent use the two edges and an interior value.
# Shift the unsigned mantissa before restoring the sign, independently
# of signed division and the compiler's factored powers of two.
e=0
while [ "$e" -le 2046 ]; do
    for frac in 0 1501199875790165 "$((unit-1))"; do
        key=$((e*unit+frac))
        if [ "$e" -lt 1023 ]; then
            value=0
        elif [ "$e" -lt 1075 ]; then
            value=$(((unit+frac) >> (1075-e)))
        elif [ "$e" -lt 1086 ]; then
            value=$(((unit+frac) << (e-1075)))
        else
            expect "$marker" realIntegral "$key"
            if [ "$key" != "$limit" ]; then expect "$marker" realIntegral "-$key"; fi
            continue
        fi
        expect "$value" realIntegral "$key"
        if [ "$key" != 0 ]; then expect "$((-value))" realIntegral "-$key"; fi
    done
    if [ "$e" -gt 0 ]; then
        gap=$((e-1))
        if [ "$gap" -gt 56 ]; then gap=56; fi
        expect "$((1 << gap))" realAlignment 1 "$e"
        expect "$((1 << gap))" realAlignment "$e" 1
        if [ "$e" -eq 1 ]; then radius=0
        elif [ "$e" -lt 54 ]; then radius=$((1 << (e-2)))
        else radius=$(((e-53)*unit))
        fi
        expect "$radius" realRadius "$e"
    fi
    if [ "$mode" = --run ] && [ "$e" -eq 57 ]; then e=1022
    elif [ "$mode" = --run ] && [ "$e" -eq 1086 ]; then e=2046
    else e=$((e+1))
    fi
done
echo "Compared $count native results with integer shifts"
