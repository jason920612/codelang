#!/bin/sh
# Exercise the actual checked rules, then the compiler's full 16-axis path.
set -eu
seed=${1:-./clself}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
sed -n '/^intent PositiveExcess</,$p' compiler/affine.cl > "$work/rules.cl"
sed -n '/^intent ProductMode</,/^}/p; /^proc productMode /,/^}/p' compiler/extrema.cl >> "$work/rules.cl"
for entry in scaleExcess scaleTerms productMode; do
    native "$seed" build "$work/rules.cl" "$entry" --strict -o "$work/$entry"
done
check() {
    want=$1
    entry=$2
    shift 2
    rc=0
    native "$work/$entry" "$@" > "$work/out" || rc=$?
    if [ "$want" = reject ]; then
        [ "$rc" = 2 ] && [ ! -s "$work/out" ] && return 0
    elif [ "$rc" = 0 ] && [ "$(cat "$work/out")" = "$want" ]; then
        return 0
    fi
    echo "$entry $* expected $want, got $(cat "$work/out") (exit $rc)" >&2
    exit 1
}
check -1 productMode 0 -1 1 -2 2 0 0
check 0 productMode 0 -1 1 -2 2 1 0
check 0 productMode 0 -1 1 -2 2 0 1
check 0 productMode 33 -1 1 -2 2 0 0
check 0 productMode 0 1 1 -2 2 0 0
check 1 productMode 32767 -1 1 -2 -2 0 0
check 0 productMode 0 -1 1 2 2 0 1
m=18014398509481984
k=9007199254740992
check 0 scaleExcess "$m" "-$m" 0 0 0 0 1 -1 "$m"
check 8 scaleExcess "$m" "-$m" 1 -1 3 -3 2 -2 0
check 2 scaleExcess 0 0 0 0 0 0 -4 4 3
check "0 -$m -$k $k $m" scaleTerms 9 8 7 6 -2 -1 1 2 "$k" -2 2
check "0 $m $k -$k -$m" scaleTerms 9 8 7 6 -2 -1 1 2 "-$k" -2 2
check '0 0 0 0 0' scaleTerms 9 8 7 6 0 0 0 0 -9223372036854775808 0 0
check reject scaleTerms 0 0 0 0 -2 -1 1 3 "$k" -2 2
check reject scaleTerms 0 0 0 0 -3 -1 1 2 "-$k" -2 2
check reject scaleTerms 0 0 0 0 -1 0 0 1 "$k" -2 3
check reject scaleTerms 0 0 0 0 -1 0 0 1 "-$k" -3 2

bad_rule() {
    sed "$1" "$work/rules.cl" > "$work/changed.cl"
    rc=0
    native "$seed" check "$work/changed.cl" --strict > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != 1 ] || ! grep -Fq "$2" "$work/err"; then
        echo "Expected $2 after $1" >&2
        cat "$work/err" >&2
        exit 1
    fi
}
bad_rule '/^fn positiveExcess /,/^}/s/x>0/x>=0/' 'proof-required PositiveExcess'
bad_rule '/^fn scaleExcess /,/^}/s/-terms\[7\]/-terms[6]/' 'proof-required ScaleExcess'
bad_rule '/^proc scaleTerms /,/^}/s/src\[3\]/src[2]/' 'update-value dest'
bad_rule '/^proc productMode /,/^}/s/unknownB != 0/unknownB == 0/' 'proof-required ProductMode'

# All input cells must participate in the distribution identity, including
# the final group. Losing a large slope must never turn a varying sum into
# a provable constant or a partial linear form.
sum='a[0]'
expanded='a[0]*3'
i=1
while [ "$i" -lt 16 ]; do
    sum="$sum+a[$i]"
    expanded="$expanded+a[$i]*3"
    i=$((i+1))
done
cat > "$work/whole.cl" <<EOF
intent Whole<i64>(a[16]:0..1) -> -48..0 {
    uses [];
    ensures result==-($expanded);
}
fn whole implements Whole {
    return [a] = ($sum)*-3;
}
EOF
native "$seed" build "$work/whole.cl" whole --strict -o "$work/whole"
check -24 whole 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1
for pos in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15; do
    # Coefficient 2^53 is individually exact. Scaling by three exceeds
    # the coefficient box while the full i64 result remains representable.
    sed "s/)\*-3/+a[$pos]*$k)*-3/;s/-48\.\.0/-27021597764223024..0/" "$work/whole.cl" > "$work/large.cl"
    rc=0
    native "$seed" check "$work/large.cl" --strict > "$work/out" 2>"$work/err" || rc=$?
    if [ "$rc" != 1 ] || ! grep -Fq 'proof-required Whole' "$work/err"; then
        echo "Expected refusal to discard coefficient $pos" >&2
        cat "$work/err" >&2
        exit 1
    fi
done
# The invalid identity above must fail, but the same expression still
# computes the full value when the stated intent retains the large term.
sed "s/==-([^;]*);/==($sum+a[15]*$k)*-3;/" "$work/large.cl" > "$work/retained.cl"
native "$seed" build "$work/retained.cl" whole --strict -o "$work/retained"
check -27021597764222979 retained 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1
echo 'Scale selection, signed limits, all four groups, oversized slopes and changed implementations passed'
