#!/bin/sh
# Compile the actual encoder contracts as checked entry points. Compare
# the printed integers with independent little-endian byte sequences.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
{
    cat compiler/amd64.cl
    sed '/^unverified proc mEmit/,$d' compiler/machine/assembler.cl
    sed '/^buffer mBuiltin/,$d' compiler/machine/entry.cl
} > "$work/ops.cl"
for entry in mRR mPush mPop mBool mBranch mRipHead mMoveHead mLocal mInputProbe mOutputSize mUpperWord mWriteOctet; do
    native "$seed" build "$work/ops.cl" "$entry" --strict -o "$work/$entry"
done

check() {
    expected=$1
    entry=$2
    shift 2
    actual=$(native "$work/$entry" "$@")
    hex=$(printf '%x' "$actual")
    if [ "$hex" != "$expected" ]; then
        echo "$entry $* yielded $hex, expected $expected" >&2
        exit 1
    fi
}
# A leading 1 marks the end after the high byte. Read pairs from right
# to left. Exercise REX.R and REX.B together and on opposite sides of R7.
check 1f9894d mRR 137 9 15
check 1f98949 mRR 137 9 7
check 1f9894c mRR 137 1 15
check 1c08548 mRR 133 0 0
check 157 mPush 7
check 15041 mPush 8
check 158 mPop 0
check 15f41 mPop 15
check 1c0b60fc0950f mBool 5
check 18f0f mBranch 15
check 13d8d4c mRipHead 141 15
check 180458b48 mLocal 15 0
check 1ffffff78858948 mLocal 16 1
check 1fffffe00858b48 mLocal 63 0
check 1f0558948 mLocal 1 2
check 1c0558948 mLocal 7 2
check 1ffffff78958948 mLocal 16 2
check 1840f0a3e80 mInputProbe 0
check 1850ff68545 mInputProbe 1
check 1840f0d3e80 mInputProbe 2
check 1840f003e80 mInputProbe 3
check 1830fee394c mInputProbe 4
check 1850fe6394c mInputProbe 5
check 1850ff68545 mInputProbe 6
test "$(native "$work/mOutputSize" 1 8192)" = 176128
test "$(native "$work/mOutputSize" 0 0)" = 20
check 1c0c749 mMoveHead 8 -2147483648
check 1c7c749 mMoveHead 15 2147483647
check 1b849 mMoveHead 8 2147483648
check 1b848 mMoveHead 0 -2147483649
test "$(native "$work/mUpperWord" -9223372036854775808)" = -2147483648
test "$(native "$work/mUpperWord" -4294967297)" = -2
test "$(native "$work/mUpperWord" -4294967296)" = -1
test "$(native "$work/mUpperWord" 9223372036854775807)" = 2147483647
test "$(native "$work/mWriteOctet" 255 2097151 256)" = '1 0 2097152'
test "$(native "$work/mWriteOctet" 0 1048575 144115188075855871)" = '562949953421311 255 1048576'

# Swapping a load for a store must fail before an executable is created.
sed 's/var opcode = writing==0 ? 139 : 137/var opcode = writing==0 ? 137 : 139/' "$work/ops.cl" > "$work/wrong.cl"
if native "$seed" build "$work/wrong.cl" mLocal --strict -o "$work/wrong" 2>"$work/error"; then
    echo 'accepted the reversed load/store' >&2
    exit 1
fi
test ! -e "$work/wrong"
grep -Fq 'counterexample: mLocal(position=0, writing=0)' "$work/error"
grep -Fq 'postcondition MachineLocal' "$work/error"

# Execute emitted 32- and 64-bit immediate moves, including the low zero
# word of INT64_MIN. The same source also exercises conditional jumps.
cat > "$work/wide.cl" <<'EOF'
intent Boundary<i64>(n:0..5) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result==(n==0 ? -9223372036854775808 : n==1 ? -2147483649 :
        n==2 ? -2147483648 : n==3 ? 2147483647 : n==4 ? 2147483648 : 9223372036854775807);
}
fn boundary implements Boundary {
    return [n] = n==0 ? -9223372036854775808 : n==1 ? -2147483649 :
        n==2 ? -2147483648 : n==3 ? 2147483647 : n==4 ? 2147483648 : 9223372036854775807;
}
EOF
native "$seed" build "$work/wide.cl" boundary --strict -o "$work/wide"
i=0
for value in -9223372036854775808 -2147483649 -2147483648 2147483647 2147483648 9223372036854775807; do
    test "$(native "$work/wide" "$i")" = "$value"
    i=$((i+1))
done
echo 'AMD64 instruction encoding checks passed'
