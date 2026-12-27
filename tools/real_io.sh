#!/bin/sh
# Optional independent audit on Linux AMD64 with GNU binutils.
# Never rewrite the contract to make a changed implementation pass.
set -eu
export LC_ALL=C
seed=${1:-./clself}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

as --64 -o "$work/real.o" compiler/machine/real_io.s
objdump -r "$work/real.o" > "$work/relocations"
if grep -q 'RELOCATION RECORDS' "$work/relocations"; then
    echo 'real_io.s must not need relocations' >&2
    exit 1
fi
objcopy -O binary -j .text "$work/real.o" "$work/real.bin"
nm -t d "$work/real.o" > "$work/symbols"
offset() {
    awk -v name="$1" '$3==name && $2~/^[tT]$/ {n++; print $1+0} END {if (n!=1) exit 1}' "$work/symbols"
}
reader=$(offset real_read)
writer=$(offset real_write)
size=$(wc -c < "$work/real.bin")
test "$reader" -lt "$writer"
test "$writer" -lt "$size"
od -An -v -tx1 "$work/real.bin" > "$work/bytes"
tr -d ' \n' < "$work/bytes" > "$work/expected"
printf ' %d %d\n' "$((4*reader+1))" "$((4*writer+1))" >> "$work/expected"

{
    sed '/^unverified proc mMark/,$d' compiler/machine/amd64_symbols.cl
    sed -n '/^intent MachineRealText</,/^proc mRealText /p; /^proc mRealText /,/^}/ { /^proc mRealText /!p; }' compiler/machine/runtime.cl
} > "$work/source.cl"
PATH='' "$seed" build "$work/source.cl" mRealText --strict -o "$work/block"
PATH='' "$work/block" 0 0 0 0 > "$work/actual"
cmp "$work/expected" "$work/actual"
echo "real_io.s matches mRealText ($size bytes, real_read +$reader, real_write +$writer)"
