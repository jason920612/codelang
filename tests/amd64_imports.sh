#!/bin/sh
# Decode the emitted PE import section independently of the compiler.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
word() {
    od -An -tu4 -j "$1" -N4 "$exe" | tr -d ' '
}
name_at() {
    printf '%s\000' "$2" > "$work/name"
    dd if="$exe" bs=1 skip="$1" count="$(wc -c < "$work/name")" 2>/dev/null |
        cmp "$work/name" -
}
check_pe() {
    exe=$1
    extra=$2
    pe=$(word 60)
    # PE signature + COFF + 112 bytes gives the data directories.
    directories=$((pe+24+112))
    descriptor=$(($(word $((directories+8)))-3584))
    test "$(word $((directories+12)))" = 60
    test "$(word $((directories+96)))" = 4096
    bytes=$(word $((directories+100)))
    test "$bytes" = "$((8*(12+extra)))"
    test "$descriptor" = "$((512+2*bytes))"
    # Import address table and lookup table have identical contents.
    dd if="$exe" bs=1 skip=512 count="$bytes" of="$work/iat" 2>/dev/null
    dd if="$exe" bs=1 skip="$((512+bytes))" count="$bytes" 2>/dev/null | cmp "$work/iat" -
    slot=0
    for library in kernel32.dll shell32.dll; do
        test "$(word "$descriptor")" = "$((4096+bytes+slot*8))"
        test "$(word $((descriptor+16)))" = "$((4096+slot*8))"
        name_at "$(($(word $((descriptor+12)))-3584))" "$library"
        if [ "$library" = kernel32.dll ]; then
            set -- WriteFile GetStdHandle ExitProcess GetCommandLineW WideCharToMultiByte \
                MultiByteToWideChar CreateFileW ReadFile CloseHandle
            if [ "$extra" = 1 ]; then set -- "$@" GetLastError; fi
        else
            set -- CommandLineToArgvW
        fi
        for symbol do
            hint=$(($(word $((512+slot*8)))-3584))
            test "$((hint%2))" = 0
            test "$(word $((516+slot*8)))" = 0
            test "$(od -An -tu2 -j "$hint" -N2 "$exe" | tr -d ' ')" = 0
            name_at "$((hint+2))" "$symbol"
            slot=$((slot+1))
        done
        test "$(word $((512+slot*8)))" = 0
        test "$(word $((516+slot*8)))" = 0
        slot=$((slot+1))
        descriptor=$((descriptor+20))
    done
    for field in 0 4 8 12 16; do test "$(word $((descriptor+field)))" = 0; done
    reloc=$(($(word $((directories+40)))-3584))
    test "$reloc" = "$((956+32*extra))"
    test "$(word "$reloc")" = 8192
    test "$(word $((reloc+4)))" = 12
    test "$(word $((reloc+8)))" = 0
}

native "$seed" build examples/checkout.cl checkout --strict --target windows-amd64 -o "$work/plain"
native "$seed" build examples/line_summary.clproj summarize --target windows-amd64 -o "$work/events"
check_pe "$work/plain" 0
check_pe "$work/events" 1

# Exercise the actual checked constructors at the call site bounds.
sed '/^buffer mWords/,$d' compiler/machine/images.cl > "$work/imports.cl"
for entry in mApiSlot mApiCall; do
    native "$seed" build "$work/imports.cl" "$entry" --strict -o "$work/$entry"
done
test "$(native "$work/mApiSlot" GetLastError 0)" = -1
test "$(native "$work/mApiSlot" GetLastError 1)" = 9
test "$(native "$work/mApiSlot" CommandLineToArgvW 0)" = 10
test "$(native "$work/mApiSlot" CommandLineToArgvW 1)" = 11
test "$(native "$work/mApiSlot" unknown 1)" = -1
for index in 0 11; do
    for position in 1024 1048574 2097146; do
        packet=$(native "$work/mApiCall" "$index" "$position")
        test "$((packet%65536))" = "$((0x15ff))"
        test "$((packet/65536/4294967296))" = 1
        disp=$((packet/65536%4294967296-4294967296))
        test "$((position+7168+6+disp))" = "$((4096+8*index))"
    done
done

# A different slot must be caught even when the set of names is unchanged.
sed 's/var displacement = 4096+8\*index/var displacement = 4104+8*index/' "$work/imports.cl" > "$work/wrong.cl"
if native "$seed" build "$work/wrong.cl" mApiCall --strict -o "$work/wrong" 2>"$work/log"; then
    echo 'accepted an incorrect import target' >&2
    exit 1
fi
test ! -e "$work/wrong"
grep -Fq 'assertion proof required' "$work/log"
# A mistake in just one of the mirrored high bytes violates updates.
sed 's|tables\[second+1\] = rva/256|tables[second+1] = rva/512|' "$work/imports.cl" > "$work/mismatch.cl"
if native "$seed" build "$work/mismatch.cl" mImportEntry --strict -o "$work/mismatch" 2>"$work/log"; then
    echo 'accepted a mismatched lookup table entry' >&2
    exit 1
fi
test ! -e "$work/mismatch"
grep -Fq 'update-value tables' "$work/log"
echo 'AMD64 PE import checks passed'
