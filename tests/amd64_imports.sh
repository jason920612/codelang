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
    path_api=$3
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
                "$path_api" CreateFileW ReadFile CloseHandle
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
native "$seed" build examples/copy.clproj copyFile --target windows-amd64 -o "$work/file"
check_pe "$work/plain" 0 MultiByteToWideChar
check_pe "$work/events" 1 MultiByteToWideChar
check_pe "$work/file" 1 SetFilePointerEx

# Exercise the actual checked constructors at the call site bounds.
sed '/^intent MachineSeal/,$d' compiler/machine/images.cl > "$work/imports.cl"
for entry in mInit mApiSlot mApiCall mTakeWord mTextPacket mHeapCall mHeapEntry mImportName; do
    native "$seed" build "$work/imports.cl" "$entry" --strict -o "$work/$entry"
done
# One start per image. An existing or sealed image and a non-native
# selector must leave all four fields intact, including the old bias.
test "$(native "$work/mInit" 0 1 1024 7168 0)" = '0 80000 0 4096 0'
test "$(native "$work/mInit" 0 0 4096 0 1)" = '0 80000 1 1024 7168'
test "$(native "$work/mInit" 80000 0 4096 0 1)" = '1 80000 0 4096 0'
test "$(native "$work/mInit" -1 1 8388608 7168 0)" = '1 -1 1 8388608 7168'
for target in -1 2 3 4; do
    test "$(native "$work/mInit" 0 1 23 7 "$target")" = '1 0 1 23 7'
done
for mutation in '80000/80001' '8192-1024/8192-1025' '4096-3072/4096-3071' 'bias\[0\]=bias\[0\]/bias[0]=0'; do
    sed "/^proc mInit /,/^}/s/$mutation/" "$work/imports.cl" > "$work/changed.cl"
    if native "$seed" check "$work/changed.cl" --strict > "$work/log" 2>&1; then
        echo "accepted incorrect image initialization $mutation" >&2
        exit 1
    fi
    grep -Eq 'update-value (nextLabel|bias|position)' "$work/log" || { cat "$work/log" >&2; exit 1; }
done
# Hex digits after the marker are the output bytes in reverse order.
# Only a native image requires a zero byte after the data.
text_packet() {
    expected=$1
    shift
    actual=$(native "$work/mTextPacket" "$@")
    test "$(printf '%x' "$actual")" = "$expected" || { echo "Wrong text packet $actual" >&2; exit 1; }
}
for target in 0 1; do
    text_packet 100 '' 0 "$target" 8388607
    text_packet 10041 A 0 "$target" 8388606
    text_packet 1004241 AB 0 "$target" 8388605
    text_packet 100434241 ABC 0 "$target" 8388604
    text_packet 144434241 ABCD 0 "$target" 8388603
    text_packet 0 ABCD 0 "$target" 8388604
    text_packet 100 ABCD 4 "$target" 8388607
done
for target in 3 4; do
    text_packet 1 '' 0 "$target" 8388608
    text_packet 141 A 0 "$target" 8388607
    text_packet 14241 AB 0 "$target" 8388606
    text_packet 1434241 ABC 0 "$target" 8388605
    text_packet 144434241 ABCD 0 "$target" 8388604
    text_packet 0 ABCDE 0 "$target" 8388604
    text_packet 145 ABCDE 4 "$target" 8388607
done
long=$(printf '%04092dABCD' 0)
text_packet 144434241 "$long" 4092 3 8388604
text_packet 1 "$long" 4096 4 8388608
text_packet 100 "$long" 4096 0 8388607
text_packet 1b294e7 '甲' 0 3 8388605
if native "$work/mTextPacket" ABC 0 2 0 > "$work/out" 2> "$work/log"; then exit 1; fi
if native "$work/mTextPacket" ABC 4 3 0 > "$work/out" 2> "$work/log"; then exit 1; fi
# The four-byte marker survives even a zero DWORD. Return the old value
# and clear only the borrowed cell, including at the unsigned limit.
test "$(native "$work/mTakeWord" 0)" = '4294967296 0'
test "$(native "$work/mTakeWord" 4294967295)" = '8589934591 0'
reject_word() {
    sed "/^proc mTakeWord /,/^}/$1" "$work/imports.cl" > "$work/word.cl"
    if native "$seed" check "$work/word.cl" --strict > /dev/null 2>"$work/log"; then exit 1; fi
    grep -Fq "$2" "$work/log" || { cat "$work/log" >&2; exit 1; }
}
reject_word 's/word\[0\] = 0;/word[0] = 1;/' 'update-value word'
reject_word 's/\[packet\] return packet;/[word] return 4294967296+word[0];/' 'proof-required MachineTakeWord'

for source in 0 1; do
    test "$(native "$work/mApiSlot" GetLastError 0 "$source")" = -1
    test "$(native "$work/mApiSlot" GetLastError 1 "$source")" = 9
    test "$(native "$work/mApiSlot" CommandLineToArgvW 0 "$source")" = 10
    test "$(native "$work/mApiSlot" CommandLineToArgvW 1 "$source")" = 11
    test "$(native "$work/mApiSlot" unknown 1 "$source")" = -1
done
test "$(native "$work/mApiSlot" MultiByteToWideChar 1 0)" = 5
test "$(native "$work/mApiSlot" MultiByteToWideChar 1 1)" = -1
test "$(native "$work/mApiSlot" SetFilePointerEx 1 0)" = -1
test "$(native "$work/mApiSlot" SetFilePointerEx 1 1)" = 5
for index in 0 11; do
    for position in 1024 1048574 2097146 8388602; do
        packet=$(native "$work/mApiCall" "$index" "$position")
        test "$((packet%65536))" = "$((0x15ff))"
        test "$((packet/65536/4294967296))" = 1
        disp=$((packet/65536%4294967296-4294967296))
        test "$((position+7168+6+disp))" = "$((4096+8*index))"
    done
done

# Reconstruct each call from the selected thunk, including the last
# legal allocator placement. Patching the fourth returns to the JMP.
for extra in 0 1; do
    for start in 1024 8388412; do
        cursor=$((start+191))
        step=0
        for site in 51 126 149 185; do
            case $step in
                0) slot=$((12+extra));;
                1) slot=$((13+extra));;
                2) slot=1;;
                3) slot=0;;
            esac
            answer=$(native "$work/mHeapCall" "$cursor" "$start" "$extra" "$step")
            set -- $answer
            test "$#" = 2 && test "$2" = "$((start+site))" || exit 1
            test "$(($1%65536))" = "$((0x15ff))"
            test "$(($1/65536/4294967296))" = 1
            disp=$(($1/65536%4294967296-4294967296))
            cursor=$(($2+6))
            test "$((cursor+7168+disp))" = "$((4096+8*slot))"
            step=$((step+1))
        done
        test "$cursor" = "$((start+191))"
    done
    # Poison all 128 bytes to detect writes outside the selected row,
    # including the terminator immediately before VirtualAlloc.
    for i in "$((9+extra))" "$((11+extra))" "$((12+extra))"; do
        case $((i-extra)) in
            9) slot=$i; rva=0; offset=$((158+15*extra)); name=shell32.dll; hint=0;;
            11) name=VirtualAlloc;;
            12) name=VirtualFree;;
        esac
        if [ "$name" != shell32.dll ]; then
            slot=$((i+1)); offset=$((16*(i+1))); rva=$((4296+8*extra+offset)); hint=2
        fi
        test "$(native "$work/mImportName" "$i" "$extra" 0)" = "$name"
        set --
        while [ "$#" -lt 128 ]; do set -- "$@" 255; done
        answer=$(native "$work/mHeapEntry" "$@" "$i" "$extra" "$offset")
        set -- $answer
        test "$#" = 129 && test "$1" = "$((712+8*extra+offset+hint))" || exit 1
        shift
        j=0
        for byte do
            want=255
            if [ "$((j/8))" = "$slot" ]; then
                case $((j%8)) in 0) want=$((rva%256));; 1) want=$((rva/256));; *) want=0;; esac
            fi
            test "$byte" = "$want"
            j=$((j+1))
        done
    done
done
for args in '1214 1024 0 0' '1081 1024 1 2' '8388604 8388413 1 0'; do
    status=0
    native "$work/mHeapCall" $args > "$work/out" || status=$?
    test "$status" = 2 && test ! -s "$work/out" || exit 1
done
sed '/^proc mHeapCall /,/^}/s/13+extra/12+extra/' "$work/imports.cl" > "$work/wrong.cl"
if native "$seed" check "$work/wrong.cl" --strict > /dev/null 2>"$work/log"; then exit 1; fi
grep -Eq '(proof-required|postcondition) MachineHeapCall' "$work/log"

# A different slot must be caught even when the set of names is unchanged.
sed 's/var displacement = 4096+8\*index/var displacement = 4104+8*index/' "$work/imports.cl" > "$work/wrong.cl"
if native "$seed" build "$work/wrong.cl" mApiCall --strict -o "$work/wrong" 2>"$work/log"; then
    echo 'accepted an incorrect import target' >&2
    exit 1
fi
test ! -e "$work/wrong"
grep -Fq 'assertion proof required' "$work/log"
# Feed a nonzero destination so that omission of any store is visible.
# Both tables must change only the selected 8-byte entries.
native "$seed" build "$work/imports.cl" mImportEntry --strict -o "$work/entry"
entry() {
    index=$1
    extra=$2
    offset=$3
    at=$((764+16*extra+offset))
    rva=$((at+3584))
    result=$((at+2))
    if [ "$index" = "$((9+extra))" ]; then
        rva=0
        result=$at
    fi
    set --
    i=0
    while [ "$i" -lt 208 ]; do
        set -- "$@" 255
        i=$((i+1))
    done
    actual=$(native "$work/entry" "$@" "$index" "$extra" "$offset")
    set -- $actual
    test "$#" = 209
    test "$1" = "$result"
    shift
    i=0
    for byte in "$@"; do
        expected=255
        if [ "$((i/8))" = "$index" ] || [ "$((i/8))" = "$((12+extra+index))" ]; then
            case $((i%8)) in
              0) expected=$((rva%256)) ;;
              1) expected=$((rva/256)) ;;
              *) expected=0 ;;
            esac
        fi
        test "$byte" = "$expected"
        i=$((i+1))
    done
}
for extra in 0 1; do
    entry 0 "$extra" 14
    entry "$((9+extra))" "$extra" 148
    entry "$((10+extra))" "$extra" 186
done

# A mistake in any high byte of a thunk must violate its own updates.
sed 's|\[rowBytes\] rowBytes\[7\] = 0|[rowBytes] rowBytes[7] = 1|' "$work/imports.cl" > "$work/mismatch.cl"
if native "$seed" build "$work/mismatch.cl" mImportEntry --strict -o "$work/mismatch" 2>"$work/log"; then
    echo 'accepted a nonzero high byte' >&2
    exit 1
fi
test ! -e "$work/mismatch"
grep -Fq 'update-value rowBytes' "$work/log"
# A legal slice in the wrong place must still fail the table contract.
sed 's|tables\[second,8\],mirror|tables[second+1,8],mirror|' "$work/imports.cl" > "$work/shifted.cl"
if native "$seed" build "$work/shifted.cl" mImportEntry --strict -o "$work/shifted" 2>"$work/log"; then
    echo 'accepted a shifted lookup table entry' >&2
    exit 1
fi
test ! -e "$work/shifted"
grep -Fq 'update-index tables' "$work/log" || { cat "$work/log" >&2; exit 1; }
echo 'AMD64 PE import checks passed'
