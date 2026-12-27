#!/bin/sh
# UTF-8 scalar boundaries, partial input, growth and indexed names.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
app=stdlib/text.clproj
reject() {
    message=$1
    file=$2
    code=0
    native "$seed" check "$file" --strict --separate > "$work/out" 2> "$work/err" || code=$?
    if [ "$code" != 1 ] || ! grep -Fq "$message" "$work/err"; then
        cat "$work/err" >&2
        echo "expected $message, exit $code" >&2
        exit 1
    fi
}
expect() {
    wanted=$1
    program=$2
    shift 2
    actual=$(native "$work/$program" "$@")
    test "$actual" = "$wanted" || { echo "$program $*: expected $wanted, got $actual" >&2; exit 1; }
}
refuse() {
    program=$1
    shift
    code=0
    native "$work/$program" "$@" > "$work/out" 2> "$work/error" || code=$?
    test "$code" = 2 && test ! -s "$work/out" || exit 1
}
printf '%s\n' "$work/readNames" | native "$seed" build "$app" readNames --strict --separate --incremental -o "$work/cold" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
cmp "$work/cold" "$work/readNames"
grep -Fq 'incremental verified=0 proof_hits=20' "$work/log"
grep -Fq 'native compiled=0 code_hits=9' "$work/log"
for entry in retryChunk nameLimits editDocument; do
    native "$seed" build "$app" "$entry" --strict --separate -o "$work/$entry"
done
for entry in utf8Decode utf8Char utf8Width utf8Part utf8Room utf8Error utf8Step; do
    case $entry in
        utf8Decode|utf8Char) file=utf8 ;;
        utf8Step) file=stream ;;
        *) file=text ;;
    esac
    native "$seed" build "stdlib/$file.cl" "$entry" --strict -o "$work/$entry"
done
expect 65 readNames 0
expect 20013 readNames 1
expect 101 readNames 2
expect 769 readNames 3
expect 128512 readNames 4
expect 128512 retryChunk
expect 1 nameLimits
expect 128578 editDocument 4096 4100
expect 128578 editDocument 4096 0
refuse editDocument 4096 4099
# Preserve the first page and edit the separate tail on allocation failure.
(ulimit -v 7000; expect 128578 editDocument 4096 1048576)
expect 4 utf8Room 0 0 1
expect 4096 utf8Room 4096 4092 4
expect 8192 utf8Room 4096 4096 4
expect 1048576 utf8Room 600000 600000 4
expect -1 utf8Room 1048576 1048573 4
refuse utf8Room 7 8 1
# UTF-8 bytes for A, U+4E2D, e, U+0301, U+1F600.
sample=$(printf 'A\344\270\255e\314\201\360\237\230\200')
expect 65 utf8Char "$sample" 0
expect 20013 utf8Char "$sample" 1
expect -1 utf8Char "$sample" 2
expect 101 utf8Char "$sample" 4
expect 769 utf8Char "$sample" 5
expect 128512 utf8Char "$sample" 7
expect -6 utf8Char "$sample" 11
refuse utf8Char "$sample" 12
expect "$(printf '\344\270\255')" utf8Part "$sample" 1 4
expect "$(printf 'e\314\201')" utf8Part "$sample" 4 7
expect "$(printf '\360\237\230\200')" utf8Part "$sample" 7 11
expect '' utf8Part "$sample" 0 3
expect '' utf8Part "$sample" 6 7
expect '' utf8Part "$sample" 10 9
expect '' utf8Part "$sample" 0 12
# A complete or incomplete final scalar at the old string limit.
prefix=$(printf '%4092s' '')
expect 128512 utf8Char "$prefix$(printf '\360\237\230\200')" 4092
expect -5 utf8Char "$prefix $(printf '\360\237\230')" 4093
expect -6 utf8Char "$prefix    " 4096
expect 1 utf8Width 0
expect 1 utf8Width 127
expect 2 utf8Width 128
expect 2 utf8Width 2047
expect 3 utf8Width 2048
expect 3 utf8Width 55295
expect 0 utf8Width 55296
expect 0 utf8Width 57343
expect 3 utf8Width 57344
expect 3 utf8Width 65535
expect 4 utf8Width 65536
expect 4 utf8Width 1114111
refuse utf8Width 1114112
expect -6 utf8Decode 0 255 255 255 255
expect 0 utf8Decode 1 0 255 255 255
expect 128 utf8Decode 2 194 128 255 255
expect 2047 utf8Decode 2 223 191 0 0
expect 2048 utf8Decode 3 224 160 128 0
expect 55295 utf8Decode 3 237 159 191 0
expect 57344 utf8Decode 3 238 128 128 0
expect 65535 utf8Decode 3 239 191 191 0
expect 65536 utf8Decode 4 240 144 128 128
expect 1114111 utf8Decode 4 244 143 191 191
for bad in 128 191 192 193 245 255; do
    expect -1 utf8Decode 1 "$bad" 0 0 0
    expect -1 utf8Step 0 "$bad"
done
expect -2 utf8Decode 2 224 159 0 0
expect -2 utf8Decode 2 237 160 0 0
expect -2 utf8Decode 2 240 143 0 0
expect -2 utf8Decode 2 244 144 0 0
expect -2 utf8Decode 2 194 192 0 0
expect -3 utf8Decode 3 240 144 65 0
expect -4 utf8Decode 4 240 144 128 192
expect -5 utf8Decode 1 194 0 0 0
expect -5 utf8Decode 2 224 160 0 0
expect -5 utf8Decode 3 240 144 128 0
expect 18 utf8Error 18 -5
expect 18 utf8Error 18 -1
expect 20 utf8Error 18 -3
expect 21 utf8Error 18 -4
expect 4 utf8Step 0 224
expect 5 utf8Step 0 237
expect 6 utf8Step 0 240
expect 7 utf8Step 0 244
expect -1 utf8Step 4 159
expect -1 utf8Step 5 160
expect -1 utf8Step 6 143
expect -1 utf8Step 7 144
expect 1 utf8Step 4 160
expect 1 utf8Step 5 159
expect 2 utf8Step 6 144
expect 2 utf8Step 7 143
# A caller must establish enough space and declare its data dependencies.
cp stdlib/text.clproj stdlib/utf8.cl stdlib/stream.cl stdlib/names.cl stdlib/text.cl stdlib/document.cl "$work"
sed 's/bytes\[0,n\],7,128512/bytes[0,n],13,128512/' stdlib/editor.cl > "$work/editor.cl"
reject 'precondition' "$work/text.clproj"
sed 's/\[utf8Width,scalar\] var pos/[scalar] var pos/' stdlib/editor.cl > "$work/editor.cl"
reject 'missing-dependency utf8Width' "$work/text.clproj"
echo 'AMD64 UTF-8 text and indexed names passed'
