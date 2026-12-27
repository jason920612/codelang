#!/bin/sh
# Exercise the checked file protocol independently of a platform adapter.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=stdlib/files.clproj
native "$seed" check "$project" --strict > "$work/status"
test "$(grep -c '^VERIFIED ' "$work/status")" = 11
native "$seed" contracts "$project" --separate > "$work/contracts"
native "$seed" effects "$project" --separate > "$work/effects"
for target in linux-amd64 windows-amd64; do
    out="$work/$target"
    printf '%s\n' "$out.warm" | native "$seed" build "$project" retryImport --strict --separate \
        --require-contracts "$work/contracts" --require-effects "$work/effects" --target "$target" \
        --incremental -o "$out" 2> "$work/log"
    grep -Fq 'verified=0 proof_hits=11' "$work/log"
    cmp "$out" "$out.warm"
done
test "$(native "$work/linux-amd64" 9223372036854775803 3)" = 9223372036854775807
test "$(native "$work/linux-amd64" 4294967296 1)" = 4294967300
for entry in retrySave fileStatus fileChunk; do
    native "$seed" build "$project" "$entry" --strict --separate -o "$work/$entry"
done
test "$(native "$work/retrySave" 0)" = 1
test "$(native "$work/retrySave" 1)" = 3
test "$(native "$work/fileChunk" 9223372036854775804 4096 256)" = 3
test "$(native "$work/fileChunk" 9223372036854775807 10 10)" = 0
test "$(native "$work/fileChunk" 0 4097 4096)" = 4096
test "$(native "$work/fileChunk" 4096 1 4096)" = 1
# Explicit status, direction, transfer count, host condition and exactness.
while read -r expected mode count signal exact; do
    test "$(native "$work/fileStatus" "$mode" 4 "$count" "$signal" "$exact")" = "$expected"
done <<'EOF'
0 1 4 0 1
1 2 2 0 1
2 1 0 1 0
3 1 0 1 1
3 1 2 1 1
4 2 1 2 1
5 1 1 3 0
6 2 4 4 0
7 1 5 0 0
7 2 0 1 0
7 0 0 0 1
7 1 0 0 0
EOF

cp stdlib/file.cl stdlib/files.clproj stdlib/chunks.cl "$work/"
reject() {
    sed "$2" stdlib/recovery.cl > "$work/recovery.cl"
    status=0
    native "$seed" build "$work/files.clproj" retryImport --strict --separate -o "$work/rejected" > "$work/out" 2> "$work/errors" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "precondition $1" "$work/errors"; then
        cat "$work/errors" >&2
        echo "Expected violated precondition $1" >&2
        exit 1
    fi
    test ! -s "$work/out" && test ! -e "$work/rejected"
}
# Stale generation, closed stream, wrong mode, insufficient initialized
# bytes, impossible count and index outside the received prefix.
reject FileTell '/var location=fileTell/s/next/first/g'
reject FileTell '/var location=fileTell/i\    [fileClose,access,generation,position,next] done=fileClose(access,generation,position,next,1);'
reject FileAdvance 's/Access.Read,4,4,got/Access.Write,4,4,got/'
reject FileAdvance 's/Access.Write,3,count,2/Access.Write,2,count,2/'
reject FileAdvance 's/Access.Read,4,4,got/Access.Read,4,1,got/'
reject FileByte 's/data\[0,size\],3,1/data[0,size],3,3/'
echo 'AMD64 checked file lifecycle, short transfer, close failure and retry checks passed'
