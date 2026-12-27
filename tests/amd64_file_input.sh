#!/bin/sh
# Binary file events, byte counts, 64-bit seek, errors and interface locks.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=examples/inspect.clproj
app="$work/inspect.clproj"
source="$work/inspect.cl"
cp "$project" examples/inspect.cl "$work/"
native "$seed" events "$project" --separate > "$work/lock"
grep -Fq '"source":"file","parameter":"block","status":"count"' "$work/lock"
native "$seed" events "$project" | cmp "$work/lock" -
for target in linux-amd64 windows-amd64; do
    out="$work/$target"
    printf '%s\n' "$out.warm" | native "$seed" build "$project" inspect --strict --separate \
        --require-events "$work/lock" --incremental --target "$target" -o "$out" 2>"$work/log"
    grep -Fq 'verified=0 proof_hits=1' "$work/log"
    cmp "$out" "$out.warm"
done
program="$work/linux-amd64"
data="$work/資料 1.bin"
dd if=/dev/zero bs=1024 count=1 2>/dev/null > "$data"
printf '\377\000\012\015\001' >> "$data"
native "$program" 0 "$data" > "$work/out"
printf '1024000000\n5255001\n0\n' | cmp - "$work/out"
native "$program" 1025 "$data" > "$work/out"
printf '4000001\n0\n' | cmp - "$work/out"
native "$program" 0 /dev/null > "$work/out"
printf '0\n' | cmp - "$work/out"
# Above 4 GiB, use only a sparse hole and one byte of content.
printf '\200' | dd of="$work/sparse" bs=1 seek=4294967296 2>/dev/null
native "$program" 4294967296 "$work/sparse" > "$work/out"
printf '1128128\n0\n' | cmp - "$work/out"
status=0
native "$program" 0 "$work/missing" > "$work/out" || status=$?
test "$status" = 1 && test "$(cat "$work/out")" = -1 || exit 1
status=0
printf 'bytes' | native "$program" 1 /dev/stdin > "$work/out" || status=$?
test "$status" = 1 && test "$(cat "$work/out")" = -2 || exit 1
status=0
native "$program" 0 "$work" > "$work/out" || status=$?
test "$status" = 1 && test "$(cat "$work/out")" = -3 || exit 1
status=0
native "$program" -1 "$data" > "$work/out" || status=$?
test "$status" = 2 && test ! -s "$work/out" || exit 1
# A full initial read must not leave a stale suffix after a short read or
# a stale byte on the terminal event. The persistent state counts blocks.
cat > "$source" <<'EOF'
intent Inspect(seen[1]:0..100,block[512]:u8,count:-4..512) -> 0..25600 {
    uses [];
    requires seen[0]<=99;
    updates seen[0]=seen[0]<99 ? seen[0]+1 : 99;
    ensures result==seen[0]*256+block[511];
}
proc inspect implements Inspect {
    [seen] var prev=seen[0];
    [seen,prev] seen[0]=prev<99 ? prev+1 : 99;
    [block,prev] return prev*256+block[511];
}
EOF
sed 's/invariant \[\]/invariant [seen]/' "$project" > "$app"
native "$seed" build "$app" inspect --strict --symbols -o "$work/tail"
dd if=/dev/zero bs=511 count=1 2>/dev/null > "$data"
printf '\377\001' >> "$data"
native "$work/tail" 0 0 "$data" > "$work/out"
printf '255\n256\n512\n' | cmp - "$work/out"
reject() {
    status=0
    native "$seed" build "$app" inspect --strict --separate -o "$work/rejected" "$@" > "$work/out" 2> "$work/log" || status=$?
    if [ "$status" != 1 ]; then cat "$work/log" >&2; exit 1; fi
    test ! -e "$work/rejected"
    test ! -s "$work/out"
}
reject --require-events "$work/lock"
grep -qF event-mismatch "$work/log"
cp "$project" "$app"
for edit in 's/1024\]:u8/1023]:u8/' 's/:u8/:0..256/' 's/count:-4/count:-3/' 's/-4\.\.1024/-4..1023/'; do
    sed "$edit" examples/inspect.cl > "$source"
    reject
    grep -qF event-parameter "$work/log"
done
cp examples/inspect.cl "$source"
sed 's/(block,count)/(block)/' "$project" > "$app"
reject
grep -qF event-parameter "$work/log"
sed 's/reads \[file\]/reads [stdin]/' "$project" > "$app"
reject
grep -qF event-parameter "$work/log"
cp "$project" "$app"
sed 's/count:-4..1024/count:-4..1024 @Length/' examples/inspect.cl > "$source"
reject
grep -qF 'event-parameter count' "$work/log"
cat > "$source" <<'EOF'
intent Inspect(block[1024]:u8,count:-4..1024) -> -4..1024 {
    uses [];
    updates block[0]=0;
    ensures result==count;
}
proc inspect implements Inspect {
    [block] block[0]=0;
    [count] return count;
}
EOF
reject
grep -qF 'event-parameter block' "$work/log"
cp examples/inspect.cl "$source"
# Force retirement of the entry's local signature before final linking.
awk 'BEGIN { for (i=1;i<=1024;i++) {
    print "intent Unused" i "() -> 0..0 { uses []; ensures result==0; }"
    print "fn unused" i " implements Unused" i " { return [] = 0; }"
} }' > "$work/unused.cl"
sed 's/exports \[inspect\]\]/exports [inspect], Unused "unused.cl" uses [] exports [unused1]]/' "$project" > "$app"
native "$seed" build "$app" inspect --strict --separate --require-events "$work/lock" -o "$work/rolling"
native "$work/rolling" 0 "$data" > "$work/out"
printf '513000001\n0\n' | cmp - "$work/out"
echo 'AMD64 native binary input, seek, clean tails and terminal events passed'
