#!/bin/sh
# Exhaustive, typed dispatch in the native AMD64 compiler.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
reject() {
    message=$1
    shift
    status=0
    native "$seed" "$@" > "$work/out" 2>"$work/log" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$message" "$work/log"; then
        cat "$work/log" >&2
        echo "Expected $message, got exit $status" >&2
        exit 1
    fi
    test ! -e "$work/rejected"
}
# Independently check cursor writeback on both sides of a split, at the
# maximum even and odd widths and the last legal statement row.
sed -n '/^intent MatchBranch(/,/^\/\/ Every leaf/p' compiler/machine/modules.cl > "$work/branch.cl"
# Include even and odd widths without a separate replay for each inclusive
# endpoint. The same bound must accommodate the 1.331 bootstrap seed.
native "$seed" build "$work/branch.cl" mMatchBranch --strict --proof-steps 1500 -o "$work/branch"
test "$(native "$work/branch" 1 4095 8192 0 0 4096)" = '1 2 4095 4096 2 8193'
test "$(native "$work/branch" 1 4096 8192 0 0 4096)" = '0 8193 0 4096 2 8193'
test "$(native "$work/branch" 3 8190 8191 0 0 4095)" = '0 8193 4095 4096 4 8193'
test "$(native "$work/branch" 16381 1 2 0 0 1)" = '0 16383 0 1 16382 16383'
sed 's/rank+1==half/rank==half/' "$work/branch.cl" > "$work/wrong.cl"
reject 'proof-required MatchBranch' check "$work/wrong.cl" --strict
sed 's/2\*path\[2\]-1==right/2*path[2]==right/' "$work/branch.cl" > "$work/wrong.cl"
reject 'assertion proof required' check "$work/wrong.cl" --strict
sample=examples/input_result.cl
native "$seed" build examples/input_result.clproj inputResult -o "$work/stream"
printf 'a\n\nb\r\n' | native "$work/stream" > "$work/out"
printf 'a\nempty\nb\nend\n' | cmp - "$work/out"
status=0
printf 'first\npart' | native "$work/stream" > "$work/out" || status=$?
test "$status" = 2
printf 'first\npartial\n' | cmp - "$work/out"
native "$seed" context "$sample" inputResult status --links --strict > "$work/context"
test "$(grep -o '"kind":"assert"' "$work/context" | wc -l)" = 6
test "$(grep -o '"kind":"if"' "$work/context" | wc -l)" = 5
last=$(grep -n '^    5 {' "$sample" | cut -d: -f1)
grep -Fq "\"line\":$last" "$work/context"
native "$seed" graph "$sample" > "$work/graph"
native "$seed" source "$work/graph" > "$work/expanded.cl"
native "$seed" graph "$work/expanded.cl" | cmp - "$work/graph"
for entry in "$sample" "$work/graph" "$work/expanded.cl"; do
    native "$seed" build "$entry" inputResult --strict -o "$work/next"
    if [ -e "$work/first" ]; then cmp "$work/first" "$work/next"; rm "$work/next"
    else mv "$work/next" "$work/first"; fi
done
i=0
for expected in data end partial invalid too-long read-error; do
    test "$(native "$work/first" data "$i")" = "$expected"
    i=$((i+1))
done
sed 's/assert (status == 5)/assert (status == 4)/' "$work/expanded.cl" > "$work/wrong.cl"
reject 'assertion proof required' check "$work/wrong.cl"

bad_arm() {
    sed "$2" "$sample" > "$work/wrong.cl"
    reject "$1" build "$work/wrong.cl" inputResult --strict -o "$work/rejected"
}
bad_arm 'match-gap status expected 2' '/^    2 {/d'
reject match-gap diagnose "$work/wrong.cl"
grep -Fq '"code":"match-gap","detail":"status expected 2"' "$work/out"
bad_arm 'match-gap status expected 5' '/^    5 {/d'
bad_arm 'match-gap status expected 0' '/^    [0-9] {/d'
bad_arm match-overlap 's/^    1 {/    0 {/'
bad_arm match-range 's/^    0 {/    -1..0 {/'
bad_arm match-range 's/^    5 {/    5..6 {/'
bad_arm match-range 's/^    2 {/    2..1 {/'
bad_arm match-extra '/^    5 {/p'
bad_arm match-empty 's/^    2 {.*/    2 {}/'
bad_arm match-selector 's/^    \[status\]/    [line]/'
bad_arm match-selector 's/^    \[status\]/    [missing]/'
bad_arm match-selector 's/^    \[status\]/    [line,status]/'
bad_arm 'missing-dependency line' 's/{ \[line\] return/{ [] return/'
bad_arm missing-return 's/^    1 {.*/    1 { [] var t = 1; }/'
bad_arm 'proof-required' 's/^    5 {.*/    5 { [] return "wrong"; }/'

# Full-width ranges, forward intent reference and explicit proof split.
cat > "$work/tiers.cl" <<'EOF'
match tier implements Tier {
    [amount]
    -9223372036854775808..-2 { [] return -1; }
    -1..1 { [] return 0; }
    2..9223372036854775807 { [] return 1; }
    proof { split amount at 0; }
}
intent Tier<i64>(amount:-9223372036854775808..9223372036854775807) -> -1..1 {
    uses [];
    ensures result==(amount< -1 ? -1 : amount>1 ? 1 : 0);
}
EOF
native "$seed" build "$work/tiers.cl" tier --strict -o "$work/tier"
for x in -9223372036854775808 -2; do test "$(native "$work/tier" "$x")" = -1; done
for x in -1 0 1; do test "$(native "$work/tier" "$x")" = 0; done
for x in 2 9223372036854775807; do test "$(native "$work/tier" "$x")" = 1; done

# A single leaf uses no branch depth. Its own outer closing brace still
# belongs to the match parser. Exercise the full normal block depth.
{
    echo 'intent One(k:0..0) -> 0..0 { uses []; ensures result==0; }'
    echo 'match one implements One { [k] 0 {'
    i=0
    while [ "$i" -lt 48 ]; do echo '[] if (1==1) {'; i=$((i+1)); done
    echo '[] return 0;'
    while [ "$i" -gt 0 ]; do echo '} else { [] return 0; }'; i=$((i-1)); done
    echo '} }'
} > "$work/one.cl"
native "$seed" check "$work/one.cl" --strict > "$work/out"

# Each lookup in a 512-way dispatch has nine decision nodes. A linear
# chain would run out of path conditions well before the last arm.
{
    echo 'intent Many(k:0..511) -> 0..511 { uses []; ensures result==k; }'
    echo 'match many implements Many { [k]'
    i=0
    while [ "$i" -lt 512 ]; do echo "$i { [] return $i; }"; i=$((i+1)); done
    echo '}'
} > "$work/many.cl"
native "$seed" build "$work/many.cl" many --strict -o "$work/many"
for x in 0 1 127 255 256 399 510 511; do test "$(native "$work/many" "$x")" = "$x"; done
native "$seed" source "$work/many.cl" > "$work/tree.cl"
test "$(grep -c ' if (' "$work/tree.cl")" = 511
test "$(grep -c ' assert ' "$work/tree.cl")" = 512
awk '/ if \(/ { depth++ } / assert / && depth!=9 { exit 1 } /^[ ]+}$/ { depth-- }' "$work/tree.cl"

# Arm-local names and writes stay distinct. A changed interval in the
# consumer must be checked before reusing either proof or machine code.
cat > "$work/store.cl" <<'EOF'
intent Store(cell[1]:0..9, value:0..9) -> 0..9 {
    uses [];
    updates cell[0] = value;
    ensures result==value;
}
proc store implements Store {
    [cell,value] cell[0] = value;
    [value] return value;
}
EOF
cat > "$work/choose.cl" <<'EOF'
intent Choose(cell[1]:0..9, mode:0..2) -> 0..9 {
    uses [Store];
    updates cell[0] = mode==0 ? 7 : mode==1 ? 8 : 9;
    ensures result==(mode==0 ? 7 : mode==1 ? 8 : 9);
}
match choose implements Choose {
    [mode]
    0 { [] var temp = 7; [cell,temp] cell[0] = temp; [cell] return cell[0]; }
    1 { [] var temp = 8; [store,cell,temp] return store(cell,temp); }
    2 { [store,cell] return store(cell,9); }
}
intent Other(other:0..1) -> 0..1 { uses []; ensures result==other; }
proc another implements Other { [other] return other; }
EOF
cat > "$work/choose.clproj" <<'EOF'
project modules [
    Storage "store.cl" uses [] exports [store],
    App "choose.cl" uses [Storage] exports [choose,another]
];
EOF
app=$work/choose.clproj
native "$seed" context "$app" choose temp --links > "$work/context"
grep -Fq '"matches":[' "$work/context"
native "$seed" build "$app" choose -o "$work/plain"
printf '%s\n' "$work/warm" | native "$seed" build "$app" choose \
    --module App --separate --incremental -o "$work/cold" 2>"$work/rounds"
grep -Fq 'incremental verified=0 proof_hits=3 ' "$work/rounds"
grep -Fq 'native compiled=0 code_hits=2' "$work/rounds"
cmp "$work/cold" "$work/warm"
for entry in "$work/plain" "$work/warm"; do
    for i in 0 1 2; do test "$(native "$entry" 0 "$i")" = "$((7+i)) $((7+i))"; done
done
cp "$work/choose.cl" "$work/original"
sed 's/\[mode\]/[cell]/' "$work/original" > "$work/choose.cl"
reject match-selector check "$app" --separate
sed 's/var temp = 7/var temp = 6/' "$work/original" > "$work/choose.cl"
reject 'update-value cell' check "$app" --separate
# Edit in the same compiler process. The changed arm is reverified and
# the provider is reused. A subsequent coverage gap publishes no image.
mkfifo "$work/request" "$work/reply"
for fault in gap dependency; do
    cp "$work/original" "$work/choose.cl"
    native "$seed" build "$app" choose --separate --incremental -o "$work/start" \
        < "$work/request" 2> "$work/reply" &
    pid=$!
    exec 3>"$work/request" 4<"$work/reply"
    round() {
        while IFS= read -r line <&4; do
            case "$line" in
                native*) case "$line" in "native compiled=$1 code_hits=$2") ;; *) echo "$line" >&2; return 1 ;; esac ;;
                incremental*) case "$line" in "incremental verified=$3 proof_hits=$4 "*) return 0 ;; esac
                    echo "$line" >&2; return 1 ;;
            esac
        done
        return 1
    }
    round 2 0 3 0
    sed 's/var temp = 7/var temp = 6+1/' "$work/original" > "$work/choose.cl"
    printf '%s\n' "$work/changed" >&3
    round 1 1 1 2
    test "$(native "$work/changed" 0 0)" = '7 7'
    if [ "$fault" = gap ]; then
        sed '/^    1 {/d' "$work/original" > "$work/choose.cl"
        expected='match-gap mode expected 1'
    else
        sed 's/\[store,cell,temp\]/[store,cell]/' "$work/original" > "$work/choose.cl"
        expected='missing-dependency temp'
    fi
    printf '%s\n' "$work/rejected" >&3
    exec 3>&-
    cat <&4 > "$work/log"
    exec 4<&-
    status=0
    wait "$pid" || status=$?
    test "$status" = 1
    grep -Fq "$expected" "$work/log"
    test ! -e "$work/rejected"
    rm "$work/start" "$work/changed"
done
echo 'AMD64 exhaustive match checks passed'
