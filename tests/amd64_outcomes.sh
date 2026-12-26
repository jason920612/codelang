#!/bin/sh
# Checked event inputs, native byte framing, proof reuse and effect locks.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
reject() {
    message=$1
    shift
    code=0
    native "$seed" "$@" > "$work/stdout" 2> "$work/stderr" || code=$?
    if [ "$code" != 1 ] || ! grep -Fq "$message" "$work/stderr"; then
        cat "$work/stderr" >&2
        echo "Expected $message, got exit $code" >&2
        exit 1
    fi
    test ! -e "$work/rejected"
}
expect() {
    wanted=$1
    rows=$2
    shift 2
    code=0
    native "$@" > "$work/out" || code=$?
    test "$code" = "$wanted"
    printf '%b' "$rows" | cmp - "$work/out"
}

sample=examples/line_summary.clproj
native "$seed" events "$sample" > "$work/report"
grep -Fq '"parameter":"line","status":"status","outcomes":["line","end","partial","invalid","too-long","read-error"]' "$work/report"
grep -Fq '["status",[0,5,"InputStatus"]]' "$work/report"
native "$seed" build "$sample" summarize --require-events "$work/report" -o "$work/count"
expect 0 '7\n' "$work/count" 7 </dev/null
printf '\nabc\r\ndef\n' | expect 0 '7\n8\n9\n9\n' "$work/count" 7
printf 'abc\nb\n' | expect 0 '1000000\n1000000\n1000000\n' "$work/count" 999999
printf 'a\nleft' | expect 2 '1\n-2\n' "$work/count" 0
printf '\r' | expect 2 '-2\n' "$work/count" 0
printf 'bad\rx\nmore\n' | expect 2 '-3\n' "$work/count" 0
printf 'bad\000more\n' | expect 2 '-3\n' "$work/count" 0
# read(2) on a directory fails. A read error must never look like EOF.
expect 2 '-5\n' "$work/count" 0 < "$work"
head -c 4096 /dev/zero | tr '\000' 'z' > "$work/full"
{ cat "$work/full"; printf '\r\n'; } | expect 0 '1\n1\n' "$work/count" 0
{ cat "$work/full"; printf 'z\n'; } | expect 2 '-4\n' "$work/count" 0
{ tail -c 4095 "$work/full"; printf '\r\n\n'; } | expect 0 '1\n1\n1\n' "$work/count" 0
sed 's/read-error/failure/' "$work/report" > "$work/other"
reject event-mismatch build "$sample" summarize --require-events "$work/other" -o "$work/rejected"

# No startup parameters. A terminal callback sees exactly the bytes
# accepted before the offending byte, CR, overflow or incomplete EOF.
project=$work/stream.clproj
cat > "$work/echo.cl" <<'EOF'
intent Echo(line:string, status:0..5 @InputStatus) -> string {
    uses [];
    ensures result==line;
}
fn echo implements Echo { return [line] = line; }
EOF
cat > "$project" <<'EOF'
project modules [ App "echo.cl" uses [] exports [echo] ];
events echo(line, status) reads [stdin] writes [stdout] invariant [];
EOF
native "$seed" events "$project" --separate > "$work/echo.json"
printf '%s\n' "$work/warm" | native "$seed" build "$project" echo --separate \
    --require-events "$work/echo.json" --incremental -o "$work/cold" 2>"$work/log"
grep -Fq 'incremental verified=0 proof_hits=1 ' "$work/log"
grep -Fq 'native compiled=0 code_hits=1' "$work/log"
cmp "$work/warm" "$work/cold"
printf 'a\n\nz\r\n' | expect 0 'a\n\nz\n\n' "$work/warm"
printf 'a\nbc\r' | expect 2 'a\nbc\n' "$work/warm"
printf 'a\nbc\rx\nd\n' | expect 2 'a\nbc\n' "$work/warm"
printf 'a\nbc\000d\n' | expect 2 'a\nbc\n' "$work/warm"
{ cat "$work/full"; printf 'y\n'; } > "$work/input"
code=0
native "$work/warm" < "$work/input" > "$work/out" || code=$?
test "$code" = 2
{ cat "$work/full"; printf '\n'; } | cmp - "$work/out"

# The same source can instead receive a startup string and read a
# number per line. Flip only the manifest, keeping the process alive.
cp "$project" "$work/pair"
sed 's/line, status/status/' "$work/pair" > "$work/single"
mkfifo "$work/request" "$work/reply"
native "$seed" build "$project" echo --separate --incremental -o "$work/one" \
    < "$work/request" 2> "$work/reply" &
pid=$!
exec 3>"$work/request" 4<"$work/reply"
await_round() {
    while IFS= read -r message <&4; do
        case $message in
            incremental*) case "$message" in "incremental verified=$1 proof_hits=$2 "*) return 0 ;; esac
                echo "$message" >&2; return 1 ;;
        esac
    done
    return 1
}
await_round 1 0
cp "$work/single" "$project"
printf '%s\n' "$work/two" >&3
await_round 1 0
printf '%s\n' "$work/three" >&3
await_round 0 1
cp "$work/pair" "$project"
printf '%s\n' "$work/four" >&3
await_round 1 0
exec 3>&-
wait "$pid"
exec 4<&-
cmp "$work/one" "$work/four"
cmp "$work/two" "$work/three"
printf '3\n' | expect 0 'startup\n' "$work/two" startup
printf 'z\n' | expect 0 'z\n\n' "$work/four"

# The reported diagnostic must name the offending input.
cp "$project" "$work/original"
sed 's/line, status/line, missing/' "$work/original" > "$project"
reject 'event-parameter missing' check "$project"
sed 's/line, status/status, line/' "$work/original" > "$project"
reject 'event-parameter status' check "$project" --separate
cp "$work/original" "$project"
cp "$work/echo.cl" "$work/base"
for replacement in '0..4 @InputStatus' '0..6 @InputStatus' '0..5' '0..5 @Other' 'string'; do
    sed "s/0\\.\\.5 @InputStatus/$replacement/" "$work/base" > "$work/echo.cl"
    reject 'event-parameter status' check "$project"
done
sed 's/status:/status[1]:/' "$work/base" > "$work/echo.cl"
reject 'event-parameter status' check "$project"
sed 's/string/0..4/g' "$work/base" > "$work/echo.cl"
reject 'event-parameter line' check "$project"
for predicate in 'line!=""' 'status==1' 'status==0 || line!=""'; do
    sed "s/uses \\[\\];/uses []; requires $predicate;/" "$work/base" > "$work/echo.cl"
    reject event-input-invariant check "$project" --separate
done

# The event contract must preserve persistent state on final outcomes too.
cat > "$work/echo.cl" <<'EOF'
intent Echo(cell[1]:0..9, line:string, status:0..5 @InputStatus) -> 0..9 {
    uses [];
    requires cell[0]<9;
    updates cell[0] = status==2 ? 9 : cell[0];
    ensures result==(status==2 ? 9 : cell[0]);
}
proc echo implements Echo {
    [cell,status] cell[0] = status==2 ? 9 : cell[0];
    [cell] return cell[0];
}
EOF
sed 's/invariant \[\]/invariant [cell]/' "$work/original" > "$project"
reject 'event-invariant Echo' build "$project" echo --separate -o "$work/rejected"
sed 's/? 9 :/? 8 :/g' "$work/echo.cl" > "$work/fixed"
cp "$work/fixed" "$work/echo.cl"
native "$seed" build "$project" echo --separate -o "$work/guard"
printf 'x\nabc' | expect 2 '3\n8\n' "$work/guard" 3
expect 2 '' "$work/guard" 9 </dev/null
echo 'AMD64 event outcome checks passed'
