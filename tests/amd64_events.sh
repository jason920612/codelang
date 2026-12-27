#!/bin/sh
# Linux AMD64 acceptance for the checked line handler. Only the harness
# uses shell tools. The compiler and its outputs have an empty PATH.
set -eu
seed=${1:?usage: sh tests/amd64_events.sh path/to/clself}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

native() { PATH='' "$@"; }
build() {
    native "$seed" build "$1" "$2" --events -o "$work/$2"
}
reject_build() {
    expected=$1
    diagnostic=$2
    shift 2
    status=0
    native "$seed" build "$@" --events -o "$work/invalid" 2>"$work/err" || status=$?
    test "$status" = "$expected"
    grep -Fq -- "$diagnostic" "$work/err"
    test ! -e "$work/invalid"
}
reject_input() {
    expected=$1
    shift
    status=0
    native "$@" > "$work/out" || status=$?
    test "$status" = 2
    printf '%b' "$expected" > "$work/expected"
    cmp "$work/expected" "$work/out"
}

build examples/delivery.cl delivery
printf 'start\r\nretry\nack\nack\nstart\ncancel\nack\nstart\nack\n' |
    native "$work/delivery" 0 0 > "$work/out"
printf '0\n0\n1\n1\n1\n1\n1\n1\n2\n' | cmp - "$work/out"
printf 'start\nack\nstart\nack\n' | native "$work/delivery" 999999 0 > "$work/out"
printf '999999\n1000000\n1000000\n1000000\n' | cmp - "$work/out"

# Recheck the precondition in the current state before each call.
cat > "$work/gate.cl" <<'EOF'
intent Take(left[1]:0..10, amount:0..10) -> 0..10 {
    uses [];
    requires amount<=left[0];
    updates left[0] = left[0]-amount;
    ensures result==left[0]-amount;
}
proc take implements Take {
    [left,amount] left[0] = left[0]-amount;
    [left] return left[0];
}
EOF
build "$work/gate.cl" take
printf '3\n3\n1\n' | reject_input '2\n' "$work/take" 5
printf '0\n11\n' | reject_input '5\n' "$work/take" 5
printf '1\n' | reject_input '' "$work/take" 11
printf '3\n1x\n' | reject_input '2\n' "$work/take" 5

build examples/strings.cl welcome
native "$work/welcome" </dev/null > "$work/out"
test ! -s "$work/out"
printf '\nabc\r\n' | native "$work/welcome" > "$work/out"
printf 'Guest\nabc\n' | cmp - "$work/out"
# CR and LF may land on opposite sides of an input block.
printf '%04095d\r\n%04096d\nend\n' 1 2 | native "$work/welcome" > "$work/out"
printf '%04095d\n%04096d\nend\n' 1 2 | cmp - "$work/out"
printf '%04097d\n' 1 | reject_input '' "$work/welcome"
printf 'ok\nbad\000text\n' | reject_input 'ok\n' "$work/welcome"
printf 'unfinished' | reject_input '' "$work/welcome"
printf 'bad\rX\n' | reject_input '' "$work/welcome"
printf 'bad\r' | reject_input '' "$work/welcome"

# One line buffer, different lengths. A stale length in the guard
# would admit the short line and the following handler would run.
cat > "$work/length.cl" <<'EOF'
intent LineSize(line:string) -> 0..4096 {
    uses [];
    requires #line>=2;
    ensures result==#line;
}
fn lineSize implements LineSize {
    return [line] = #line;
}
EOF
build "$work/length.cl" lineSize
printf '%04096d\naZ\nb\n' 1 | reject_input '4096\n2\n' "$work/lineSize"
printf 'ab\n\n' | reject_input '2\n' "$work/lineSize"
build examples/scan.cl scanLast
printf '%04095dZ\n\nA\nxyz\n' 1 | native "$work/scanLast" > "$work/out"
printf '90\n0\n65\n122\n' | cmp - "$work/out"

cat > "$work/empty.cl" <<'EOF'
intent Zero() -> 0..0 { uses []; ensures result==0; }
fn zero implements Zero { return [] = 0; }
EOF
reject_build 1 'final string or numeric parameter at a record boundary' "$work/empty.cl" zero
reject_build 1 'final string or numeric parameter at a record boundary' examples/slices.cl pairSum
reject_build 1 'unique-intent-required' examples/guarantees.cl gap
reject_build 2 'clself build' examples/stream.cl main --allow-procedures
reject_build 2 'clself build' examples/delivery.cl delivery --events

# The compile-time line protocol and the resulting event stream are
# independent. Warm builds must regenerate the event driver as well.
printf '%s\n' "$work/warm" | native "$seed" build examples/delivery.cl delivery \
    --events --incremental -o "$work/cold" 2>"$work/counts"
grep -q 'incremental verified=0 proof_hits=1' "$work/counts"
cmp "$work/delivery" "$work/cold"
cmp "$work/cold" "$work/warm"
echo 'AMD64 checked event handlers passed'
