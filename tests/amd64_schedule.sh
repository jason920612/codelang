#!/bin/sh
# Run from the repository root with the Linux AMD64 compiler.
set -eu
seed=${1:-./clself}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }

# Exercise the actual checked gates independently of the sorter. A bad
# rank must leave both the occupied cell and the proof cursor unchanged.
sed '/^buffer mProofRank/,$d' compiler/machine/proof_pass.cl > "$work/gates.cl"
for fn in mAdmitProof mProofRange mProofDependency; do
    native "$seed" build "$work/gates.cl" "$fn" --strict -o "$work/$fn"
done
expect() {
    answer=$1
    op=$2
    shift 2
    actual=$(native "$work/$op" "$@")
    if [ "$actual" != "$answer" ]; then
        echo "$op $* returned $actual, expected $answer" >&2
        exit 1
    fi
}
expect '7 4 4' mAdmitProof 0 3 7 3 9 -1
expect '1024 1024 1024' mAdmitProof 0 1023 1024 1023 1024 -1
expect '0 4 5' mAdmitProof 4 5 7 3 9 -1
expect '0 0 3' mAdmitProof 0 3 3 3 9 -1
expect '0 0 3' mAdmitProof 0 3 10 3 9 -1
expect '0 0 3' mAdmitProof 0 3 4 3 9 0
expect '0 0 3' mAdmitProof 0 3 4 3 9 65535
expect '0 0 2' mAdmitProof 0 2 4 3 9 -1
expect '0 0 9' mAdmitProof 0 9 4 3 9 -1
expect 1 mProofRange 0 0 0 0 0
expect 1 mProofRange 4 9 11 9 4
expect 0 mProofRange 4 9 11 8 4
expect 0 mProofRange 4 9 11 10 4
expect 0 mProofRange 4 9 11 9 3
expect 0 mProofRange 4 9 11 9 5
expect 0 mProofRange 4 9 8 9 4
expect 0 mProofRange 9 4 11 4 9
expect 1 mProofDependency 1 1024 1 1 9 9
expect 0 mProofDependency 0 2 1 1 9 9
expect 0 mProofDependency 2 2 1 1 9 9
expect 0 mProofDependency 3 2 1 1 9 9
expect 0 mProofDependency 1 2 1 0 9 9
expect 0 mProofDependency 1 2 1 1 8 9
expect 0 mProofDependency 1 2 1 1 0 0

# Two groups of 512 functions, each written in the opposite order to
# the proof schedule. The caller of f512 has the last ID in its batch
# but needs the first rank there, immediately after its provider.
project=$work/chain.clproj
cat > "$project" <<'EOF'
project modules [
    Library "library.cl" uses [] exports [f512],
    App "app.cl" uses [Library] exports [f1024]
];
EOF
awk -v dir="$work" 'BEGIN {
    for (i=1024;i>0;i--) {
        dst=dir (i<=512 ? "/library.cl" : "/app.cl")
        print "intent I" i "(x:0..9) -> 0..9 { uses [" (i==1 ? "" : "I" (i-1)) "]; ensures result==x; }" > dst
        print "fn f" i " implements I" i " { return [x" (i==1 ? "" : ",f" (i-1)) "] = " (i==1 ? "x" : "f" (i-1) "(x)") "; }" > dst
    }
    for (i=1;i<=1024;i++) print "VERIFIED f" i " implements I" i " (1 symbolic path)"
}' > "$work/expected"
native "$seed" check "$project" > "$work/ordinary"
cmp "$work/expected" "$work/ordinary"
native "$seed" check "$project" --separate > "$work/report"
cmp "$work/ordinary" "$work/report"
native "$seed" graph "$project" > "$work/graph"
native "$seed" check "$work/graph" --strict > "$work/roundtrip"
cmp "$work/report" "$work/roundtrip"
printf '%s\n' "$work/warm" | native "$seed" build "$project" f1024 --separate --incremental -o "$work/cold" 2>"$work/log"
grep -Fq 'incremental verified=0 proof_hits=1024 ' "$work/log"
grep -Fq 'native compiled=0 code_hits=1024' "$work/log"
cmp "$work/cold" "$work/warm"
test "$(native "$work/warm" 9)" = 9
echo 'AMD64 proof schedule checks passed'
