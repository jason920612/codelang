#!/bin/sh
# Run from the repository root with a trusted macOS arm64 clself seed.
set -eu
if [ "$#" -ne 1 ]; then
    echo "Usage: $0 path/to/clself" >&2
    exit 2
fi
case $1 in
    /*) seed=$1 ;;
    *) seed=$PWD/$1 ;;
esac
work=$(mktemp -d "${TMPDIR:-/tmp}/codelang arm64.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

# Only the test harness needs host utilities. Every compiler and every
# generated program runs with no tools on its search path.
native() {
    PATH='' "$@"
}

verify_image() {
    file -b "$1" | grep -q '^Mach-O 64-bit executable arm64$'
    codesign --verify --strict "$1"
    codesign -dvv "$1" 2>&1 | grep -q "^Signature=adhoc$"
}

expect_line() {
    printf '%s\n' "$1" > "$work/expected"
    shift
    native "$@" > "$work/actual"
    cmp "$work/expected" "$work/actual"
}

reject() {
    expected=$1
    diagnostic=$2
    shift 2
    rc=0
    native "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" -ne "$expected" ] || [ -s "$work/out" ] ||
       { [ -n "$diagnostic" ] && ! grep -Fq -- "$diagnostic" "$work/err"; }; then
        echo "Unexpected status or diagnostic ($rc) for $*" >&2
        cat "$work/err" >&2
        exit 1
    fi
}

project=compiler/macos.clproj
second=$work/second
third=$work/third
verify_image "$seed"
native "$seed" build "$project" machine --allow-procedures --self -o "$second"
verify_image "$second"
native "$second" build "$project" machine --allow-procedures --self -o "$third"
verify_image "$third"
cmp "$seed" "$second"
cmp "$second" "$third"
native "$third" check compiler/core.cl --strict > "$work/core"
native "$third" exemptions "$project" > "$work/limits"
cmp "$project.limits.json" "$work/limits"

# Check each strict section in isolation. A broken implementation must
# fail its proof even without the project baselines or any raw procedures.
check_section() {
    sed '/^buffer /,$d; /^unverified proc /,$d' "compiler/$1.cl" > "$work/strict.cl"
    native "$third" check "$work/strict.cl" --strict > "$work/check"
}

break_body() {
    sed "/ $1 implements /,/^}/s|$2|$3|" "$work/strict.cl" > "$work/broken.cl"
    reject 1 "$4" "$third" build "$work/broken.cl" "$1" --strict -o "$work/invalid"
    test ! -e "$work/invalid"
}

check_section machine/bindings
break_body mDefine ' = binding;' ' = binding-1;' 'update-value cell'
check_section machine/symbols
break_body macLiteral 'start+n+1' 'start+n' 'update-value cursorCell'
check_section macos/assembler
break_body a64Register 65536 65535 'proof-required A64Register'
break_body a64AddressKind '96+reg' '95+reg' 'proof-required A64AddressKind'
break_body a64Relocation '128+kind' '127+kind' 'proof-required A64Relocation'
break_body a64Base 17 16 'proof-required A64Base'
break_body a64PageUse 1024 1023 'proof-required A64PageUse'
check_section macos/lowering
break_body a64Comparison '=="==" ? 1' '=="==" ? 0' 'proof-required A64Comparison'
check_section macos/entry
break_body armDrop 16384 16383 'output-range armDrop'
break_body armFrame fd7bbfa9 fd7bbfa8 'postcondition ArmFrame'
break_body armCapacity 4096 4095 'proof-required ArmCapacity'
break_body armAppend io_string io_decimal 'proof-required ArmAppend'
break_body armPack a1ffff54 81ffff54 'postcondition ArmPack'
check_section macos/images
break_body macSegmentFields 'vm%4294967296' 'vm%4294967295' 'update-value fields'
break_body macLaunch 16777216 16384 'update-value fields'
break_body macDirectory '88+20' '88+19' 'update-value fields'
break_body macRotate 4294967296 2147483648 'proof-required MacRotate'
break_body macReadBig 16777216 16777215 'proof-required MacReadBig'
break_body macBig 16777216 16777215 'proof-required MacBig'
break_body macInitialState 1779033703 1779033702 'update-value words'

# Each lock must independently prevent publication. Corrupt only copies.
cp -R compiler "$work/compiler"
for lock in macos_contracts.json macos_effects.json macos.clproj.limits.json; do
    case $lock in
        *contracts*) reason=contract-mismatch ;;
        *effects*) reason=effect-mismatch ;;
        *limits*) reason=exemption-mismatch ;;
    esac
    printf 'changed\n' >> "$work/compiler/$lock"
    reject 1 "$reason" "$third" build "$work/$project" machine --allow-procedures --self -o "$work/invalid"
    test ! -e "$work/invalid"
    cp "compiler/$lock" "$work/compiler/$lock"
done

build() {
    destination=$work/$1
    shift
    native "$third" build "$@" -o "$destination"
    verify_image "$destination"
}

# The default target and the explicit target must produce the same
# signed bytes even when the entire image is routed through stdout.
build checkout examples/checkout.cl checkout --strict
native "$third" build examples/checkout.cl checkout --strict --target macos-arm64 -o - > "$work/stdout"
verify_image "$work/stdout"
cmp "$work/checkout" "$work/stdout"
reject 1 'cannot write output' "$third" build examples/strings.cl welcome --strict -o "$work/checkout"
cmp "$work/checkout" "$work/stdout"
# Modifying signed padding must invalidate the page digest. Never run it.
cp "$work/checkout" "$work/tampered"
printf 'X' | dd of="$work/tampered" bs=1 seek=1024 conv=notrunc 2>/dev/null
if codesign --verify --strict "$work/tampered" 2>/dev/null; then
    echo "Accepted a modified Mach-O image" >&2
    exit 1
fi
reject 2 'clself build' "$third" build examples/checkout.cl checkout --target linux-amd64 -o "$work/invalid"
expect_line 50 "$work/checkout" 80 30
reject 2 '' "$work/checkout" 101 30

# The first round runs immediately. Two input lines rotate both proof banks.
cold='incremental verified=2 proof_hits=0'
warm='incremental verified=0 proof_hits=2'
native "$third" check examples/checkout.cl --strict > "$work/once"
printf '\n\r\n' | native "$third" check examples/checkout.cl --strict --incremental \
    > "$work/checks" 2> "$work/log"
cat "$work/once" "$work/once" "$work/once" | cmp - "$work/checks"
grep '^incremental ' "$work/log" > "$work/counts"
printf '%s bytes=0\n' "$cold" "$warm" "$warm" | cmp - "$work/counts"

# A fresh process starts cold. Reusing proofs must preserve the signed image.
bytes=$(wc -c < "$work/checkout" | tr -d '[:space:]')
printf '%s\r\n' "$work/second build" | native "$third" build examples/checkout.cl checkout \
    --strict --incremental -o "$work/first build" > "$work/out" 2> "$work/log"
test ! -s "$work/out"
cmp "$work/checkout" "$work/first build"
cmp "$work/checkout" "$work/second build"
grep '^incremental ' "$work/log" > "$work/counts"
printf '%s bytes=%s\n' "$cold" "$bytes" "$warm" "$bytes" | cmp - "$work/counts"

reject 2 'clself build' "$third" graph examples/checkout.cl --incremental </dev/null
printf '%s' "$work/invalid" | reject 1 'complete incremental request' "$third" build \
    examples/checkout.cl checkout --strict --incremental -o "$work/before EOF"
test ! -e "$work/invalid"
printf '\n' | reject 1 'cannot write output' "$third" build examples/checkout.cl checkout \
    --strict --incremental -o "$work/repeated"
cmp "$work/checkout" "$work/repeated"

reject 1 postcondition "$third" build examples/wrong.cl absolute --strict -o "$work/invalid"
reject 1 unique-intent-required "$third" build examples/guarantees.cl gap --strict -o "$work/invalid"
test ! -e "$work/invalid"

build shares examples/partial.cl shares --strict
expect_line -9223372036854775808 "$work/shares" -9223372036854775808 1 1
expect_line -6 "$work/shares" -10 3 2
reject 2 '' "$work/shares" 9223372036854775808 1 1
reject 2 '' "$work/shares" 12 3 4
build forward examples/updates.cl forward --strict
expect_line '20 10 99 30 40' "$work/forward" 10 20 30 40 1 99
build welcome examples/strings.cl welcome --strict
expect_line Guest "$work/welcome" ''
name=$(printf '\345\260\217\346\236\227')
expect_line "$name" "$work/welcome" "$name"

reject 1 unverified-forbidden "$third" build examples/stream.cl main --strict -o "$work/invalid"
test ! -e "$work/invalid"
build stream examples/stream.cl main --allow-procedures
expect_line "name=$name" "$work/stream" "$name"
build sequence examples/sequence.cl main --allow-procedures
expect_line 7 "$work/sequence"

# An inaccessible file takes precedence over a missing capture.
cat > "$work/match.cl" <<'EOF'
unverified proc main() uses [arg,matchFile] {
    [arg,matchFile] return matchFile(arg(1));
}
EOF
build match "$work/match.cl" main --allow-procedures
reject 2 'cannot read file' "$work/match" "$work/missing"
reject 1 'no active capture' "$work/match" "$work/match.cl"

# Force code signing and binary publication across the 1 MiB bank boundary.
awk 'BEGIN {
    print "unverified proc main() uses [put] {"
    for (i=0; i<252; ++i) printf "[put] put(\"%04096d\");\n", i
    print "[] return 0; }"
}' > "$work/large.cl"
build large "$work/large.cl" main --allow-procedures
test "$(wc -c < "$work/large")" -gt 1048576
native "$third" build "$work/large.cl" main --allow-procedures -o - > "$work/bytes"
cmp "$work/large" "$work/bytes"
native "$work/large" > "$work/actual"
test "$(wc -c < "$work/actual")" -eq 1032192

# Also build the general-purpose front end and use its interpreter.
build clc compiler/compiler.cl main --allow-procedures
expect_line 50 "$work/clc" run examples/checkout.cl checkout 80 30 --strict
native "$work/clc" graph "$project" > "$work/front.json"
native "$third" graph "$project" > "$work/self.json"
cmp "$work/front.json" "$work/self.json"
echo 'macOS arm64 bootstrap and runtime checks passed'
