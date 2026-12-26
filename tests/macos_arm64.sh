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
    for section in "$@"; do
        sed '/^buffer /,$d; /^unverified proc /,$d' "compiler/$section.cl"
    done > "$work/strict.cl"
    native "$third" check "$work/strict.cl" --strict > "$work/check"
}

break_body() {
    sed "/ $1 implements /,/^}/s|$2|$3|" "$work/strict.cl" > "$work/broken.cl"
    if cmp -s "$work/strict.cl" "$work/broken.cl"; then
        echo "Mutation no longer changes $1" >&2
        exit 1
    fi
    reject 1 "$4" "$third" build "$work/broken.cl" "$1" --strict -o "$work/invalid"
    test ! -e "$work/invalid"
}

check_section machine/storage
break_body a64Bits '-1-value' '0' 'proof-required A64Bits'
break_body a64Scale 281474976710656 281474976710655 'proof-required A64Scale'
break_body a64Packet '2097152\*phase' '2097151*phase' 'proof-required A64Packet'
break_body a64Packet '65535-bits' '65534-bits' 'proof-required A64Packet'
break_body a64Packet '1024+value' '1023+value' 'proof-required A64Packet'
break_body macPut 'packet%256' 'packet%255' 'update-value loCell'
break_body macPut '>=1048576' '>1048576' 'update-value hiCell'
break_body macPut 'cursorCell\[0\]+1' 'cursorCell[0]+2' 'update-value cursorCell'

check_section machine/bindings
break_body mDefine ' = binding;' ' = binding-1;' 'update-value cell'
break_body mFresh 'id+1' 'id+2' 'update-value nextLabel'

check_section machine/bindings machine/symbols
break_body macLiteral 'label+1' 'label+2' 'update-value nextLabel'
break_body macLiteral 'value\[0\] = text;' 'value[0] = text-1;' 'update-value value'
break_body macLiteral 'start+n+1' 'start+n' 'update-value cursorCell'
break_body macDefine '4\*position\[0\]+1' '4*position[0]+2' 'update-value cell'
break_body macDefine '4\*offset+2' '4*offset+1' 'update-value cell'

check_section macos/assembler
break_body mInit 80000 80001 'update-value nextLabel'
break_body a64Displacement 'binding/4-p' 'binding/4-p+4' 'proof-required A64Displacement'
break_body a64Branch condition+1 condition+2 'proof-required A64Branch'
break_body a64Relocation '128+kind' '127+kind' 'proof-required A64Relocation'
break_body a64Commit 'position\[1\]+1' 'position[1]+2' 'update-value position'
break_body a64Commit '17\*far' '16*far' 'precondition A64Relocation'
break_body a64Page 536870912 536870911 'proof-required A64Page'
break_body armHexNext '==6' '==7' 'proof-required ArmHexNext'
break_body a64Base 17 16 'proof-required A64Base'
break_body a64PageUse 1024 1023 'proof-required A64PageUse'
break_body armOctet '16+' '15+' 'proof-required ArmOctet'

check_section macos/lowering
break_body armDivisionGuard 3f0001ea 1f0000ea 'proof-required ArmDivisionGuard'
break_body armDivisionGuard 1f0002eb 1f0001eb 'proof-required ArmDivisionGuard'
break_body armArithmetic 000001ab 000001eb 'proof-required ArmArithmetic'
break_body armArithmetic 'b.vs' 'b.vc' 'proof-required ArmArithmetic'
break_body armArithmetic '1fc020eb' '1fc020ea' 'proof-required ArmArithmetic'
break_body a64Comparison '=="==" ? 1' '=="==" ? 0' 'proof-required A64Comparison'
break_body armSliceGuard 'b.lo bad' 'b.hs bad' 'postcondition ArmSliceGuard'
break_body armTruth 'e0179f9a' 'e0079f9a' 'proof-required ArmTruth'
break_body armByteAt 'b.hs bad' 'b.hi bad' 'postcondition ArmByteAt'
break_body armIndexGuard 'b.hi bad' 'b.hs bad' 'postcondition ArmIndexGuard'
break_body armNodeStore 1024 1023 'proof-required ArmNodeStore'

check_section macos/entry
break_body armLoad 1024 1023 'proof-required ArmLoad'
break_body armStore 1024 1023 'proof-required ArmStore'
break_body armArguments a01f40f9 a01b40f9 'proof-required ArmArguments'
break_body armLimit b.lt b.gt 'proof-required ArmLimit'
break_body armFrame a00b41f9 a00341f9 'proof-required ArmFrame'
break_body armOverlap 420001ab 420000ab 'proof-required ArmOverlap'
break_body armDrop 16384 16383 'output-range armDrop'
break_body armFrame fd7bbfa9 fd7bbfa8 'postcondition ArmFrame'
break_body armFrame a01f00f9 a01b00f9 'proof-required ArmFrame'
break_body armEpilogue fd7bc1a8 fd7bc1a9 'postcondition ArmEpilogue'
break_body armPrecondition 'b.eq' 'b.ne' 'proof-required ArmPrecondition'
break_body armReturn store1 store0 'proof-required ArmReturn'
break_body armCapacity 4096 4095 'proof-required ArmCapacity'
break_body armHeader e003002a f003002a 'proof-required ArmHeader'
break_body armAppend f702168b f702168a 'postcondition ArmAppend'
break_body armAppend io_string io_decimal 'proof-required ArmAppend'
break_body armPack a1ffff54 81ffff54 'postcondition ArmPack'
break_body armTransfer io_integer io_string 'proof-required ArmTransfer'
break_body armTransfer b.hs b.hi 'proof-required ArmTransfer'
break_body armTransfer 80d2 00d2 'proof-required ArmTransfer'
break_body armStoreInput 800200f9 800300f9 'proof-required ArmStoreInput'
break_body armPublish 214081d2 204081d2 'postcondition ArmPublish'
break_body macBuiltin e30741f8 e20741f8 'proof-required MacBuiltin'
break_body macBuiltin rt_ rr_ 'proof-required MacBuiltin'

check_section macos/runtime
break_body armField 'code\[start:end\]' 'code[start:end+1]' 'proof-required ArmField'
break_body armScratch 4210688 4210687 'proof-required ArmScratch'
break_body armBranch 'b.ne' 'b.eq' 'proof-required ArmBranch'
break_body armMemory 'store9" ? 105' 'store9" ? 104' 'proof-required ArmMemory'
break_body armStorage 4194305 4194304 'proof-required ArmStorage'
break_body armOutput sys_progress sys_exit 'postcondition ArmOutput'
break_body armInteger 047c429b 047c439b 'postcondition ArmInteger'
break_body armEscape 3f340071 3f380071 'postcondition ArmEscape'
break_body armPool "b.hi pool_invalid" "b.lo pool_invalid" 'postcondition ArmPool'
break_body armJoin 'b.hi bad' 'b.hs bad' 'postcondition ArmJoin'
break_body armConsole 'b sys_exit' 'b bad' 'postcondition ArmConsole'

break_body armCommandRuntime 'armInteger()+armOutput()' 'armOutput()+armInteger()' 'postcondition ArmCommandRuntime'
break_body armSystemRuntime 'label sys_init' 'label sys_read' 'postcondition ArmSystemRuntime'
break_body armSystemRuntime 'interactive==0' 'interactive==1' 'postcondition ArmSystemRuntime'
break_body armInputRuntime 'label intern' 'label insert' 'postcondition ArmInputRuntime'
break_body armOutputRuntime 'label stream_write' 'label stream_raw' 'postcondition ArmOutputRuntime'

check_section macos/session
break_body armSession proof_copy proof_get 'proof-required ArmSession'
break_body armSession rt_cacheGet rt_cachePut 'proof-required ArmSession'
break_body armSession proof_wipe proof_line 'proof-required ArmSession'

check_section macos/images
break_body macSignatureBytes 2097152 2097151 'proof-required MacSignatureBytes'
break_body macDataFile +7 +6 'update-value sizeCell'
break_body macHeaderFields 'text+vmSize' 'text+vmSize+1' 'update-value fields'
break_body macHeaderFields 'sigSize+16383' 'sigSize+8191' 'update-value fields'
break_body macHeaderPrefix 47455a45 47455a46 'postcondition MacHeaderPrefix'
break_body macHeaderPrefix '00000001 00000000' '00004000 00000000' 'proof-required MacHeaderPrefix'
break_body macDirectory '88+20' '88+19' 'update-value fields'
break_body macRotate 4294967296 2147483648 'proof-required MacRotate'
break_body macReadBig 16777216 16777215 'proof-required MacReadBig'
break_body macBig 16777216 16777215 'proof-required MacBig'
break_body macInitialState 1779033703 1779033702 'update-value words'
break_body macXor 134217728 134217727 'proof-required MacXor'
break_body macRound 'n/32' 'n/33' 'update-value pair'
break_body macRound 2576980377 2576980376 'update-value key'
break_body macStartLink 80000 80001 'update-value nextLabel'
break_body macFeed 4294967296 4294967295 'update-value out'
break_body macStep ' = work\[6\];' ' = work[5];' 'update-value work'
break_body macStep 't+sumA' 't+sumA+1' 'update-value work'
break_body macPadding 32768 32769 'proof-required MacPadding'

check_section macos/cli
break_body armOptionWidth 'option==5' 'option==4' 'proof-required ArmOptionWidth'
break_body armUsage 'clself build' 'clself compile' 'postcondition ArmUsage'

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

# A code label leaves the BSS and fresh label cursors untouched.
# Named and anonymous storage share the same eight-byte alignment.
check_section machine/bindings machine/symbols
build literal "$work/strict.cl" macLiteral --strict
expect_line '262143 2097152 65536 8388607 262143 0 262144' "$work/literal" 2097151 65535 0 0 0 262143 0 0
reject 2 '' "$work/literal" 2097151 65535 0 0 0 262143 1 1
reject 2 '' "$work/literal" 0 65536 0 0 0 80000 321 4
reject 2 '' "$work/literal" 0 0 0 0 0 262144 321 4
reject 2 '' "$work/literal" 0 0 0 80000 0 80001 321 4
build define "$work/strict.cl" macDefine --strict
expect_line '0 16385 0 80000' "$work/define" 0 4096 0 0 80000 7 -1
expect_line '71012 34 16 80000' "$work/define" 0 4096 0 1 80000 71012 -8
expect_line '80000 34 17 80001' "$work/define" 0 4096 0 1 80000 80000 -9
reject 2 '' "$work/define" 0 4096 0 2147483640 80000 71012 -8
reject 2 '' "$work/define" 0 4096 0 0 80000 80001 -8
reject 2 '' "$work/define" 0 4096 0 0 80000 71012 -2
reject 2 '' "$work/define" 1 4096 0 0 80000 71012 -1

# Check the last complete word and the last byte independently. Both
# forms must preserve zero payloads and stop at the high marker.
check_section machine/storage
# A negative register denotes an encoded word or tagged byte. The
# marker after the last byte is four, including for trailing zeroes.
build packet "$work/strict.cl" a64Packet --strict
expect_line 17179869184 "$work/packet" -1 0 0 0 1
expect_line 21474836479 "$work/packet" -1 4294967295 0 4294967295 1
expect_line 1024 "$work/packet" -1 4294967296 0 4294967296 1
expect_line 1279 "$work/packet" -1 4294967551 0 4294967551 1
reject 2 '' "$work/packet" -1 4294967552 0 4294967552 1
reject 2 '' "$work/packet" -1 -1 0 0 1

# MOVN for -1, skip an unchanged lane, then replace the top lane of
# a negative immediate with MOVK. Reject mismatched shifts and bits.
build bits "$work/strict.cl" a64Bits --strict
expect_line 9223372036854775807 "$work/bits" -9223372036854775808
expect_line 19637731328 "$work/packet" 0 -1 0 0 1
expect_line 2 "$work/packet" 0 4294967296 1 4294967296 65536
expect_line 21256732638 "$work/packet" 30 -281474976710658 3 281474976710657 281474976710656
reject 2 '' "$work/packet" 0 0 4 0 1
reject 2 '' "$work/packet" 0 1 1 1 1
reject 2 '' "$work/packet" 0 -1 0 1 1

build octet_write "$work/strict.cl" macPut --strict
expect_line '4 255 0 2097152 17' "$work/octet_write" 255 66 2097151 17 1024
expect_line '83886079 255 13 1048576 0' "$work/octet_write" 0 13 1048575 0 21474836479
reject 2 '' "$work/octet_write" 0 0 2097152 0 1024
reject 2 '' "$work/octet_write" 0 0 2097149 0 17179869184

# Exercise the same two-bank writer used by the compiler. The low
# two bytes of 0x01020304 precede the boundary, the high two follow it.
cat compiler/machine/storage.cl - > "$work/writer.cl" <<'EOF'
unverified proc main() uses [mPos,mImm,mImage,mImage2,num,put] {
    [mPos] mPos[0] = 1048574;
    [mImm] mImm(-1,16909060);
    [mImm] mImm(-1,4294967296);
    [mImm] mImm(-1,4294967551);
    [num,mImage] num(mImage[1048574]);
    [num,mImage] num(mImage[1048575]);
    [num,mImage2] num(mImage2[0]);
    [num,mImage2] num(mImage2[1]);
    [num,mImage2] num(mImage2[2]);
    [num,mImage2] num(mImage2[3]);
    [put] put(" ");
    [num,mPos] num(mPos[0]);
    [put] return put("\n");
}
EOF
build writer "$work/writer.cl" main --allow-procedures
expect_line '43210255 1048580' "$work/writer"

# A branch may use the last word. An ADRP pair needs two, and both
# the record index and the image position must fit their fields.
check_section macos/assembler
build relocation "$work/strict.cl" a64Relocation --strict
expect_line 70368643514255 "$work/relocation" 2097148 262143 15
expect_line 70368509296638 "$work/relocation" 2097144 262143 126
reject 2 '' "$work/relocation" 2097148 262143 126
reject 2 '' "$work/relocation" 4097 1 15
reject 2 '' "$work/relocation" 4096 262144 15
reject 2 '' "$work/relocation" 4096 1 16

# An unresolved destination can span the rest of the two MiB image.
# A known code label at 4096 (binding 16385) allows exactly -1 MiB.
build commit "$work/strict.cl" a64Commit --strict
expect_line '0 1048580 1 35184237871249' "$work/commit" 1048572 0 0 1 0 0
expect_line '0 1048580 1 35184372088960' "$work/commit" 1048576 0 0 1 0 0
expect_line '0 1052676 1 35321811042445' "$work/commit" 1052672 0 0 1 13 16385
expect_line '0 1052684 1 35321945260190' "$work/commit" 1052676 0 0 1 13 16385
reject 2 '' "$work/commit" 2097148 0 0 1 0 16385
reject 2 '' "$work/commit" 4096 0 0 1 0 16386
reject 2 '' "$work/commit" 4096 524288 0 1 15 0
reject 2 '' "$work/commit" 4096 0 1 1 15 0

# A long branch begins with B.!cond +8, then B relative to the second word.
build branch "$work/strict.cl" a64Branch --strict
expect_line 1409286209 "$work/branch" 2 17
expect_line 1409286220 "$work/branch" 2 30
reject 2 '' "$work/branch" 1 17
reject 2 '' "$work/branch" 262144 0
reject 2 '' "$work/branch" -262145 0
build displacement "$work/strict.cl" a64Displacement --strict
expect_line -262145 "$work/displacement" 16385 1052676
reject 2 '' "$work/displacement" 16389 4096

build octet "$work/strict.cl" armOctet --strict
expect_line 4294967471 "$work/octet" 97 102
reject 2 '' "$work/octet" 97 103

build hex_next "$work/strict.cl" armHexNext --strict
expect_line 9 "$work/hex_next" '01234567 89abcdef' 6
expect_line 18 "$work/hex_next" '01234567 89abcdef' 15
reject 2 '' "$work/hex_next" '01234567-89abcdef' 6
reject 2 '' "$work/hex_next" '0123456' 0
reject 2 '' "$work/hex_next" '01234567 89abcdef' 8
check_section macos/images
# The raw rotation and XOR inputs must not underflow either subtraction.
build step "$work/strict.cl" macStep --strict
expect_line '0 1 0 0 0 1 0 0 0' "$work/step" 0 0 0 0 0 0 0 0 1 0 0 0 0 0
reject 2 '' "$work/step" 0 0 0 0 0 0 0 0 0 0 0 1 0 0
reject 2 '' "$work/step" 0 0 0 0 0 0 0 0 0 0 0 0 0 1
build link_start "$work/strict.cl" macStartLink --strict
expect_line '4 -1' "$work/link_start" 80000 4100
expect_line '0 -1' "$work/link_start" -1 4100
expect_line '0 80000' "$work/link_start" 80000 4096

# Keep whitespace in literal operands, including the empty string.
check_section macos/runtime
build field "$work/strict.cl" armField --strict
expect_line ' text' "$work/field" 'lit0  text;' 5 10 59
expect_line '' "$work/field" 'lit1 ;' 5 5 59
reject 2 '' "$work/field" 'lit0 text' 5 9 59
reject 2 '' "$work/field" 'lit0 text;' 6 9 59
build scratch "$work/strict.cl" armScratch --strict
expect_line -4097 "$work/scratch" bss3 4097
reject 2 '' "$work/scratch" bss3 4210688
reject 2 '' "$work/scratch" bss1 4097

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
reject 2 'clself build' "$third"
reject 2 'clself build' "$third" check examples/checkout.cl --strict --strict
reject 2 'clself build' "$third" check examples/checkout.cl --require-effects
reject 2 'clself build' "$third" build examples/checkout.cl checkout --self -o "$work/invalid"
reject 2 'clself build' "$third" build examples/stream.cl main --strict --allow-procedures -o "$work/invalid"
reject 2 'clself build' "$third" build examples/checkout.cl checkout -o ''
reject 2 'clself build' "$third" build examples/checkout.cl checkout -o "$work/invalid" --target
test ! -e "$work/invalid"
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

# Exercise all eight argument slots in both a checked command and a
# raw-to-checked call. A permutation of the inputs changes the result.
cat > "$work/arguments.cl" <<'EOF'
intent Weighted(a:1..8,b:1..8,c:1..8,d:1..8,e:1..8,f:1..8,g:1..8,h:1..8) -> 36..288 {
    uses [];
    ensures result == a+2*b+3*c+4*d+5*e+6*f+7*g+8*h;
}
fn weighted implements Weighted {
    return [a,b,c,d,e,f,g,h] = a+2*b+3*c+4*d+5*e+6*f+7*g+8*h;
}
EOF
build arguments "$work/arguments.cl" weighted --strict
expect_line 204 "$work/arguments" 1 2 3 4 5 6 7 8
reject 2 '' "$work/arguments" 1 2 3 4 5 6 7 9
reject 2 '' "$work/arguments" 0 2 3 4 5 6 7 8
cat >> "$work/arguments.cl" <<'EOF'
unverified proc main() uses [num,weighted,put] {
    [num,weighted] num(weighted(1,2,3,4,5,6,7,8));
    [put] return put("\n");
}
EOF
build caller "$work/arguments.cl" main --allow-procedures
expect_line 204 "$work/caller"

build shares examples/partial.cl shares --strict
expect_line -9223372036854775808 "$work/shares" -9223372036854775808 1 1
expect_line -6 "$work/shares" -10 3 2
reject 2 '' "$work/shares" 9223372036854775808 1 1
reject 2 '' "$work/shares" 12 3 4
build forward examples/updates.cl forward --strict
expect_line '20 10 99 30 40' "$work/forward" 10 20 30 40 1 99
build across examples/exchange.cl exchangeAcross --strict
expect_line '2 1 7 3 4 5 6 2' "$work/across" 1 2 3 1 4 5 6 7 3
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

# Check the destination before evaluating a failing right hand side.
cat > "$work/destination.cl" <<'EOF'
buffer values[1];
unverified proc main() uses [values,arg] {
    [values,arg] values[arg(1)=="outside"] = 1/0;
    [] return 0;
}
EOF
build destination "$work/destination.cl" main --allow-procedures
reject 1 'runtime: buffer bounds' "$work/destination" outside
reject 1 'runtime: invalid division' "$work/destination" inside

# Empty and repeated literals are data, even with assembly delimiters.
cat > "$work/literals.cl" <<'EOF'
unverified proc main() uses [put] {
    [put] put(" ; @mHost;hex cffaedfe;lit0 @currentFn;");
    [put] put("");
    [put] put(" ; @mHost;hex cffaedfe;lit0 @currentFn;");
    [put] return put("\n");
}
EOF
build literals "$work/literals.cl" main --allow-procedures
text=' ; @mHost;hex cffaedfe;lit0 @currentFn;'
expect_line "$text$text" "$work/literals"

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
