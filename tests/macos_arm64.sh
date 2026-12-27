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

cat compiler/checked.cl tests/window_equivalence.cl > "$work/strict.cl"
native "$third" check "$work/strict.cl" --strict > "$work/windows-proof"
break_body windowSource 'first > -1' 'first >= -1' 'proof-required WindowSource'
break_body windowSource '? -capacityLimit' '? 1-capacityLimit' 'proof-required WindowSource'
break_body sliceGap 'lowGap >= widthA' 'lowGap > widthA' 'proof-required SliceGap'

check_section machine/storage
cat tests/arm_commit.cl >> "$work/strict.cl"
native "$third" check "$work/strict.cl" --strict > "$work/commit-proof"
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

check_section macos/heap
break_body armWidthForm 'moveId ? -2' 'moveId ? 2' 'proof-required ArmWidthForm'
break_body armWidthName 'form<0 ? -1048577' 'form<0 ? -1048576' 'update-value width'

check_section macos/assembler
break_body mInit 80000 80001 'update-value nextLabel'
break_body a64Address 'binding/4' 'binding/8' 'proof-required A64Address'
break_body a64Word 'address-p' 'address-p+4' 'proof-required A64Word'
break_body a64Word condition+1 condition+2 'proof-required A64Word'
break_body a64Address 33554432 33554431 'update-value position'
break_body a64Commit '128+encoded' '127+encoded' 'update-value slotCell'
break_body a64Commit 70368744177664 70368744177663 'update-value slotCell'
break_body a64Commit 'position\[1\]+(encoded' 'position[1]+1+(encoded' 'update-value position'
break_body a64Commit '17\*far' '16*far' 'update-value slotCell'
break_body a64Word 536870912 536870911 'proof-required A64Word'
break_body armHexNext '==6' '==7' 'proof-required ArmHexNext'
break_body a64Word '112 ? 17' '112 ? 16' 'proof-required A64Word'
break_body a64Word 1024 1023 'proof-required A64Word'
break_body armOctet '16+' '15+' 'proof-required ArmOctet'

check_section macos/entry macos/lowering
break_body armDivisionGuard 3f0001ea 1f0000ea 'proof-required ArmDivisionGuard'
break_body armDivisionGuard 000042fa 000041fa 'proof-required ArmDivisionGuard'
break_body armCount 3531603968 3531603969 'proof-required ArmCount'
break_body armCount '1024\*index' '512*index' 'proof-required ArmCount'
break_body armCallee 69000 69001 'output-range armCallee'
break_body armReserve 'bl heap_try' 'bl heap_alloc' 'proof-required ArmReserve'
break_body armDescriptor '1025+position' '1024+position' 'proof-required ArmDescriptor'
break_body armDivisionGuard 0200b0f2 0200a0f2 'proof-required ArmDivisionGuard'
break_body armDivisionGuard 0200f0f2 0200e0f2 'proof-required ArmDivisionGuard'
break_body armArithmetic 000001ab 000001eb 'proof-required ArmArithmetic'
break_body armArithmetic 'b.vs' 'b.vc' 'proof-required ArmArithmetic'
break_body armArithmetic '1fc020eb' '1fc020ea' 'proof-required ArmArithmetic'
break_body armArithmetic e0179f9a e0079f9a 'proof-required ArmArithmetic'
break_body armArithmetic e0079f9a e0179f9a 'proof-required ArmArithmetic'
break_body armArithmetic 4080019b 4080019a 'proof-required ArmArithmetic'
break_body armArithmetic length compare 'proof-required ArmArithmetic'
break_body armArithmetic e0a79f9a e0b79f9a 'proof-required ArmArithmetic'
break_body armArithmetic join span 'proof-required ArmArithmetic'
break_body armArithmetic compare span 'proof-required ArmArithmetic'
break_body armSliceGuard 'b.lo bad' 'b.hs bad' 'postcondition ArmSliceGuard'
break_body armReady 1048572 1048576 'proof-required ArmReady'
break_body armReady c1000054 a1000054 'proof-required ArmReady'
break_body armRef 'b.hs bad' 'b.hi bad' 'proof-required ArmRef'
break_body armRef 'b.hi bad' 'b.hs bad' 'proof-required ArmRef'
break_body armRef 40f9 00f9 'proof-required ArmRef'
break_body armRef 000c018b 000c008b 'proof-required ArmRef'
break_body armAction '"while"' '"do"' 'proof-required ArmAction'
break_body armFinish 00f9 40f9 'proof-required ArmFinish'
break_body armFinish e10741f8 e00741f8 'proof-required ArmFinish'
break_body armFinish 'bl copy' 'bl span' 'proof-required ArmFinish'
break_body armFinish 'bl heap_move' 'bl heap_alloc' 'proof-required ArmFinish'
break_body armNodeStore 1024 1023 'proof-required ArmNodeStore'

check_section macos/entry
break_body armFirstField 'entryOK==1' 'entryOK==0' 'proof-required ArmFirstField'
break_body armFieldName mNextOutput mOutput 'proof-required ArmFieldName'
break_body armNextField 'step<=3' 'step<=4' 'proof-required ArmNextField'
break_body armNextField 'step==6' 'step==7' 'proof-required ArmNextField'
break_body armNextField 'step<=5' 'step<=6' 'proof-required ArmNextField'
break_body armFrame f403002a f003002a 'postcondition ArmFrame'
break_body armLoad 1024 1023 'proof-required ArmLoad'
break_body armRecord e10bbfa9 e107bfa9 'postcondition ArmRecord'
break_body armRecord e00f1ff8 e0871ff8 'postcondition ArmRecord'
break_body armRecord 080100aa 080101aa 'postcondition ArmRecord'
break_body armArguments 22 21 'proof-required ArmArguments'
break_body armArguments 131072 131073 'proof-required ArmArguments'
break_body armArguments b.eq b.ne 'proof-required ArmArguments'
break_body armTag '4\*width' '3*width' 'proof-required ArmTag'
break_body armTag 'writes==0' 'writes==1' 'postcondition ArmTag'
break_body armFrame 0a0080d2 0a0080d3 'proof-required ArmFrame'
break_body armFrame a00b41f9 a00341f9 'proof-required ArmFrame'
break_body armFrame 080080d2 280080d2 'postcondition ArmFrame'
break_body armCallExit 13 12 'proof-required ArmCallExit'
break_body armCallExit 4097 4096 'proof-required ArmCallExit'
break_body armFrame fd7bbfa9 fd7bbfa8 'postcondition ArmFrame'
break_body armFrame a01f00f9 a01b00f9 'proof-required ArmFrame'
break_body armEpilogue fd7bc1a8 fd7bc1a9 'postcondition ArmEpilogue'
break_body armReturn store1 store0 'proof-required ArmReturn'
break_body armPack a1ffff54 81ffff54 'postcondition ArmPack'
break_body armPublish 214081d2 204081d2 'postcondition ArmPublish'
break_body macBuiltin e30741f8 e20741f8 'proof-required MacBuiltin'
break_body macBuiltin rt_ rr_ 'proof-required MacBuiltin'

check_section macos/entry macos/runtime
break_body armStorage 8192 8191 'proof-required ArmStorage'
break_body armStorage 25601 25600 'proof-required ArmStorage'
break_body armRead 9f0610f1 9f0a10f1 'postcondition ArmRead'
break_body armRead 'b.ls bad' 'b.lo bad' 'postcondition ArmRead'
break_body armRead 0a808cd2 0a008cd2 'postcondition ArmRead'
break_body armRead 'b.hs bad' 'b.hi bad' 'postcondition ArmRead'
break_body armRead b57b75f8 b57b74f8 'postcondition ArmRead'
break_body armRead 150700f9 150300f9 'postcondition ArmRead'
break_body armRead 1b0c148b 1b08148b 'postcondition ArmRead'
break_body armRead io_integer io_string 'postcondition ArmRead'
break_body armRead 'b.lt bad' 'b.gt bad' 'postcondition ArmRead'
break_body armRead 'b.gt bad' 'b.lt bad' 'postcondition ArmRead'
break_body armRead 808700f8 808300f8 'postcondition ArmRead'
break_body armRead 'bl length' 'bl copy' 'postcondition ArmRead'
break_body armRead 'b.ne bad' 'b.eq bad' 'postcondition ArmRead'
break_body armDisplay 'bl heap_answer' 'bl heap_done' 'postcondition ArmDisplay'
break_body armDisplay io_string io_decimal 'proof-required ArmDisplay'
break_body armDisplay bf027ff2 bf027ef2 'postcondition ArmDisplay'
break_body armDisplay 'bl heap_space' 'bl heap_done' 'postcondition ArmDisplay'
break_body armDisplay 808640f8 808240f8 'postcondition ArmDisplay'
break_body armGuards 4afd45d3 4afd44d3 'postcondition ArmGuards'
break_body armGuards 1f017ff2 1f0140f2 'postcondition ArmGuards'
break_body armGuards ff007ff2 ff0040f2 'postcondition ArmGuards'
break_body armGuards 'b.ls next' 'b.lo next' 'postcondition ArmGuards'
break_body armGuards 'b.hi fault:update-alias' 'b.hs fault:update-alias' 'postcondition ArmGuards'
break_body armGuards e10bc1a8 e107c1a8 'postcondition ArmGuards'
break_body armGuards 'b.lt fault:argument-range' 'b.gt fault:argument-range' 'postcondition ArmGuards'
break_body armGuards 'b.gt fault:argument-range' 'b.lt fault:argument-range' 'postcondition ArmGuards'
break_body armGuards 'b.gt cell' 'b.ne cell' 'postcondition ArmGuards'
break_body armGuards 'b.hi fault:string-length' 'b.hs fault:string-length' 'postcondition ArmGuards'
break_body armGuards a07b2bf8 a07b6bf8 'postcondition ArmGuards'
break_body armGuards 80015fd6 c0035fd6 'postcondition ArmGuards'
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
break_body armRuntime 'b.hi heap_refuse' 'b.hs heap_refuse' 'proof-required ArmRuntime'
break_body armRuntime 011000d4 011100d4 'proof-required ArmRuntime'
break_body armRuntime 'label intern' 'label insert' 'postcondition ArmRuntime'
break_body armRuntime 'label stream_write' 'label stream_raw' 'proof-required ArmRuntime'
break_body armRuntime 'e007bfa9 c0035fd6' 'e007bfa9 c0035fd5' 'proof-required ArmRuntime'

check_section macos/session
break_body armSession 'store0@ mHost' 'store0@ mOutput' 'proof-required ArmSession'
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
break_body macDirectory 'sigSize-20' 'sigSize-19' 'update-value fields'
break_body macDirectoryPrefix 0000006c 0000006b 'proof-required MacDirectoryPrefix'
break_body macDirectoryPrefix 2002000c 2002000d 'proof-required MacDirectoryPrefix'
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
break_body armReportMode 'exemptions' 'contracts' 'proof-required ArmReportMode'
break_body armTakeOption 'position+width' 'position+1' 'proof-required ArmTakeOption'
break_body armTakeOption 'width==2 ? value' 'width==1 ? value' 'update-value cell'
break_body armRequest 'nextPath==dash' 'nextPath!=dash' 'update-value outputCell'
break_body armRequest 'platform!=2' 'platform!=1' 'proof-required ArmRequest'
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

# The self ABI requires an unverified zero-argument procedure named machine.
reject 1 'zero-argument procedure' "$third" build "$project" armUsage --allow-procedures --self -o "$work/invalid"
reject 1 'zero-argument procedure' "$third" build "$project" mBlock --allow-procedures --self -o "$work/invalid"
reject 1 'invalid self interface' "$third" build "$project" mExemptions --allow-procedures --self -o "$work/invalid"
test ! -e "$work/invalid"

# A pre-session compiler has exactly the four base buffers. Check the
# native host ID, malformed extensions and first-error precedence with
# matching project locks generated only for these temporary sources.
cat > "$work/abi.clproj" <<'EOF'
project ["abi.cl"];
contracts "contracts.json";
effects "effects.json";
EOF
cat > "$work/base.cl" <<'EOF'
buffer mImage[1048576];
buffer mImage2[1048576];
buffer mHost[1];
buffer mOutput[1];
unverified proc machine() uses [mHost,mImage,mImage2,mOutput,num,put] {
    [mHost,mImage,mImage2,mOutput,num] num(mHost[0]+mImage[0]+mImage2[0]+mOutput[0]);
    [put] return put("\n");
}
EOF
abi_locks() {
    for report in contracts effects; do
        native "$third" "preview-$report" "$work/abi.clproj" > "$work/$report.json" 2> "$work/preview"
    done
    native "$third" exemptions "$work/abi.clproj" > "$work/abi.clproj.limits.json"
}
cp "$work/base.cl" "$work/abi.cl"
abi_locks
build legacy "$work/abi.clproj" machine --allow-procedures --self
expect_line 2 "$work/legacy"
{ echo 'buffer mNextOutput[1];'; cat "$work/base.cl"; } > "$work/abi.cl"
abi_locks
reject 1 'invalid self session interface' "$third" build "$work/abi.clproj" machine --allow-procedures --self -o "$work/invalid"
{ echo 'buffer mNextOutput[2];'; sed 's/mImage2\[1048576\]/mImage2[1048575]/' "$work/base.cl"; } > "$work/abi.cl"
abi_locks
reject 1 'invalid self interface' "$third" build "$work/abi.clproj" machine --allow-procedures --self -o "$work/invalid"
test ! -e "$work/invalid"

# An invalid option does not advance into the next option or open a file.
reject 2 'clself build' "$third" check examples/checkout.cl --strict --strict
reject 2 'clself build' "$third" build examples/checkout.cl checkout --target
reject 2 'clself build' "$third" build examples/checkout.cl checkout -o ''
reject 2 'clself build' "$third" build examples/checkout.cl checkout --strict --allow-procedures -o "$work/invalid"
reject 2 'clself build' "$third" build examples/checkout.cl checkout --self -o "$work/invalid"
reject 2 'clself build' "$third" build examples/checkout.cl checkout --target linux-amd64 -o "$work/invalid"
test ! -e "$work/invalid"
check_section macos/cli
build take "$work/strict.cl" armTakeOption --strict
expect_line '5 7' "$work/take" 0 2 7 3 5
expect_line '5 1' "$work/take" 0 1 0 4 5
expect_line '6 0' "$work/take" 0 2 0 4 5
expect_line '6 1' "$work/take" 1 1 0 4 5
build request "$work/strict.cl" armRequest --strict
expect_line '1 0' "$work/request" 0 0 1 1 0 0 0 17 1 0 12 12 1 2
expect_line '1 19' "$work/request" 0 0 1 1 0 0 0 17 1 0 19 12 1 2
expect_line '-1 0' "$work/request" 0 0 0 0 0 0 0 0 1 0 19 12 0 2

# Check the first and last frame slots, and both passes over arguments.
check_section macos/entry
build frame "$work/strict.cl" armFrame --strict
expect_line 'hex f403002a 33200091 fd7bbfa9 ff0308d1 fd030091 080080d2;' "$work/frame" -3 8
reject 2 '' "$work/frame" -4 8
build first_field "$work/strict.cl" armFirstField --strict
expect_line 0 "$work/first_field" 0 0
expect_line -1 "$work/first_field" 1 0
expect_line 2 "$work/first_field" 1 1
build field_name "$work/strict.cl" armFieldName --strict
build next_field "$work/strict.cl" armNextField --strict
field=2
for key in mImage mImage2 mHost mOutput mNextOutput currentFn pureCount proofHits incremental; do
    expect_line "$key" "$work/field_name" "$field"
    cells=1
    if [ "$field" -le 3 ]; then cells=1048576; fi
    next=$((field+1))
    if [ "$field" -eq 10 ]; then next=1; fi
    expect_line "$next" "$work/next_field" "$field" "$cells"
    error=-1
    if [ "$field" -ge 6 ]; then error=-2; fi
    expect_line "$error" "$work/next_field" "$field" 2
    if [ "$field" -eq 6 ]; then error=0; fi
    expect_line "$error" "$work/next_field" "$field" 0
    field=$((field+1))
done
reject 2 '' "$work/next_field" 11 1
build tag "$work/strict.cl" armTag --strict
expect_line 0 "$work/tag" 0 0 ''
expect_line 1 "$work/tag" 0 0 '$string'
expect_line 4 "$work/tag" 1 0 ''
expect_line 6 "$work/tag" 1 1 ''
expect_line 4096 "$work/tag" 1024 0 ''
expect_line 4098 "$work/tag" 1024 16 ''
reject 2 '' "$work/tag" 0 1 ''
reject 2 '' "$work/tag" 1 0 '$string'
reject 2 '' "$work/tag" 1025 0 ''

# Argument records are 22 bytes and cleanup records 13 bytes.
pushes='hex a00340f9 e00f1ff8;hex a00740f9 e00f1ff8;hex a00b40f9 e00f1ff8;hex a00f40f9 e00f1ff8;hex a01340f9 e00f1ff8;hex a01740f9 e00f1ff8;hex a01b40f9 e00f1ff8;hex a01f40f9 e00f1ff8;'
drops='hex ff430091;hex ff830091;hex ffc30091;hex ff030191;hex ff430191;hex ff830191;hex ffc30191;hex ff030291;'
build push_args "$work/strict.cl" armArguments --strict
expect_line '' "$work/push_args" 0 0 131072 "$pushes"
expect_line "hex 1f0000ea;b.eq bad;$pushes" "$work/push_args" 8 1 131072 "$pushes"
expect_line 'hex 1f0000ea;b.eq fault:precondition;hex a00340f9 e00f1ff8;' "$work/push_args" 1 131071 131073 "$pushes"
reject 2 '' "$work/push_args" 8 0 131073 "00$pushes"
reject 2 '' "$work/push_args" 0 0 131071 "$pushes"
build drop_args "$work/strict.cl" armCallExit --strict
expect_line '' "$work/drop_args" 0 0 "$drops"
expect_line 'hex ff430091;' "$work/drop_args" 1 0 "$drops"
expect_line 'hex ff030291;bss3 4097;bl copy;' "$work/drop_args" 8 1 "$drops"
reject 2 '' "$work/drop_args" 8 1 "00$drops"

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
# Mode 127 denotes an encoded word or tagged byte. The
# marker after the last byte is four, including for trailing zeroes.
build packet "$work/strict.cl" a64Packet --strict
expect_line 17179869184 "$work/packet" 127 0 0 0 1
expect_line 21474836479 "$work/packet" 127 4294967295 0 4294967295 1
expect_line 1024 "$work/packet" 127 4294967296 0 4294967296 1
expect_line 1279 "$work/packet" 127 4294967551 0 4294967551 1
reject 2 '' "$work/packet" 127 4294967552 0 4294967552 1
reject 2 '' "$work/packet" 127 -1 0 0 1

# MOVN for -1, skip an unchanged lane, then replace the top lane of
# a negative immediate with MOVK. Reject mismatched shifts and bits.
expect_line 6754926560 "$work/packet" 128 -9223372036854775808 0 9223372036854775807 1
reject 2 '' "$work/packet" 128 -9223372036854775808 0 9223372036854775806 1
expect_line 19637731328 "$work/packet" 128 -1 0 0 1
expect_line 2 "$work/packet" 128 4294967296 1 4294967296 65536
expect_line 21256732638 "$work/packet" 158 -281474976710658 3 281474976710657 281474976710656
reject 2 '' "$work/packet" 128 0 4 0 1
reject 2 '' "$work/packet" 128 1 1 1 1
reject 2 '' "$work/packet" 128 -1 0 1 1

build octet_write "$work/strict.cl" macPut --strict
expect_line '4 255 0 2097152 17' "$work/octet_write" 255 66 2097151 17 1024
expect_line '83886079 255 13 1048576 0' "$work/octet_write" 0 13 1048575 0 21474836479
reject 2 '' "$work/octet_write" 0 0 2097152 0 1024
reject 2 '' "$work/octet_write" 0 0 2097149 0 17179869184

# Exercise the same two-bank writer used by the compiler. The low
# two bytes of 0x01020304 precede the boundary, the high two follow it.
check_section machine/storage machine/bindings machine/symbols macos/assembler
cat "$work/strict.cl" > "$work/writer.cl"
sed -n '/^buffer /,$p' compiler/machine/storage.cl >> "$work/writer.cl"
sed -n '/^unverified proc mPatch/,$p' compiler/macos/assembler.cl >> "$work/writer.cl"
cat >> "$work/writer.cl" <<'EOF'
unverified proc main() uses [mPos,mPatch,mImage,mImage2,num,put] {
    [mPos] mPos[0] = 1048574;
    [mPatch] mPatch(16909060,127);
    [mPatch] mPatch(4294967296,127);
    [mPatch] mPatch(4294967551,127);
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
build commit "$work/strict.cl" a64Commit --strict
expect_line '0 2097152 523264 70368643514255 0' "$work/commit" 2097148 523263 0 0 262143 15 0
expect_line '0 2097152 523264 70368509296638 140737253474302' "$work/commit" 2097144 523262 0 0 262143 126 0
reject 2 '' "$work/commit" 2097148 0 0 0 262143 126 0
reject 2 '' "$work/commit" 4097 0 0 0 1 15 0
reject 2 '' "$work/commit" 4096 0 0 0 262144 15 0
reject 2 '' "$work/commit" 4096 0 0 0 1 16 0
reject 2 '' "$work/commit" 4096 1 0 0 1 15 0
reject 2 '' "$work/commit" 4096 0 0 1 1 15 0

# An unresolved destination can span the rest of the two MiB image.
# A known code label at 4096 (binding 16385) allows exactly -1 MiB.
expect_line '0 1048580 2 35184237871249 105552982048913' "$work/commit" 1048572 0 0 0 1 0 0
expect_line '0 1048580 1 35184372088960 0' "$work/commit" 1048576 0 0 0 1 0 0
expect_line '0 1052676 1 35321811042445 0' "$work/commit" 1052672 0 0 0 1 13 16385
expect_line '0 1052684 2 35321945260190 105690689437854' "$work/commit" 1052676 0 0 0 1 13 16385
reject 2 '' "$work/commit" 2097148 0 0 0 1 0 16385
reject 2 '' "$work/commit" 4096 0 0 0 1 0 16386
reject 2 '' "$work/commit" 4096 524288 0 0 1 15 0
reject 2 '' "$work/commit" 4096 0 1 0 1 15 0

# Records at 4096 with label 1 use BL (15), ADRP+ADD (32) or STR (96).
# Code starts at 4096, literals at 16384 and BSS after eight data bytes.
build address "$work/strict.cl" a64Address --strict
expect_line '4096 4096 19' "$work/address" 0 19 16385 137438953615 16384 8
expect_line '16387 4096 19' "$work/address" 0 19 15 137438953632 16384 8
expect_line '16400 4096 19' "$work/address" 0 19 34 137438953696 16384 8
reject 2 '' "$work/address" 0 19 0 137438953615 16384 8
reject 2 '' "$work/address" 0 19 16389 137438953615 16384 8
reject 2 '' "$work/address" 0 19 15 137438953615 16384 8
reject 2 '' "$work/address" 0 19 35 137438953632 16384 8
reject 2 '' "$work/address" 0 19 6 137438953696 16384 8
# Bit 46 selects the next word without admitting a header address
# or a second word on a single-instruction relocation.
expect_line '16387 4100 19' "$work/address" 0 19 15 70506183131296 16384 8
reject 2 '' "$work/address" 0 19 15 70368744177824 16384 8
reject 2 '' "$work/address" 0 19 16385 70506183131279 16384 8
# A single word fits at 16380. A pair would overrun __TEXT.
expect_line '4096 16380 19' "$work/address" 0 19 16385 549621596303 16384 8
reject 2 '' "$work/address" 0 19 16385 549621596320 16384 8

# A long branch begins with B.!cond +8, then B relative to the second word.
build word "$work/strict.cl" a64Word --strict
expect_line 1409286209 "$work/word" 4096 1052672 17 0
expect_line 1409286220 "$work/word" 4096 1052672 30 0
expect_line 402391039 "$work/word" 4096 1052676 17 1
expect_line 1417674752 "$work/word" 4096 1052672 0 0
expect_line 1417674720 "$work/word" 1052668 4096 0 0
reject 2 '' "$work/word" 1052672 4096 0 0
reject 2 '' "$work/word" 4096 1052676 0 0
reject 2 '' "$work/word" 4096 4100 15 1

# STR X16 uses X17 as the ADRP base. Only ADD accepts a byte offset.
expect_line 4026531857 "$work/word" 16392 4096 112 0
expect_line 4177528368 "$work/word" 16392 4100 112 1
expect_line 2432699425 "$work/word" 16387 4100 33 1
reject 2 '' "$work/word" 16387 4100 65 1
reject 2 '' "$work/word" 16387 4100 97 1

build octet "$work/strict.cl" armOctet --strict
expect_line 4294967471 "$work/octet" 97 102
reject 2 '' "$work/octet" 97 103

build hex_next "$work/strict.cl" armHexNext --strict
expect_line 9 "$work/hex_next" '01234567 89abcdef' 6
expect_line 18 "$work/hex_next" '01234567 89abcdef' 15
reject 2 '' "$work/hex_next" '01234567-89abcdef' 6
reject 2 '' "$work/hex_next" '0123456' 0
reject 2 '' "$work/hex_next" '01234567 89abcdef' 8

# The lazy literal branch follows TST. Its width changes exactly
# when that branch reaches one MiB.
check_section macos/entry macos/lowering
build ready "$work/strict.cl" armReady --strict
expect_line 'hex 1f0000ea 40000054 06000014;' "$work/ready" 1048568
expect_line 'hex 1f0000ea c1000054;' "$work/ready" 1048572

# The last valid frame slot is 63. A full frame may still return.
offsets=03070b0f13171b1f23272b2f33373b3f43474b4f53575b5f63676b6f73777b7f83878b8f93979b9fa3a7abafb3b7bbbfc3c7cbcfd3d7dbdfe3e7ebeff3f7fbff
build store "$work/strict.cl" armFinish --strict
encoding="${offsets}0123456789abcdef"
expect_line 'hex a0ff00f9;' "$work/store" 2 0 63 0 1 "$encoding" 0 0
expect_line 'hex a01f40f9;bl heap_alloc;hex a0ff00f9;' "$work/store" 2 0 63 0 1 "$encoding" -1048576 7
expect_line 'bl heap_move;hex a0ff00f9;' "$work/store" 2 0 63 0 1 "$encoding" -1048577 7
expect_line 'hex a01f40f9;bl heap_alloc;hex a0ff00f9;' "$work/store" 2 0 63 0 1 "$encoding" -1048578 7
expect_line 'hex e00340f9;hex a0ff00f9;' "$work/store" 2 0 63 0 1 "$encoding" -1052738 7
reject 2 '' "$work/store" 2 0 63 0 1 "$encoding" -1052739 7
expect_line 'hex a00300f9;hex 018080d2 1f8400f8 210400f1 c1ffff54;' "$work/store" 2 0 0 0 1 "$encoding" 1024 0
expect_line 'b heap_return;' "$work/store" 4 0 64 0 1 "$encoding" 0 0
expect_line 'bl heap_release;' "$work/store" 7 0 64 0 1 "$encoding" 0 0
reject 2 '' "$work/store" 2 0 64 0 1 "$encoding" 0 0
reject 2 '' "$work/store" 2 0 0 0 1 "00$encoding" 0 0
reject 2 '' "$work/store" 2 0 0 0 1 "$encoding" -1048576 8

check_section macos/images
# Two VM pages cover eight hash slots. Reserve a page after __TEXT.
build directory "$work/strict.cl" macDirectory --strict
expect_line '0 384 364 8 32768 16384 6 7 8 9 10 11 12 13 14 15' "$work/directory" 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 32768 384 16384
reject 2 '' "$work/directory" 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 32768 383 16384
reject 2 '' "$work/directory" 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 32768 384 32768
# The raw rotation and XOR inputs must not underflow either subtraction.
build step "$work/strict.cl" macStep --strict
expect_line '0 1 0 0 0 1 0 0 0' "$work/step" 0 0 0 0 0 0 0 0 1 0 0 0 0 0
reject 2 '' "$work/step" 0 0 0 0 0 0 0 0 0 0 0 1 0 0
reject 2 '' "$work/step" 0 0 0 0 0 0 0 0 0 0 0 0 0 1
build link_start "$work/strict.cl" macStartLink --strict
expect_line '4 -1 16384' "$work/link_start" 80000 4100 0
expect_line '0 -1 16384' "$work/link_start" -1 4100 0
expect_line '0 80000 16384' "$work/link_start" 80000 4096 0

# Keep whitespace in literal operands, including the empty string.
check_section macos/entry macos/runtime
build field "$work/strict.cl" armField --strict
expect_line ' text' "$work/field" 'lit0  text;' 5 10 59
expect_line '' "$work/field" 'lit1 ;' 5 5 59
reject 2 '' "$work/field" 'lit0 text' 5 9 59
reject 2 '' "$work/field" 'lit0 text;' 6 9 59
build scratch "$work/strict.cl" armScratch --strict
expect_line -4097 "$work/scratch" bss3 4097
reject 2 '' "$work/scratch" bss3 4210688
reject 2 '' "$work/scratch" bss1 4097

# Named heap locals round-trip through the same graph as the AMD64
# reader. Check cold and incremental emission with the host tools hidden.
sh tests/heap_transfer.sh "$third"
sed '/var owned/s/.*/& [owned] owned[0]=101;/' examples/heap_move.cl > "$work/over.cl"
reject 1 'local-range owned' "$third" check "$work/over.cl" --strict
sed 's/100 = initial;/100 = initial[0,1];/' examples/heap_move.cl > "$work/slice-move.cl"
reject 1 'move-source initial' "$third" check "$work/slice-move.cl" --strict
sed 's/\[frozen,n\] var saved/[] var result/' examples/heap_move.cl > "$work/missing.cl"
reject 1 'missing-dependency frozen' "$third" check "$work/missing.cl" --strict
heap=examples/heap.cl
build back "$heap" heapBack --strict
expect_line 0 "$work/back" 0 0 42
expect_line -42 "$work/back" 1000000 999999 -42
build churn "$heap" churn --strict
expect_line 1000 "$work/churn" 500000 1000
native "$third" graph "$heap" --strict > "$work/heap.json"
grep -Fq '[["heap","n"],-100,100]' "$work/heap.json"
native "$third" source "$heap" --strict > "$work/direct.cl"
native "$third" source "$work/heap.json" --strict > "$work/round.cl"
cmp "$work/direct.cl" "$work/round.cl"
build reloaded "$work/heap.json" heapBack --strict
cmp "$work/back" "$work/reloaded"
printf '%s\n' "$work/back-warm" | native "$third" build "$heap" heapBack \
    --incremental --strict -o "$work/back-first" > "$work/out" 2> "$work/heap-session"
grep -q '^incremental verified=0 proof_hits=3' "$work/heap-session"
cmp "$work/back" "$work/back-first"
cmp "$work/back" "$work/back-warm"

# Both arms reuse frame slots. Check explicit release, a fresh mapping,
# normal fallthrough and a return that unwinds two lexical scopes.
cat > "$work/arms.cl" <<'SOURCE'
intent Arms(n:1..9, choice:0..1) -> 7..8 { uses []; ensures result==7+choice; }
proc arms implements Arms {
    [n] var outer[heap n]:0..9=0;
    [outer] outer[0]=7;
    [choice] if (choice==0) {
        [n] var first[heap n]:0..9=0;
        [first] first[0]=9;
        [first] release first;
        [n] var last[heap n]:0..9=0;
        [last,outer] last[0]=outer[0];
    } else {
        [n] var other[heap n]:0..9=0;
        [other,outer] other[0]=outer[0]+1;
        [other] return other[0];
    }
    [outer] return outer[0];
}
SOURCE
build arms "$work/arms.cl" arms --strict
expect_line 7 "$work/arms" 9 0
expect_line 8 "$work/arms" 9 1

# A store at the final cell must preserve its neighbor. The same
# program with the destination moved back by one cannot prove 7.
build edge examples/heap_regions.cl across --strict
expect_line 7 "$work/edge" 1048576 0
expect_line 7 "$work/edge" 1048576 1
sed '/var step/s/1048575/1048574/' examples/heap_regions.cl > "$work/inside.cl"
reject 1 'proof-required Across' "$third" check "$work/inside.cl" --strict
sed '/var step/s/a\[1,1\]/a[1048575,1]/' examples/heap_regions.cl > "$work/shared.cl"
reject 1 update-alias "$third" check "$work/shared.cl" --strict

cat > "$work/names.cl" <<'SOURCE'
intent Names(heap:1..8) -> 0..0 { uses []; ensures result==0; }
proc names implements Names {
    [heap] var small[heap]:0..9=0;
    [heap] var large[heap heap]:0..9=0;
    [small] release small;
    [large] return large[0];
}
SOURCE
build names "$work/names.cl" names --strict
expect_line 0 "$work/names" 8
sed 's/out: 0..0 = copy(a\[1048575,1\]/out: 0..0 = copy(a[0,1]/' examples/heap_regions.cl > "$work/alias.cl"
reject 1 update-alias "$third" check "$work/alias.cl" --strict
sed 's/\["heap","n"\]/["wrong","n"]/' "$work/heap.json" > "$work/wrong.json"
reject 1 expected-integer "$third" check "$work/wrong.json" --strict

heap_error() {
    printf '%s\n' "intent E($1) -> 0..9 { uses []; ensures $2; }" \
        "proc e implements E { $3 }" > "$work/probe.cl"
    reject 1 "$4" "$third" build "$work/probe.cl" e --strict -o "$work/invalid"
    test ! -e "$work/invalid"
}
heap_error 'n:0..1048577' 'result==0' '[n] var a[heap n]:0..9=0; [] return 0;' 'array-size n'
heap_error 'n:1..2' 'result==0' '[] var a[heap n]:0..9=0; [] return 0;' 'missing-dependency n'
heap_error 'n:1..2' 'result==0' '[] var m=1; [m] var a[heap m]:0..9=0; [] return 0;' 'unknown-value m'
heap_error 'n:1..1048576' 'result>=0' '[n] var a[heap n]:0..9=0; [a] return a[1024];' 'index-range a'
heap_error 'n:1..2' 'result>=0' '[n] var a[heap n]:0..9=0; [a] release a; [a] return a[0];' 'released a'
heap_error 'n:3000..500000' 'result==0' '[n] var a[heap n]:0..9=0; [a] a[2000]=1; [a] return a[2000];' 'postcondition E'
heap_error 'n:3000..500000,i:1024..2999,j:1024..2999' 'result==7' \
    '[n] var a[heap n]:0..9=0; [a,i] a[i]=7; [a,j] a[j]=3; [a,i] return a[i];' 'proof-required E'

# A lane reads the previous lane's writes. Scalar reduction and a
# dynamic subscript must not be rewritten as simultaneous assignments.
lanes=examples/integer_lanes.cl
build lanes "$lanes" prefixSum --strict
expect_line -34 "$work/lanes" -10
expect_line 26 "$work/lanes" 5
expect_line 46 "$work/lanes" 10
native "$third" graph "$lanes" --strict > "$work/lanes.json"
build replay "$work/lanes.json" prefixSum --strict
cmp "$work/lanes" "$work/replay"
printf '%s\n' "$work/lanes-warm" | native "$third" build "$lanes" prefixSum \
    --strict --incremental -o "$work/initial" > "$work/out" 2> "$work/log"
cmp "$work/lanes" "$work/initial"
cmp "$work/lanes" "$work/lanes-warm"
grep -q '^incremental verified=0 proof_hits=1' "$work/log"

cat > "$work/dynamic.cl" <<'EOF'
intent Shift() -> 1..1 { uses []; ensures result==1; }
proc shift implements Shift {
    [] var a[3]:0..1=0;
    [a] (a[a[0],2])=1;
    [a] return a[2];
}
EOF
build dynamic "$work/dynamic.cl" shift --strict
expect_line 1 "$work/dynamic"

# A complete call argument borrows a slice even through parentheses.
# A separate slice in the same expression expands into scalar reads.
cat > "$work/borrow.cl" <<'EOF'
intent Get(x[2]:0..4)->0..4 { uses []; ensures result==x[0]; }
fn get implements Get { return [x]=x[0]; }
intent Fold()->0..16 { uses [Get]; ensures result==4; }
proc fold implements Fold {
    [] var data[2]:0..4=0;
    [data] data[0,2]=1;
    [] var total:0..16=0;
    [data,total,get] total=total+get((data[0,2]))+((data[0,2]));
    [total] return total;
}
EOF
build borrow "$work/borrow.cl" fold --strict
expect_line 4 "$work/borrow"
for pair in 'v[0,2] lane-width' 'v[v[0,3],3] lane-width' 'v[9223372036854775807,3] index-range'; do
    sed "s/v\\[0,3\\]/${pair% *}/" "$lanes" > "$work/malformed.cl"
    reject 1 "${pair#* }" "$third" build "$work/malformed.cl" prefixSum --strict -o "$work/invalid"
    test ! -e "$work/invalid"
done
sed 's/\[total,v\]/[total]/' "$lanes" > "$work/malformed.cl"
reject 1 'missing-dependency v' "$third" check "$work/malformed.cl" --strict
awk '{sub(/v\[0,3\]/,"v[0,0]\n"); print}' "$lanes" > "$work/malformed.cl"
reject 1 ':10: slice-length v' "$third" check "$work/malformed.cl" --strict
awk '{sub(/return total;/,"return total " sprintf("%04100d",0) ";"); print}' "$lanes" > "$work/malformed.cl"
reject 1 'expected ;' "$third" check "$work/malformed.cl" --strict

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

# All 1024 cells may change. With seven scalars the final argument is
# argv[1031]. The longest result and 1024 INT64_MIN cells fill the
# large argument mapping, including the trailing newline.
cat > "$work/full.cl" <<'EOF'
intent Full<i64>(a:0..0,b:1..1,c:2..2,data[1024]:-9223372036854775808..0,
                 text:string,d:3..3,e:4..4,f:5..5) -> string {
    uses [];
    updates data[1023] = -9223372036854775808;
    ensures result == text;
}
proc full implements Full {
    [data] data[1023] = -9223372036854775808;
    [text] return text;
}
EOF
build full "$work/full.cl" full --strict
full_text=$(awk 'BEGIN {printf "%04096d",0}')
set -- 0 1 2
i=0
while [ "$i" -lt 1023 ]; do
    set -- "$@" -9223372036854775808
    i=$((i+1))
done
awk 'BEGIN {printf "%04096d",0; for(i=0;i<1024;i++) printf " -9223372036854775808"; print ""}' > "$work/expected"
native "$work/full" "$@" 0 "$full_text" 3 4 5 > "$work/actual"
cmp "$work/expected" "$work/actual"
reject 2 '' "$work/full" "$@" 0 "$full_text" 3 4
reject 2 '' "$work/full" "$@" 0 "$full_text" 3 4 5 6
reject 2 '' "$work/full" "$@" 0 "${full_text}x" 3 4 5
reject 2 '' "$work/full" "$@" 1 "$full_text" 3 4 5
set --

# Test aliasing before any range check or precondition. Read-only views
# may overlap. Put the writer last to exercise both endpoint comparisons.
cat > "$work/views.cl" <<'EOF'
intent Transfer(a[2]:0..9,b[2]:0..9,x:0..9,dst[2]:0..9) -> 0..9 {
    uses [];
    requires x>0;
    updates dst[1] = a[1];
    ensures result == b[0];
}
proc transfer implements Transfer {
    [dst,a] dst[1] = a[1];
    [b] return b[0];
}
buffer cells[4];
unverified proc main() uses [arg,number,cells,transfer,num,put] {
    [arg,number] var src = number(arg(1));
    [arg,number] var dst = number(arg(2));
    [cells,src] cells[src] = 5;
    [cells,arg,number,src] cells[src+1] = number(arg(3));
    [transfer,cells,src,dst,arg,number] var v =
        transfer(cells[src,2],cells[src,2],number(arg(4)),cells[dst,2]);
    [num,v] num(v);
    [num,cells,dst] num(cells[dst+1]);
    [put] return put("\n");
}
EOF
build views "$work/views.cl" main --allow-procedures
expect_line 59 "$work/views" 0 2 9 1
expect_line 50 "$work/views" 2 0 0 9
reject 1 'runtime: update-alias' "$work/views" 0 1 10 0
reject 1 'runtime: update-alias' "$work/views" 2 1 10 0
reject 1 'runtime: update-alias' "$work/views" 0 0 4 1
reject 1 'runtime: argument-range' "$work/views" 0 2 10 0
reject 1 'runtime: argument-range' "$work/views" 2 0 -1 1
reject 1 'runtime: argument-range' "$work/views" 2 0 4 10
reject 1 'runtime: precondition' "$work/views" 0 2 4 0

# A checked command rejects the same precondition as a raw caller.
cat > "$work/precondition.cl" <<'EOF'
intent Nonzero(n:0..2) -> 0..2 {
    uses [];
    requires n>0;
    ensures result==n;
}
fn positive implements Nonzero {
    return [n] = n;
}
EOF
build positive "$work/precondition.cl" positive --strict
expect_line 1 "$work/positive" 1
reject 2 '' "$work/positive" 0
cat >> "$work/precondition.cl" <<'EOF'
unverified proc main() uses [positive] {
    [positive] return positive(0);
}
EOF
build precondition "$work/precondition.cl" main --allow-procedures
reject 1 'runtime: precondition' "$work/precondition"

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

# CCMP may reject the minimum only when the divisor is exactly -1.
cat > "$work/divisor.cl" <<'EOF'
unverified proc main() uses [num,number,arg,put] {
    [number,arg] var x=number(arg(1));
    [number,arg] var y=number(arg(2));
    [num,x,y] num(x/y);
    [put] return put("\n");
}
EOF
build divisor "$work/divisor.cl" main --allow-procedures
expect_line -4611686018427387904 "$work/divisor" -9223372036854775808 2
expect_line 9223372036854775807 "$work/divisor" -9223372036854775807 -1
reject 1 'runtime: invalid division' "$work/divisor" -9223372036854775808 -1
reject 1 'runtime: invalid division' "$work/divisor" 7 0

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
# The complete compiler graph must fit back through the single-file reader.
native "$third" graph "$work/self.json" > "$work/again.json"
cmp "$work/self.json" "$work/again.json"
echo 'macOS arm64 bootstrap and runtime checks passed'
