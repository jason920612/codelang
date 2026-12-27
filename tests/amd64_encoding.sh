#!/bin/sh
# Compile the actual encoder contracts as checked entry points. Compare
# the printed integers with independent little-endian byte sequences.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
{
    sed '/^buffer mImage\[/,$d' compiler/machine/assembler.cl
    cat compiler/machine/spirv.cl
    sed '/^buffer mHost/,$d' compiler/machine/entry.cl
    sed '/^unverified proc mMark/,$d' compiler/machine/amd64_symbols.cl
    sed '/^unverified proc mTransfer/,$d' compiler/machine/runtime.cl
    awk '
        /^intent (SourceFile|SourceLine|SourceOwner|SourceNumber|SourceMarker|PageExtent|DataPage|MachineSeal|MachineMapEntry|MachineApiCall)[(<]/ {emit=1}
        emit {print}
        emit && /^(fn|proc) / {body=1}
        body && /^}/ {body=0; emit=0}
    ' compiler/machine/bookkeeping.cl compiler/machine/syntax.cl compiler/machine/lowering.cl \
      compiler/image_layout.cl compiler/machine/images.cl
} > "$work/ops.cl"
for entry in mIncoming mTracksDepth mReturn mOsExit mRR mPush mPop mBool mBranch mRipHead mMoveHead mMoveStart mMoveTail mPacketSize mPacketRoom mImageIndex mLocal mSlotLoad mHeapBind mHeapLeave mViewSetup mIndexGuard mPushParam mTextExit mViewEnd mMandatory mConsoleStart mAbiTarget mInputProbe mOutputSize mOutputRoom mOutputWindow mCharacterWidth mUpperWord mOctetPacket mWordPacket mHexStep mWriteOctet mWritePlane mReadPlane mControl mMemoryOp mProbeOp mRipRoom mRipPacket mRel8 mParseNumber mEscapeProbe mEscapeText; do
    native "$seed" build "$work/ops.cl" "$entry" --strict -o "$work/$entry"
done

check() {
    expected=$1
    entry=$2
    shift 2
    actual=$(native "$work/$entry" "$@")
    hex=$(printf '%x' "$actual")
    if [ "$hex" != "$expected" ]; then
        echo "$entry $* yielded $hex, expected $expected" >&2
        exit 1
    fi
}
# One packet binds the positive displacement to the declared arity.
# Even in an eight-argument frame the offset must fit a signed byte.
check 1c3c9 mReturn
check 1 mTracksDepth 0
check 0 mTracksDepth 1
check 0 mTracksDepth 1408
count=1
while [ "$count" -le 8 ]; do
    position=0
    while [ "$position" -lt "$count" ]; do
        check "$(printf '1%02x458b48' "$((16+8*(count-position-1)))")" mIncoming "$count" "$position"
        position=$((position+1))
    done
    if native "$work/mIncoming" "$count" "$count" >"$work/out" 2>"$work/err"; then exit 1; fi
    count=$((count+1))
done
test "$(native "$work/mOsExit" 0 0)" = '48c7c03c000000 0f05'
test "$(native "$work/mOsExit" 0 1)" = '4889c7 48c7c03c000000 0f05'
test "$(native "$work/mOsExit" 1 0)" = '4883e4f0 4883ec20'
test "$(native "$work/mOsExit" 1 1)" = '4889c1 4883e4f0 4883ec20'

# Mutate implementations only. No instruction with a changed register,
# offset or return opcode may pass the original contract.
reject_encoding() {
    sed "/^[a-z]* $1 /,/^}/s/$2/$3/" "$work/ops.cl" > "$work/broken.cl"
    status=0
    native "$seed" check "$work/broken.cl" --strict >"$work/out" 2>"$work/err" || status=$?
    if [ "$status" != 1 ] || ! grep -Eq "(postcondition|proof-required) $4$" "$work/err"; then
        cat "$work/err" >&2
        exit 1
    fi
}
reject_encoding mImageIndex '1048576' '1048575' MachineImageIndex
reject_encoding mPacketSize 'packet>=512' 'packet>=511' MachinePacketSize
reject_encoding mPacketRoom 'position+width<=' 'position+width<' MachinePacketRoom
reject_encoding mMoveStart 'position+10' 'position+9' MachineMoveStart
reject_encoding mMoveTail '8589934592' '8589934591' MachineMoveTail
reject_encoding mIncoming '1+params-position' '2+params-position' MachineIncoming
reject_encoding mSlotLoad '4\*(reg' '2*(reg' MachineSlotLoad
reject_encoding mProbeOp '+247)' '+246)' MachineProbeOp
reject_encoding mIndexGuard '+61)' '+60)' MachineIndexGuard
reject_encoding mViewEnd '144+base' '143+base' MachineViewEnd
reject_encoding mPushParam '+117)' '+118)' MachinePushParam
reject_encoding mControl '233)\*256+201' '232)*256+201' MachineControl
reject_encoding mTracksDepth 'signature>0' 'signature>1' MachineTracksDepth
reject_encoding mReturn '256+195' '256+194' MachineReturn
reject_encoding mOsExit '4889c1' '4889c7' MachineOsExit
reject_encoding mIoReturn '4889d0' '4889f8' MachineIoReturn
reject_encoding mWideArgs 'c744242801100000' 'c744242800100000' MachineWideArgs
reject_encoding mDecimalCode '0f85eaffffff' '0f85ebffffff' MachineDecimalCode
reject_encoding mRealText 'bb01000000' 'bb02000000' MachineRealText
reject_encoding mConsoleStart 'mRR(129,15,5)' 'mRR(129,15,0)' MachineConsoleStart
reject_encoding mConsoleStart '10+events' '10+0*events' MachineConsoleStart
reject_encoding mConsoleStart '256+4+4' '256+4+3' MachineConsoleStart
reject_encoding mMandatory 'prior+events' 'prior+1-events' MachineMandatory

# Both entry bindings must be made together, only after the entire
# routine fits. Check the actual return string, including the last byte.
native "$seed" build "$work/ops.cl" mRealText --strict -o "$work/real"
native "$work/real" 0 0 4096 0 > "$work/elf"
native "$work/real" 0 0 8387099 7168 > "$work/last"
awk '
    NF!=3 || length($1)!=3018 || $1!~/^[a-f0-9]+$/ {exit 1}
    NR==1 {code=$1; if ($2!=18665 || $3!=19965) exit 1}
    NR==2 {if ($1!=code || $2!=33579349 || $3!=33580649) exit 1}
    END {if (NR!=2) exit 1}
' "$work/elf" "$work/last"
test "$(native "$work/real" 0 0 8387100 0)" = '! 0 0'
test "$(native "$work/real" 1 0 0 7168)" = '! 1 0'
test "$(native "$work/real" 0 8589934591 0 0)" = '! 0 8589934591'
reject_binding() {
    sed "/^proc ${3:-mRealText} /,/^}/$1" "$work/ops.cl" > "$work/broken.cl"
    status=0
    native "$seed" check "$work/broken.cl" --strict >"$work/out" 2>"$work/err" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "update-value $2" "$work/err"; then
        cat "$work/err" >&2
        echo "Expected rejection for $1" >&2
        exit 1
    fi
}
reject_binding 's/8387099/8387100/' reader
reject_binding 's/8387099/8387098/' reader
reject_binding 's/reader\[0\]=reader\[0\]/reader[0]=0/' reader
reject_binding 's/+#common\/2/+#common\/2+1/' reader
reject_binding 's/parseCode)\/2/parseCode)\/2-1/' writer
reject_binding 's/mSlotLoad(capacity,1)/mSlotLoad(capacity,0)/' live mHeapBind
reject_binding 's/owner>=first/owner>first/' live mHeapLeave

# The allocator has three public entries. Reserve the final jump even
# when the rest would fit exactly. Neither a collision nor a bad start
# may leave a partially published set of bindings.
native "$seed" build "$work/ops.cl" mHeap --strict -o "$work/heap"
for windows in 0 1; do
    first=$((4096-3072*windows))
    last=$((8388608-166-30*windows))
    for pos in "$first" "$last"; do
        base=$((pos+7168*windows))
        native "$work/heap" 0 0 0 "$pos" "$windows" > "$work/allocator"
        awk -v win="$windows" -v base="$base" '
            NF!=4 || length($1)!=2*(161+30*win) || $1!~/^[0-9a-f]+$/ {exit 1}
            $2!=4*base+1 || $3!=4*(base+11)+1 || $4!=4*(base+100-10*win)+1 {exit 1}
            END {if(NR!=1) exit 1}
        ' "$work/allocator"
    done
    for pos in "$((first-1))" "$((last+1))"; do
        test "$(native "$work/heap" 0 0 0 "$pos" "$windows")" = '! 0 0 0'
    done
    for slots in '1 0 0' '0 2 0' '0 0 3' '8589934591 8589934591 8589934591'; do
        test "$(native "$work/heap" $slots "$first" "$windows")" = "! $slots"
    done
done
reject_encoding mHeap '488d14cd08' '488d14cd00' MachineHeap
reject_encoding mHeap '483d00f0ffff' '483d01f0ffff' MachineHeap
reject_encoding mHeap 'done-afterNull' 'done-afterNull+1' MachineHeap
reject_encoding mHeap '41b800800000' '41b800400000' MachineHeap
for change in '8388442/8388443' 'pos\[0\]+tryAt,bias/pos[0]+tryAt+1,bias' 'pos\[0\]+freeAt,bias/pos[0]+freeAt-1,bias'; do
    sed "/^proc mHeap /,/^}/s/$change/" "$work/ops.cl" > "$work/broken.cl"
    status=0
    native "$seed" check "$work/broken.cl" --strict >"$work/out" 2>"$work/err" || status=$?
    test "$status" = 1 && grep -Eq 'update-value (allocSlot|trySlot|freeSlot)' "$work/err" || {
        cat "$work/err" >&2; exit 1
    }
done

# Compare every entry with the block's start in both address spaces.
# The last five bytes belong to the external error jump.
native "$seed" build "$work/ops.cl" mStrings --strict -o "$work/strings"
native "$work/strings" 0 0 0 0 0 4096 0 > "$work/strings.elf"
native "$work/strings" 0 0 0 0 0 8388401 7168 > "$work/strings.last"
awk '
    BEGIN {split("0 32 39 91 152",offset)}
    NF!=6 || length($1)!=404 || $1!~/^[a-f0-9]+$/ {exit 1}
    NR==1 {hex=$1; base=4096}
    NR==2 {if ($1!=hex) exit 1; base=8388401+7168}
    {for(i=1;i<=5;i++) if ($(i+1)!=4*(base+offset[i])+1) exit 1}
    END {if (NR!=2) exit 1}
' "$work/strings.elf" "$work/strings.last"
textCode=$(cut -d' ' -f1 "$work/strings.elf")
test "$(native "$work/strings" 0 0 0 0 0 8388402 0)" = '! 0 0 0 0 0'
for values in '1 0 0 0 0' '0 2 0 0 0' '0 0 3 0 0' '0 0 0 4 0' '0 0 0 0 5' \
              '8589934591 8589934591 8589934591 8589934591 8589934591'; do
    test "$(native "$work/strings" $values 0 0)" = "! $values"
done
reject_encoding mStrings 'b41029c8' 'b40f29c8' MachineStrings
reject_encoding mStrings 'lengthAt-first' 'lengthAt-first+1' MachineStrings
reject_encoding mStrings 'failure-reversed' 'lengthAt-reversed' MachineStrings
reject_encoding mStrings '89ca' '89cb' MachineStrings
for change in '8388401/8388402' '8388401/8388400' 'empty+1,bias/empty,bias' 'spanAt,bias/spanAt+1,bias'; do
    sed "/^proc mStrings /,/^}/s/$change/" "$work/ops.cl" > "$work/broken.cl"
    status=0
    native "$seed" check "$work/broken.cl" --strict >"$work/out" 2>"$work/err" || status=$?
    test "$status" = 1 && grep -Eq 'update-value (compareSlot|copySlot|spanSlot)' "$work/err" || {
        cat "$work/err" >&2; exit 1
    }
done

# Text size excludes the platform header. A failed link must not consume
# the cursor, align the data size or replace the previous data address.
native "$seed" build "$work/ops.cl" mSeal --strict -o "$work/seal"
test "$(native "$work/seal" 80000 1 77 4097 0)" = '1 -1 8 8192'
test "$(native "$work/seal" 262144 8 77 5120 1)" = '4096 -1 8 12288'
test "$(native "$work/seal" 80000 8388607 0 8388608 1)" = '8387584 -1 8388608 8396800'
test "$(native "$work/seal" 80000 1 77 1024 1)" = '0 80000 1 77'
test "$(native "$work/seal" -1 1 77 4097 0)" = '0 -1 1 77'
native "$seed" build "$work/ops.cl" mMapEntry --strict -o "$work/marker"
point=$((4096*134217728+2000007))
test "$(native "$work/marker" 0 0 "$point" 42 0)" = '1 4096 29'
test "$(native "$work/marker" 0 0 32768 0 129)" = '-1 0 131076'
test "$(native "$work/marker" 0 0 32768 42 129)" = '2 0 131077'
test "$(native "$work/marker" 0 0 0 65536 0)" = '-1 0 2'

# Independently decode the internal displacements and check the external
# call sites in real PE and ELF output. These examples cover all five
# entries, including copying to a fresh local and taking an empty span.
native "$seed" check tests/string_bounds.cl --strict > "$work/verified"
grep -Fq 'VERIFIED spanExtent implements SpanExtent' "$work/verified"
for arch in windows-amd64 linux-amd64; do
    for entry in display reassemble; do
        file=examples/strings.cl
        if [ "$entry" = reassemble ]; then file=examples/reassemble.cl; fi
        native "$seed" build "$file" "$entry" --strict --target "$arch" -o "$work/$entry-$arch"
        od -An -v -tu1 "$work/$entry-$arch" | awk -v code="$textCode" -v entry="$entry" '
            {for(i=1;i<=NF;i++){b[n++]=$i; hex=hex sprintf("%02x",$i)}}
            function target(nextPC,width,   d,k,scale) {
                d=0; scale=1
                for(k=0;k<width;k++) {d+=b[nextPC-width+k]*scale; scale*=256}
                return nextPC+(d>=scale/2 ? d-scale : d)
            }
            function branch(nextPC,to,width) {
                if(target(start+nextPC,width)!=start+to) exit 1
            }
            END {
                p=index(hex,code)
                if(p%2!=1 || index(substr(hex,p+length(code)),code)) exit 1
                start=(p-1)/2
                branch(14,27,1); branch(19,27,1); branch(27,3,1)
                branch(39,31,4); if(b[start+31]!=0) exit 1
                branch(53,152,4); branch(64,152,4); branch(108,152,4)
                branch(76,202,1); branch(91,134,1)
                branch(113,202,1); branch(124,202,1)
                branch(161,169,1); branch(190,202,1)
                for(i=0;i<start-4;i++) if(b[i]==232) calls[target(i+5,4)-start]++
                if(!calls[152]) exit 1
                if(entry=="display" ? !calls[0] || !calls[32] : !calls[39] || !calls[91]) exit 1
            }'
    done
done
whole=$(awk 'BEGIN {for(i=0;i<256;i++) printf "0123456789abcdef"}')
test "$(native "$work/display-linux-amd64" '' "$whole")" = "$whole"
test "$(native "$work/display-linux-amd64" "$whole" x)" = "$whole"
native "$work/reassemble-linux-amd64" '' 0 0 > "$work/empty"
printf '\n' | cmp - "$work/empty"
test "$(native "$work/reassemble-linux-amd64" "$whole" 0 4096)" = "$whole"
test "$(native "$work/reassemble-linux-amd64" "$whole" 4096 4096)" = "$whole"
test "$(native "$work/reassemble-linux-amd64" "$whole" 19 3731)" = "$whole"

# Inspect the linked output too. The input call follows the character
# width in RDX, and the output call follows LEA R15,[RDI+24]. Both
# must branch on carry and target the right entry in the same block.
native "$seed" build "$work/ops.cl" mDecimalCode --strict -o "$work/decimal"
decimal=$(native "$work/decimal")
block=$(cut -d' ' -f1 "$work/elf")
for target in linux-amd64 windows-amd64; do
    width=1
    if [ "$target" = windows-amd64 ]; then width=2; fi
    native "$seed" build examples/f64.cl clamp --target "$target" --strict -o "$work/real-$target"
    od -An -v -tu1 "$work/real-$target" | awk -v decimal="$decimal" -v block="$block" -v width="$width" '
        { for (i=1;i<=NF;i++) { b[n++]=$i; text=text sprintf("%02x",$i) } }
        function site(prefix,offset,   i,p,d) {
            i=index(text,prefix)
            if (!i || i%2!=1) exit 1
            p=(i-1+length(prefix))/2
            d=b[p]+256*b[p+1]+65536*b[p+2]+16777216*b[p+3]
            if (p+4+d!=start+offset || b[p+4]!=15 || b[p+5]!=130) exit 1
        }
        END {
            i=index(text,block)
            if (!i || i%2!=1 || index(text,decimal)%2!=1) exit 1
            start=(i-1)/2
            site("48c7c20" width "000000e8",570)
            site("4c8dbf18000000e8",895)
        }'
done

# A leading 1 marks the end after the high byte. Read pairs from right
# to left. Exercise REX.R and REX.B together and on opposite sides of R7.
check 1f9894d mRR 137 9 15
check 1f98949 mRR 137 9 7
check 1f9894c mRR 137 1 15
check 1c08548 mRR 133 0 0
check 157 mPush 7
check 15041 mPush 8
check 158 mPop 0
check 15f41 mPop 15
check 1c0b60fc0950f mBool 5
check 18f0f mBranch 15
# Enumerate the four-bit fields independently of the encoder's arithmetic.
# Split each register into a high extension bit and a three-bit index.
dst=0
while [ "$dst" -lt 16 ]; do
    src=0
    while [ "$src" -lt 16 ]; do
        rex=$((0x48 | ((src & 8) >> 1) | (dst >> 3)))
        modrm=$((0xc0 | ((src & 7) << 3) | (dst & 7)))
        check "$(printf '1%02x89%02x' "$modrm" "$rex")" mRR 137 "$dst" "$src"
        src=$((src+1))
    done
    prefix=
    if [ "$dst" -ge 8 ]; then prefix=41; fi
    check "$(printf '1%02x%s' "$((0x50 | (dst & 7)))" "$prefix")" mPush "$dst"
    check "$(printf '1%02x%s' "$((0x58 | (dst & 7)))" "$prefix")" mPop "$dst"
    check "$(printf '1c0b60fc09%x0f' "$dst")" mBool "$dst"
    check "$(printf '18%x0f' "$dst")" mBranch "$dst"
    dst=$((dst+1))
done

# Substituting the Jcc field in SETcc must fail before any image is written.
sed 's/var opByte = 144+cc;/var opByte = 128+cc;/' "$work/ops.cl" > "$work/condition.cl"
if native "$seed" build "$work/condition.cl" mBool --strict -o "$work/condition" 2>"$work/error"; then
    echo 'accepted a Jcc field in SETcc' >&2
    exit 1
fi
test ! -e "$work/condition"
grep -Eq '(postcondition|proof-required) MachineBoolean$' "$work/error"

check 13d8d4c mRipHead 141 15
check 180458b48 mLocal 15 0
check 1f84d8b48 mSlotLoad 0 1
check 1c0758b48 mSlotLoad 7 6
check 1804d8b48 mSlotLoad 15 1
check 1ffffff78958b48 mSlotLoad 16 2
check 1fffffe00b58b48 mSlotLoad 63 6
check 1f8458b4c mSlotLoad 0 8
check 1804d8b4c mSlotLoad 15 9
check 1fffffe00bd8b4c mSlotLoad 63 15
# Guarded and unconditional allocations use the same capacity argument.
# A return must preserve parent descriptors for later sibling branches.
layout=0
while [ "$layout" -lt 16 ]; do
    packet=$((4294967296+72+139*256+77*65536+(248-8*(layout/2))*16777216))
    test "$(native "$work/mHeapBind" 0 0 "$layout")" = "0 $packet 1"
    test "$(native "$work/mHeapLeave" "$packet" 0 0)" = "$packet 0"
    test "$(native "$work/mHeapLeave" "$packet" 63 63)" = "$packet 0"
    test "$(native "$work/mHeapLeave" "$packet" 63 64)" = "$packet $packet"
    layout=$((layout+1))
done
test "$(native "$work/mHeapLeave" 0 0 1)" = '0 0'
check 1000000003d48 mIndexGuard 1024 1024
check 1000fffff3d48 mIndexGuard 1048576 1
if native "$work/mIndexGuard" 3 4 >"$work/out" 2>"$work/err"; then exit 1; fi
check 1f875ff mPushParam 0
check 1c075ff mPushParam 7
check 1c9c9854859 mTextExit
check 100000008908d48 mViewEnd 0 1
check 100002000918d48 mViewEnd 1 1024
check 1c68949f86d8b4c mViewSetup 0
check 1c68949c06d8b4c mViewSetup 7
mandatory() {
    native "$work/mMandatory" "$@" 1 0 1 0 0 0 0 1024 8 0 -1 0 0 0 0 0
}
test "$(mandatory 1 0 0 1)" = 1
test "$(mandatory 4 1 0 1)" = 5
test "$(mandatory 2 0 1 2)" = 3
test "$(mandatory 2 0 2 3)" = 2
test "$(mandatory 7172 0 7 8)" = 8196
test "$(mandatory 7 1 7 7)" = 7
test "$(mandatory 8196 0 10 8)" = 8196
check 1 mConsoleStart 7 0 0 4096 1
check 1243c8b4cfc mConsoleStart 8 0 0 4096 1
check 11024648d4c mConsoleStart 9 0 0 4101 1
check 100000001ef8149 mConsoleStart 10 0 0 4106 1
check 100002004ef8149 mConsoleStart 10 1 1 8388595 8196
check 0 mConsoleStart 10 1 0 8388596 1
check 0 mConsoleStart 0 1 0 1023 1
check 0 mConsoleStart 0 0 0 4095 1

# Decode the linked entry. Both imported calls must reach the IAT even
# when the entry follows previously compiled functions. JB must precede
# the frame setup, and on Windows the null path must skip the argc load.
console() {
    count=$1 extra=$2 separate=$3
    shift 3
    for target in linux-amd64 windows-amd64; do
        native "$seed" build "$@" --target "$target" -o - > "$work/image"
        od -An -tu1 -v "$work/image" | awk -v words="$count" -v extra="$extra" \
                -v separate="$separate" -v target="$target" '
            function hex(p,n,    s,i) { for (i=0;i<n;i++) s=s sprintf("%02x",b[p+i]); return s }
            function u32(p) { return b[p]+256*b[p+1]+65536*b[p+2]+16777216*b[p+3] }
            function rel(p,    x) { x=u32(p); return p+4+x-(x>=2147483648 ? 4294967296 : 0) }
            { for (i=1;i<=NF;i++) b[size++]=$i }
            END {
                pe=target=="windows-amd64"
                p=pe ? 1024 : 4096
                if (separate) {
                    if (b[p]!=233 || rel(p+1)<=p+5) exit 1
                    p=rel(p+1)
                }
                if (pe) {
                    if (hex(p,11)!="fc4883e4f04883ec30ff15" || rel(p+11)+7168!=4096+8*3) exit 1
                    if (hex(p+15,10)!="4889c1488d542420ff15" || rel(p+25)+7168!=4096+8*(10+extra)) exit 1
                    if (hex(p+29,20)!="4885c074084c8d60088b4424204883c4304989c7") exit 1
                    p+=49
                } else {
                    if (hex(p,10)!="fc4c8b3c244c8d642410") exit 1
                    p+=10
                }
                if (hex(p,3)!="4981ef" || u32(p+3)!=words || hex(p+7,2)!="0f82") exit 1
                if (rel(p+9)<=p+13 || rel(p+9)>=size || hex(p+13,4)!="554889e5") exit 1
            }'
    done
}
console 3 0 0 tests/amd64_command_views.cl tagged --strict
console 3 1 0 examples/delivery.cl delivery --events
console 4 0 1 examples/shop/shop.clproj payable --strict --separate
i=1
for label in abi_version abi_size abi_frame abi_range abi_pre bad abi_missing abi_inactive abi_reply abi_external; do
    test "$(native "$work/mAbiTarget" "$i")" = "$label"
    i=$((i+1))
done
check 1ffffff78858948 mLocal 16 1
check 1fffffe00858b48 mLocal 63 0
check 1f0558948 mLocal 1 2
check 1c0558948 mLocal 7 2
check 1ffffff78958948 mLocal 16 2
check 1840f0a3e80 mInputProbe 0
check 1850ff68545 mInputProbe 1
check 1840f0d3e80 mInputProbe 2
check 1840f003e80 mInputProbe 3
check 1830fee394c mInputProbe 4
check 1850fe6394c mInputProbe 5
check 1850ff68545 mInputProbe 6
# Check the arithmetic model against the actual front-end rules. Keep
# the additional proof out of the compiler and its application builds.
sed -n '/^intent SubtractionFits</,/^intent IntegerToken(/{ /^intent IntegerToken(/!p; }
        /^intent DecimalStep</,/^intent WitnessProduct</{ /^intent WitnessProduct</!p; }' compiler/numbers.cl > "$work/arithmetic.cl"
cat tests/decimal_equivalence.cl >> "$work/arithmetic.cl"
native "$seed" check "$work/arithmetic.cl" --strict >"$work/verified"
grep -Fq 'VERIFIED decimalAgreement implements DecimalAgreement' "$work/verified"
sed '/^proc decimalAgreement /,/^}/s/var scaled=x\*10/var scaled=x*9/' "$work/arithmetic.cl" > "$work/broken.cl"
if native "$seed" check "$work/broken.cl" --strict >"$work/out" 2>"$work/err"; then exit 1; fi
grep -Fq 'assertion proof required' "$work/err"

# Decode the original fourteen decimal operations as a single block.
# Derive each signed displacement from named instruction boundaries.
for width in 0 1; do
    awk -v wide="$width" '
        function mark(name) {label[name]=length(hex)/2}
        function emit(code) {hex=hex code}
        function jump(op,dest) {
            emit(op "00")
            at[++n]=length(hex)/2
            target[n]=dest
        }
        BEGIN {
            load=wide ? "0fb70e4883c602" : "0fb60e48ffc6"
            mark("start"); emit(load)
            emit("83f920"); jump("74","start")
            emit("8d51f783fa04"); jump("76","start")
            emit("4989c883f92b"); jump("74","sign")
            emit("83f92d"); jump("75","clear")
            mark("sign"); emit(load)
            mark("clear"); emit("31c0")
            mark("digit"); emit("83e93083f909"); jump("77","error")
            emit("486bc00a"); jump("70","error")
            emit("4829c8"); jump("70","error")
            emit(load "4885c9"); jump("75","digit")
            emit("4183f82d"); jump("74","done")
            emit("48f7d8"); jump("70","error")
            mark("done"); emit("c3"); mark("error")
            for(i=1;i<=n;i++) {
                if(!(target[i] in label)) exit 1
                delta=label[target[i]]-at[i]
                if(delta< -128 || delta>127) exit 1
                hex=substr(hex,1,2*at[i]-2) sprintf("%02x",(256+delta)%256) substr(hex,2*at[i]+1)
            }
            print hex
        }' > "$work/expected$width"
    native "$work/mParseNumber" "$width" > "$work/actual"
    cmp "$work/expected$width" "$work/actual"
done
digits=0123456789abcdef
test "$(native "$work/mRel8" -128 "$digits")" = 80
test "$(native "$work/mRel8" 127 "$digits")" = 7f
test "$(native "$work/mRel8" -1 "$digits")" = ff
test "$(native "$work/mRel8" 0 "$digits")" = 00
for displacement in -129 128; do
    status=0
    native "$work/mRel8" "$displacement" "$digits" > "$work/out" || status=$?
    test "$status" = 2 && test ! -s "$work/out" || exit 1
done
reject_encoding mRel8 'bits%16:bits%16+1' 'bits%16:bits%16' MachineRel8
reject_encoding mParseNumber 'consumeSign-afterPlus' 'clear-afterPlus' MachineParseNumber
reject_encoding mParseNumber 'failure-scale' 'take-scale' MachineParseNumber
reject_encoding mParseNumber '0fb70e' '0fb60e' MachineParseNumber
reject_encoding mDecodeEscape 'b00deb' 'b00aeb' MachineDecodeEscape
reject_encoding mArgumentSetup 'b901100000' 'b900100000' MachineArgumentSetup

# Check both CLI and event drivers. On Windows an event image has both
# widths. Each error trampoline must reach the same exit with status 2.
cat > "$work/integer.cl" <<'EOF'
intent Echo<i64>(x:-9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result==x;
}
fn echo implements Echo { return [x] = x; }
EOF
for arch in windows-amd64 linux-amd64; do
    native "$seed" build "$work/integer.cl" echo --strict --events --target "$arch" -o "$work/event-$arch"
    od -An -v -tu1 "$work/event-$arch" | awk -v arch="$arch" \
        -v narrow="$(cat "$work/expected0")" -v wide="$(cat "$work/expected1")" -v strings="$textCode" '
        { for(i=1;i<=NF;i++) {b[n++]=$i; hex=hex sprintf("%02x",$i)} }
        function check(code,   p,dest) {
            p=index(hex,code)
            if(p%2!=1) exit 1
            p=(p-1+length(code))/2
            if(b[p]!=233) exit 1
            dest=p+5+b[p+1]+b[p+2]*256+b[p+3]*65536+b[p+4]*16777216
            if(dest>=2147483648) dest-=4294967296
            if(dest<0 || dest>=p || substr(hex,2*dest+1,14)!=bad) exit 1
            return dest
        }
        END {
            windows=(arch=="windows-amd64")
            bad=windows ? "48c7c102000000" : "48c7c702000000"
            fail=check(narrow)
            if(check(strings)!=fail) exit 1
            if(windows ? check(wide)!=fail : index(hex,wide)!=0) exit 1
        }'
done
native "$seed" build "$work/integer.cl" echo --strict -o "$work/integer"
for v in -9223372036854775808 -1 0 1 9223372036854775807; do
    test "$(native "$work/integer" "$v")" = "$v"
    test "$(printf '%s\n' "$v" | native "$work/event-linux-amd64")" = "$v"
done
test "$(native "$work/integer" "$(printf '\t\n\v\f\r +00042')")" = 42
test "$(native "$work/integer" -0)" = 0
for v in '' ' ' '+' '-' '+-1' '0x10' '1 ' '1z' '9223372036854775808' '-9223372036854775809' '99999999999999999999'; do
    status=0
    native "$work/integer" "$v" > "$work/out" || status=$?
    test "$status" = 2 && test ! -s "$work/out" || exit 1
done
native "$seed" build examples/strings.cl welcome --strict -o "$work/name"
arg=$(printf '%04096d' 1)
test "$(native "$work/name" "$arg")" = "$arg"
status=0
native "$work/name" "$arg+" > "$work/out" || status=$?
test "$status" = 2 && test ! -s "$work/out" || exit 1

row=0
for pair in '0d:\r' '0a:\n' '09:\t' '22:\"' '5c:\\'; do
    check "1850f${pair%:*}3c" mEscapeProbe "$row"
    test "$(native "$work/mEscapeText" "$row")" = "${pair#*:}"
    row=$((row+1))
done
test "$(native "$work/mOutputSize" 1 8192)" = 176128
test "$(native "$work/mOutputSize" 0 0)" = 20
test "$(native "$work/mOutputRoom" 1 0 8192 8192)" = 208896
test "$(native "$work/mOutputRoom" 0 1 0 0)" = 24
test "$(native "$work/mOutputRoom" 0 0 4 2)" = 112
test "$(native "$work/mOutputWindow" 1 0 0 0)" = 4096
test "$(native "$work/mOutputWindow" 1 0 1 8)" = 4096
test "$(native "$work/mOutputWindow" 0 1 1 7)" = 24
test "$(native "$work/mOutputWindow" 1 0 0 8)" = 65536
test "$(native "$work/mOutputWindow" 0 1 0 1)" = 65536
test "$(native "$work/mCharacterWidth" 0 1)" = 2
test "$(native "$work/mCharacterWidth" 1 1)" = 1
test "$(native "$work/mCharacterWidth" 0 0)" = 1
check 1c0c749 mMoveHead 8 -2147483648
check 1c7c749 mMoveHead 15 2147483647
check 1b849 mMoveHead 8 2147483648
check 1b848 mMoveHead 0 -2147483649
test "$(native "$work/mUpperWord" -9223372036854775808)" = -2147483648
test "$(native "$work/mUpperWord" -4294967297)" = -2
test "$(native "$work/mUpperWord" -4294967296)" = -1
test "$(native "$work/mUpperWord" 9223372036854775807)" = 2147483647
# The high byte must be exactly one. Check both ends of every valid
# width and the gaps on either side, even when every payload byte is 0.
test "$(native "$work/mPacketSize" -9223372036854775808)" = -1
test "$(native "$work/mPacketSize" 9223372036854775807)" = -1
test "$(native "$work/mPacketSize" 0)" = -1
check 0 mPacketSize 1
check 1 mPacketRoom 8388608 0
check 0 mPacketRoom 0 -1
check 0 mPacketRoom -9223372036854775808 0
check 0 mPacketRoom 9223372036854775807 7
marker=1
for width in 1 2 3 4 5 6 7; do
    marker=$((marker*256))
    check "$width" mPacketSize "$marker"
    check "$width" mPacketSize "$((marker*2-1))"
    test "$(native "$work/mPacketSize" "$((marker-1))")" = -1
    test "$(native "$work/mPacketSize" "$((marker*2))")" = -1
    check 1 mPacketRoom "$((8388608-width))" "$width"
    check 0 mPacketRoom "$((8388609-width))" "$width"
    check 0 mImageIndex "$((width*1048576))"
    check fffff mImageIndex "$((width*1048576-1))"
done
# MOV to the low and high register banks, with both signed immediate
# limits. A MOVABS must reserve its four tail bytes before either write.
check 180000000c0c749 mMoveStart 8 -2147483648 8388601
check 17fffffffc7c748 mMoveStart 7 2147483647 8388601
check 0 mMoveStart 7 2147483647 8388602
check 100000000b848 mMoveStart 0 -9223372036854775808 8388598
check 1ffffffffbf49 mMoveStart 15 9223372036854775807 8388598
check 180000000b849 mMoveStart 8 2147483648 8388598
check 17fffffffb848 mMoveStart 0 -2147483649 8388598
check 0 mMoveStart 8 2147483648 8388599
check 0 mMoveStart 0 -2147483649 8388599
check 1 mMoveTail 2147483647
check 1 mMoveTail -2147483648
check 100000000 mMoveTail 2147483648
check 1ffffffff mMoveTail -2147483649
check 180000000 mMoveTail -9223372036854775808
check 17fffffff mMoveTail 9223372036854775807

# Both data and code pass through the same packet writer. Leading
# zero bytes need the marker even when the low word is entirely zero.
check 100 mOctetPacket 0
check 1ff mOctetPacket 255
check 100000000 mWordPacket -9223372036854775808
check 1fffffffc mWordPacket -4
check 100000000 mWordPacket 4294967296
check 1ffffffff mWordPacket 9223372036854775807
check a mHexStep -1 97
check a mHexStep 10 9
check a mHexStep 10 32
check 1a0 mHexStep 10 48
check 1ff mHexStep 15 102
test "$(native "$work/mHexStep" -1 65)" = -2
test "$(native "$work/mHexStep" 5 103)" = -2
test "$(native "$work/mWriteOctet" 255 2097151 256)" = '1 0 2097152'
test "$(native "$work/mWriteOctet" 0 1048575 144115188075855871)" = '562949953421311 255 1048576'

# Each plane replaces just its own byte at both ends, even when later planes are full.
word=72057594037927935
scale=1
for plane in 1 2 3 4 5 6 7; do
    expected=$((word-(255-plane)*scale))
    for at in "$((plane*1048576))" "$(((plane+1)*1048576-1))"; do
        test "$(native "$work/mWritePlane" 221 "$word" "$at" "$((256+plane))")" = "1 221 $expected $((at+1))"
    done
    word=$expected
    scale=$((scale*256))
done
for plane in 1 2 3 4 5 6 7; do
    test "$(native "$work/mReadPlane" "$word" "$plane")" = "$plane"
done
test "$(native "$work/mWritePlane" 3 511 1048575 65604)" = '256 68 511 1048576'
if native "$work/mWritePlane" 0 0 8388608 256 > "$work/out" 2> "$work/err"; then exit 1; fi
for edit in 's/packed\[0\]=packed\[0\]/packed[0]=0/' 's/at\[0\]<2097152/at[0]<2097151/'; do
    sed "/^proc mWritePlane /,/^}/$edit" "$work/ops.cl" > "$work/broken.cl"
    if native "$seed" check "$work/broken.cl" --strict > "$work/out" 2> "$work/err"; then exit 1; fi
    grep -Fq 'update-value packed' "$work/err"
done

# Use the real writer with a returning error handler so we can inspect
# the buffers at failure. The compiler normally exits on this path.
sed -n '/^intent MachineTextPacket/,/^}/p; /^fn mTextPacket /,/^}/p' compiler/machine/images.cl > "$work/replay.cl"
sed '/^unverified proc mMark(/,$d' compiler/machine/amd64_symbols.cl >> "$work/replay.cl"
sed '/^unverified proc mEmit(/,$d' compiler/machine/assembler.cl >> "$work/replay.cl"
sed -n '/^buffer mFlags\[/p' compiler/machine/entry.cl >> "$work/replay.cl"
sed -n '/^unverified proc mPatch(/,$p' compiler/machine/amd64_symbols.cl >> "$work/replay.cl"
sed -n '/^unverified proc mEmit(/,/^unverified proc mRip(/{ /^unverified proc mRip(/!p; }' compiler/machine/assembler.cl >> "$work/replay.cl"
sed -n '/^unverified proc mCString(/,/^}/p' compiler/machine/images.cl >> "$work/replay.cl"
cat >> "$work/replay.cl" <<'EOF'
unverified proc mError(message) uses [] { [] return 1; }
unverified proc checkReplay() uses [mEmit,mImm,mPos,mImage,mImage2,mFlags,mCString,mRefCount,mBias,mRefs,mSymbols,mPatch] {
    // Patch in reverse order so a direct write cannot shorten the image.
    [mRefCount] mRefCount[0]=2;
    [mBias] mBias[0]=7168;
    [mRefs] mRefs[0]=(131071*8388608+1048574)*262144+262143;
    [mSymbols] mSymbols[262143]=(1048574+7168+4+16909060)*4+1;
    [mRefs] mRefs[1]=1048570*262144+1;
    [mSymbols] mSymbols[1]=(1048570+7168+3)*4+1;
    [mPos] mPos[0]=1048578;
    [mImage] mImage[0]=99;
    [mImage] mImage[1048569]=88;
    [mImage2] mImage2[0]=511;
    [mImage2] mImage2[1]=1023;
    [mPatch] if (mPatch()) { [] return 1; }
    [mPos,mImage,mImage2] if (mPos[0]!=1048578 || mImage[0]!=99 || mImage[1048569]!=88 ||
        mImage[1048570]!=255 || mImage[1048571]!=255 || mImage[1048572]!=255 || mImage[1048573]!=255 ||
        mImage[1048574]!=4 || mImage[1048575]!=3 || mImage2[0]!=258 || mImage2[1]!=769) { [] return 1; }
    [mRefCount] mRefCount[0]=1;
    [mRefs] mRefs[0]=1048572*262144+1;
    [mSymbols] mSymbols[1]=4;
    [mPatch] if (!mPatch()) { [] return 1; }
    [mPos,mImage,mImage2] if (mPos[0]!=1048578 || mImage[1048572]!=255 || mImage[1048573]!=255 ||
        mImage[1048574]!=4 || mImage[1048575]!=3 || mImage2[0]!=258) { [] return 1; }
    [mImage2] mImage2[1]=0;
    // Crossing the first bank must not disturb the adjacent byte plane.
    [mFlags] mFlags[4]=3;
    [mPos] mPos[0]=1048574;
    [mImage2] mImage2[0]=511;
    [mImage2] mImage2[3]=39;
    [mCString] if (mCString("ABCDE")) { [] return 1; }
    [mPos,mImage,mImage2] if (mPos[0]!=1048579 || mImage[1048574]!=65 || mImage[1048575]!=66 ||
        mImage2[0]!=323 || mImage2[1]!=68 || mImage2[2]!=69 || mImage2[3]!=39) { [] return 1; }
    // No space for the final byte of the second packet. Reject before
    // touching any part of the first packet, including when only NUL fails.
    [mFlags] mFlags[4]=4;
    [mPos] mPos[0]=8388604;
    [mImage2] mImage2[1048572]=91;
    [mImage2] mImage2[1048575]=77;
    [mCString] if (!mCString("ABCDE")) { [] return 1; }
    [mFlags] mFlags[4]=1;
    [mCString] if (!mCString("ABCD")) { [] return 1; }
    [mPos,mImage2] if (mPos[0]!=8388604 || mImage2[1048572]!=91 || mImage2[1048575]!=77) { [] return 1; }
    [mFlags] mFlags[4]=4;
    [mCString] if (mCString("ABCD") || mCString("") || !mCString("A")) { [] return 1; }
    [mPos,mImage2] if (mPos[0]!=8388608 || mImage2[1048572]!=91+65*281474976710656 ||
        mImage2[1048575]!=77+68*281474976710656) { [] return 1; }
    // A terminating zero overwrites only the final plane of the last cell.
    [mFlags] mFlags[4]=0;
    [mPos] mPos[0]=8388604;
    [mCString] if (mCString("XYZ") || !mCString("")) { [] return 1; }
    [mPos,mImage2] if (mPos[0]!=8388608 || mImage2[1048572]!=91+88*281474976710656 ||
        mImage2[1048575]!=77) { [] return 1; }
    [mPos] mPos[0]=1048575;
    [mImage] mImage[0]=123;
    [mImage2] mImage2[0]=511;
    [mImage2] mImage2[1048575]=77;
    [mEmit] if (mEmit(65794)) { [] return 1; }
    [mPos,mImage,mImage2] if (mPos[0]!=1048577 || mImage[1048575]!=2 || mImage2[0]!=257 ||
        mImage[0]!=123 || mImage2[1048575]!=77) { [] return 1; }

    [mImage2] mImage2[1]=17;
    [mEmit] if (!mEmit(512)) { [] return 1; }
    [mImage2,mPos] if (mImage2[1]!=17 || mPos[0]!=1048577) { [] return 1; }

    [mPos] mPos[0]=8388599;
    [mImm] if (!mImm(0,2147483648)) { [] return 1; }
    [mPos,mImage2] if (mPos[0]!=8388599 || mImage2[1048567]!=0 || mImage2[1048575]!=77) { [] return 1; }
    [mPos] mPos[0]=8388607;
    [mEmit] if (!mEmit(65536)) { [] return 1; }
    [mPos,mImage2] if (mPos[0]!=8388607 || mImage2[1048575]!=77) { [] return 1; }

    [mPos] mPos[0]=8388601;
    [mImm] if (mImm(0,-1)) { [] return 1; }
    [mEmit] if (mEmit(1) || !mEmit(256)) { [] return 1; }
    [mPos,mImage2] return mPos[0]!=8388608 || mImage2[1048575]!=77+255*281474976710656;
}
EOF
native "$seed" build "$work/replay.cl" checkReplay --allow-procedures -o "$work/replay"
native "$work/replay"

# Read the same mnemonic through all three tables. Branches and memory
# instructions must never overlap, even when their first verb is "cmp".
packet() {
    mnemonic=$1
    width=$2
    hex=$3
    ctrl=$(native "$work/mControl" "$mnemonic")
    mem=$(native "$work/mMemoryOp" "$mnemonic")
    probe=$(native "$work/mProbeOp" "$mnemonic")
    start=$((8388608-4-width))
    room=$(native "$work/mRipRoom" "$start" 524287 34359738367)
    test "$room" = "$width"
    check "$hex" mRipPacket "$ctrl" "$mem" "$probe" "$room"
    room=$(native "$work/mRipRoom" "$((start+1))" 524287 34359738367)
    check 0 mRipPacket "$ctrl" "$mem" "$probe" "$room"
}
packet call 1 1e8
packet jmp 1 1e9
packet 'leave jmp' 2 1e9c9
packet je 2 1840f
packet jg 2 18f0f
packet 'lea r15' 3 13d8d4c
packet 'load rax' 3 1058b48
packet 'store rax' 3 1058948
packet 'cmp rax' 3 1053b48
packet inc 3 105ff48
packet dec 3 10dff48
packet 'test r15 je' 5 1840fff854d
packet 'test r15 jne' 5 1850fff854d
packet 'sub r15 rcx jb' 5 1820fcf2949
packet 'test eax je' 4 1840fc085
packet 'test rax jne' 5 1850fc08548
packet 'cmp rax rcx jl' 5 18c0fc83948
packet 'cmp rdi rsi je' 5 1840ff73948
packet 'cmp rdx rax jbe' 5 1860fc23948
packet 'cmp r9 rax ja' 5 1870fc13949
for entry in mControl mMemoryOp mProbeOp; do
    check 0 "$entry" 'jmp unknown'
done
check 0 mRipRoom 0 524288 1
check 0 mRipRoom 0 0 342143
check 5 mRipRoom 0 0 342144
check 0 mRipPacket 0 0 0 5
check 0 mRipPacket 488 17140552 0 5
check 0 mRipPacket 0 17140552 6510592133 5
check 0 mRipPacket 488 0 6510592133 5
check 0 mRipPacket 512 0 0 5
check 0 mRipPacket 0 16777215 0 5
check 0 mRipPacket 0 0 8589934592 5

# A call and a jump both fit one byte. The opcode itself must be proved.
sed 's/return 256+232;/return 256+233;/' "$work/ops.cl" > "$work/jump.cl"
if native "$seed" build "$work/jump.cl" mControl --strict -o "$work/jump" 2>"$work/error"; then
    echo 'accepted JMP in place of CALL' >&2
    exit 1
fi
test ! -e "$work/jump"
grep -Eq '(postcondition|proof-required) MachineControl$' "$work/error"

# Swapping a load for a store must fail before an executable is created.
sed 's/var opcode = writing==0 ? 139 : 137/var opcode = writing==0 ? 137 : 139/' "$work/ops.cl" > "$work/wrong.cl"
if native "$seed" build "$work/wrong.cl" mLocal --strict -o "$work/wrong" 2>"$work/error"; then
    echo 'accepted the reversed load/store' >&2
    exit 1
fi
test ! -e "$work/wrong"
grep -Fq 'counterexample: mLocal(position=0, writing=0)' "$work/error"
grep -Fq 'postcondition MachineLocal' "$work/error"

# Execute emitted 32- and 64-bit immediate moves, including the low zero
# word of INT64_MIN. The same source also exercises conditional jumps.
cat > "$work/wide.cl" <<'EOF'
intent Boundary<i64>(n:0..5) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result==(n==0 ? -9223372036854775808 : n==1 ? -2147483649 :
        n==2 ? -2147483648 : n==3 ? 2147483647 : n==4 ? 2147483648 : 9223372036854775807);
}
fn boundary implements Boundary {
    return [n] = n==0 ? -9223372036854775808 : n==1 ? -2147483649 :
        n==2 ? -2147483648 : n==3 ? 2147483647 : n==4 ? 2147483648 : 9223372036854775807;
}
EOF
native "$seed" build "$work/wide.cl" boundary --strict -o "$work/wide"
i=0
for value in -9223372036854775808 -2147483649 -2147483648 2147483647 2147483648 9223372036854775807; do
    test "$(native "$work/wide" "$i")" = "$value"
    i=$((i+1))
done
# A correct scan result alone cannot detect a quadratic rescan. Check
# the hit (load + return), the bounded miss, and the actual indexed
# call target. The unsigned bounds branch still precedes the byte load.
for target in linux-amd64 windows-amd64; do
    native "$seed" build examples/scan.cl scanLast --strict --target "$target" -o "$work/scan-$target"
    od -An -v -tu1 "$work/scan-$target" | awk '
        { for(i=1;i<=NF;i++) b[n++]=$i }
        function hex(p,len,  s,j) {
            for(j=0;j<len;j++) s=s sprintf("%02x",b[p+j])
            return s
        }
        END {
            for(i=0;i+18<=n;i++){
                if(b[i]!=232 || hex(i+5,5)!="4839c20f83" || hex(i+14,4)!="0fb60416") continue
                offset=b[i+1]+256*b[i+2]+65536*b[i+3]+16777216*b[i+4]
                if(offset>=2147483648) offset-=4294967296
                p=i+5+offset
                if(p<0 || p+36>n) exit 1
                if(hex(p,17)!="483b85f8fdffff7508488b85f0fdffffc3") exit 1
                if(hex(p+17,19)!="488985f8fdffff4889c7b90110000031c0f2ae") exit 1
                found++
            }
            if(found!=1) exit 1
        }'
done
echo 'AMD64 instruction encoding checks passed'
