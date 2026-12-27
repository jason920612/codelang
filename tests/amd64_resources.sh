#!/bin/sh
# Compare native reuse against an independent cold build on both targets.
# The compiler and its generated programs run with an empty PATH.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
mkfifo "$work/go" "$work/log"
begin() {
    entry=$1
    shift
    native "$seed" build "$input" "$entry" --target "$target" "$@" \
        --incremental -o "$work/$tag-first" < "$work/go" 2> "$work/log" &
    pid=$!
    exec 3> "$work/go" 4< "$work/log"
}
round() {
    out=$work/$tag-$1
    if [ "$1" != first ]; then printf '%s\n' "$out" >&3; fi
    counts=
    summary=
    while IFS= read -r line <&4; do
        case $line in
            native*) counts=$line ;;
            incremental*) summary=$line; break ;;
            verify*) ;;
            *) echo "$line" >&2; exit 1 ;;
        esac
    done
    if [ "$counts" != "native compiled=$2 code_hits=$3" ]; then
        echo "$tag $1 unexpected native counts '$counts'" >&2
        exit 1
    fi
    case $summary in
        "incremental verified=$2 proof_hits=$3 "*) ;;
        "incremental verified=0 proof_hits=12 "*) test "$1" = late ;;
        *) echo "$tag $1 unexpected proof counts '$summary'" >&2; exit 1 ;;
    esac
    shift 3
    native "$seed" build "$input" "$entry" --target "$target" "$@" -o "$out.cold"
    cmp "$out" "$out.cold"
}
end() {
    exec 3>&- 4<&-
    wait "$pid"
}
# The next body and all of its direct imports stay fixed. Its first
# text leaf precedes the anchor. Later leaves follow it. The old body
# also contains proof-only literals, which never need a relocation.
# Check both comparison and length relocations on the empty branch.
cat > "$work/consumer.cl" <<'EOF'
intent Consumer(x:string) -> string {
    uses [Identity];
    ensures result==(x=="" ? "copy" : x);
}
proc consumer implements Consumer {
    [] var backup:string = "copy";
    [] assert "proof-only"!="copy";
    [identity,x] var y:string = identity(x);
    [y] if (y=="" && #y==0) {
        [backup] y = backup;
    }
    [y] return y;
}
EOF
cat > "$work/input.clproj" <<'EOF'
project modules [
    Provider "provider.cl" uses [] exports [identity],
    ConsumerModule "consumer.cl" uses [Provider] exports [consumer]
];
EOF
provider() {
    cat > "$work/provider.cl" <<EOF
intent Identity(x:string) -> string { uses []; ensures result==x; }
proc identity implements Identity {
    $1
    [x] return x;
}
EOF
}
check_consumer() {
    if [ "$target" = linux-amd64 ]; then
        test "$(native "$out" '')" = copy
        test "$(native "$out" café)" = café
    fi
}
# Alternate an allocation, an earlier use of the same literal, an
# unrelated literal and an empty body prefix. This changes the position,
# label and string tables independently of the unchanged consumer.
for target in linux-amd64 windows-amd64; do
    for mode in '' --separate; do
        tag=$target$mode
        input=$work/input.clproj
        provider '[] var label:string = "copy";'
        begin consumer $mode
        round first 2 0 $mode
        check_consumer
        round repeat 0 2 $mode
        check_consumer
        provider '[] var label:string = "moved"; [] var data[17]:0..9 = 0;'
        round shifted 1 1 $mode
        check_consumer
        provider ''
        round short 1 1 $mode
        check_consumer
        provider '[] var label:string = "copy";'
        round shared 1 1 $mode
        check_consumer
        round last 0 2 $mode
        check_consumer
        end
    done

    # A string-producing fn with both join and span. Switch between
    # source and canonical graph without changing its executable body.
    tag=$target-graph
    input=$work/segment
    sed '/^intent PlainSegment/,$d' examples/message_segment.cl > "$input"
    native "$seed" graph "$input" > "$work/graph"
    begin segment
    round first 1 0
    cp "$work/graph" "$input"
    round graph 0 1
    if [ "$target" = linux-amd64 ]; then
        test "$(native "$out" prefix ABCDE 1 4)" = BCD
    fi
    end

    tag=$target-array
    input=examples/updates.cl
    begin localUpdate
    round first 3 0
    round state 0 3
    if [ "$target" = linux-amd64 ]; then test "$(native "$out" 2 3 9)" = 12; fi
    end

    tag=$target-events
    input=examples/delivery.clproj
    begin delivery
    round first 1 0
    round events 0 1
    if [ "$target" = linux-amd64 ]; then
        printf 'start\nretry\nack\nack\n' | native "$out" 0 0 > "$work/actual"
        printf '0\n0\n1\n1\n' | cmp - "$work/actual"
    fi
    end
done
# Reuse the same call, slice, join and assignment destinations on
# every iteration. Each shorter result must replace the previous length.
cat > "$work/drain.cl" <<'EOF'
intent DropLast(text:string) -> string {
    uses [];
    requires #text>0;
    ensures result==text[0:#text-1] && #result==#text-1;
}
fn dropLast implements DropLast {
    return [text] = text[0:#text-1]+"";
}
intent Drain(text:string) -> 0..4096 {
    uses [DropLast];
    ensures result==0;
}
proc drain implements Drain {
    [text] var copy:string = text;
    [copy] var n:0..4096 = #copy;
    [n] while (n>0)
        invariant [copy,n] n==#copy;
        decreases [n] n;
    {
        [copy,dropLast] copy = dropLast(copy);
        [n] n = n-1;
    }
    [copy] return #copy;
}
EOF
printf '%s\n' "$work/shorter" | native "$seed" build "$work/drain.cl" drain --strict \
    --incremental -o "$work/shrink" 2>"$work/counts"
grep -Fxq 'native compiled=0 code_hits=2' "$work/counts"
cmp "$work/shrink" "$work/shorter"
for text in '' Z 'café' "$(printf '%04096d' 1)"; do
    test "$(native "$work/shorter" "$text")" = 0
done

# A late, small text function follows more than 1 MiB of reachable
# machine code. The large bodies must miss without losing the small hit.
input=$work/large.cl
awk 'function zeros(n, left) {
    if(n==1) return "0"
    left=int(n/2)
    return "(" zeros(left) "+" zeros(n-left) ")"
}
BEGIN {
    part=zeros(3200)
    for (i=0;i<11;i++) {
        dep=i ? "P" (i-1) : ""
        args=i ? ",p" (i-1) : ""
        value=i ? "p" (i-1) "(x)" : "x"
        print "intent P" i "(x:0..9) -> 0..9 { uses [" dep "]; ensures result==x; }"
        print "fn p" i " implements P" i " { return [x" args "] = " value "+" part "; }"
    }
    print "intent Big(x:0..9, t:string) -> 0..9 { uses [P10]; ensures result==x; }"
    print "fn big implements Big { return [x,t,p10] = t==\"copy\" ? p10(x) : x; }"
}' > "$input"
target=linux-amd64
tag=large
begin big
round first 12 0
test "$(wc -c < "$out")" -gt 1056768
round late 11 1
test "$(native "$out" 6 copy)" = 6
test "$(native "$out" 5 other)" = 5
end
# Run the verified transitions as standalone entries. Exercise the last
# available label, a full pool, and a failed allocation with no writes.
sed '/^unverified proc mMark/,$d' compiler/machine/amd64_symbols.cl > "$work/slots.cl"
native "$seed" build "$work/slots.cl" mNamed --strict -o "$work/named"
native "$seed" build "$work/slots.cl" mBssSlot --strict -o "$work/slot"
native "$seed" build "$work/slots.cl" mReserve --strict -o "$work/reserve"
test "$(native "$work/slot" 262143 3 4097)" = 262143
test "$(native "$work/slot" 262144 3 4097)" = 0
test "$(native "$work/reserve" 80000 3 0 4097)" = '80000 80001 4105 34'
test "$(native "$work/reserve" 262143 2147483640 0 7)" = '262143 262144 2147483647 8589934562'
test "$(native "$work/reserve" 262143 2147483640 0 8)" = '-1 262143 2147483640 0'
test "$(native "$work/reserve" 262144 3 0 4097)" = '-1 262144 3 0'
test "$(native "$work/reserve" 79999 3 0 8)" = '-1 79999 3 0'
# A reserved name consumes bytes but no anonymous label. A collision
# must leave even a non-BSS binding untouched.
key=$(native "$work/named" 79999 7)
test "$key" = 171796544356359
test "$(native "$work/slot" 262144 3 "$key")" = 79999
test "$(native "$work/reserve" 262144 2147483640 0 "$key")" = '0 262144 2147483647 8589934562'
test "$(native "$work/reserve" 80000 3 0 "$key")" = '0 80000 15 34'
test "$(native "$work/reserve" 80000 3 17 "$key")" = '-1 80000 3 17'
test "$(native "$work/reserve" 80000 3 34 "$key")" = '-1 80000 3 34'
test "$(native "$work/reserve" 80000 2147483641 0 "$key")" = '-1 80000 2147483641 0'
test "$(native "$work/named" 80000 7)" = 0
test "$(native "$work/named" 0 7)" = 0
test "$(native "$work/named" 1 0)" = 0
test "$(native "$work/reserve" 80000 3 0 0)" = '-1 80000 3 0'
# Exercise the proof boundary itself. The selected slot must agree with
# the name, every occupied cell is protected, and only anonymous
# reservations advance the anonymous cursor.
reject_change() {
    sed "$1" "$work/${3:-slots}.cl" > "$work/wrong.cl"
    status=0
    native "$seed" check "$work/wrong.cl" --strict >"$work/log.bad" 2>&1 || status=$?
    if [ "$status" -ne 1 ] || ! grep -Fq "$2" "$work/log.bad"; then
        cat "$work/log.bad" >&2
        exit 1
    fi
}
reject_change '/^fn mBssSlot/,/^}/s/? request\/2147483648/? 1/' 'proof-required MachineBssSlot'
reject_change 's/if (symbolCell\[0\]!=0/if (symbolCell[0]>1/' 'precondition MachineDefine'
reject_change 's/if (request<2147483648) {/if (request>=2147483648) {/' 'update-value cursors'
# The BSS cursor advances by usable bytes plus LF. Decode the LEA
# packet independently, including the seven-byte width marker.
native "$seed" build "$work/slots.cl" mBegin --strict -o "$work/begin"
for width in 20 24 4096 65536; do
    packet=$((0x100000000bf8d4c+width*16777216))
    test "$(native "$work/begin" 3 0 "$width")" = "$packet $((9+width)) 34"
done
test "$(native "$work/begin" 3 17 20)" = '0 3 17'
test "$(native "$work/begin" 2147483624 0 22)" = "$((0x100000016bf8d4c)) 2147483647 8589934498"
test "$(native "$work/begin" 2147483624 0 23)" = '0 2147483624 0'
test "$(native "$work/begin" 2147483647 0 20)" = '0 2147483647 0'
reject_change '/^proc mBegin /,/^}/s/=start+window+1/=start+window/' 'assertion proof required'
reject_change '/^proc mBegin /,/^}/s/191\*65536/190*65536/' 'proof-required MachineBegin'
# Text symbols consume a label and preserve the BSS cursor.
native "$seed" build "$work/slots.cl" mInsertText --strict -o "$work/text"
test "$(native "$work/text" 0 0 0 0 80000 17 0 0 1)" = '80000 80000 0 1 1 80001 17 3'
test "$(native "$work/text" 0 0 65535 2093055 262143 9 0 65535 4097)" = '262143 262143 65535 65536 2097152 262144 9 8372223'
test "$(native "$work/text" 0 0 65535 8384511 262143 2147483647 0 65535 4097)" = '262143 262143 65535 65536 8388608 262144 2147483647 33538047'
# The final four-byte site, maximum label and maximum expression hint
# must all survive packing. Check both extreme signed text offsets.
native "$seed" build "$work/slots.cl" mRel --strict -o "$work/relative"
test "$(native "$work/relative" 8388604 524287 0 34359738367)" = '0 8388608 524288 288230376150925311'
# Code labels store RVAs. Patch positions are file offsets.
native "$seed" build "$work/slots.cl" mBindCode --strict -o "$work/bind"
for fn in RefLabel Destination PatchSite PatchRecord PatchIndex PatchBytes; do
    native "$seed" build "$work/slots.cl" "m$fn" --strict -o "$work/$fn"
done
test "$(native "$work/bind" 0 4096 0)" = '0 16385'
test "$(native "$work/bind" 0 8388608 7168)" = '0 33583105'
test "$(native "$work/Destination" 0 4096 16)" = -1
test "$(native "$work/Destination" 4 4096 16)" = -1
test "$(native "$work/PatchSite" 1048574 1048578 1048578 0)" = 0
test "$(native "$work/PatchSite" 8388604 8388608 0 7168)" = -8395776
limit=$((1024+7168+4+2147483647))
test "$(native "$work/PatchSite" 1024 1028 "$limit" 7168)" = 2147483647
test "$(native "$work/PatchSite" 1024 1028 "$((limit+1))" 7168)" = 2147483648
test "$(native "$work/PatchSite" 1024 1027 8192 7168)" = 2147483649
test "$(native "$work/PatchSite" 8388605 8388608 0 0)" = 2147483649
test "$(native "$work/PatchSite" 8388605 8388608 -1 0)" = 2147483650
# A maximum resource hint and label must not change the field offset.
for site in 0 1048572 1048573 1048574 1048575 1048576 2097150 8388604; do
    record=$(((131071*8388608+site)*262144+262143))
    test "$(native "$work/RefLabel" "$record")" = 262143
    disp=$(native "$work/PatchRecord" "$record" "$((site+4))" "$((site+7168+4+16909060))" 7168)
    test "$disp" = 16909060
    if [ "$site" -le 1048572 ]; then
        index=$site
        expected="0 $((site+4)) 4 3 2 1"
    else
        index=0
        expected="$((4294967296+disp)) $site 11 22 33 44"
    fi
    test "$(native "$work/PatchIndex" "$record")" = "$index"
    test "$(native "$work/PatchBytes" 37 11 22 33 44 "$record" "$disp")" = "$expected"
done
test "$(native "$work/PatchBytes" 37 11 22 33 44 "$record" -8395776)" = "$((8589934592-8395776)) 8388604 11 22 33 44"
test "$(native "$work/PatchBytes" 37 11 22 33 44 0 -1)" = '0 4 255 255 255 255'
test "$(native "$work/PatchBytes" 37 11 22 33 44 0 2147483647)" = '0 4 255 255 255 127'
for error in 1 2 3; do
    test "$(native "$work/PatchBytes" 37 11 22 33 44 0 "$((2147483647+error))")" = "-$error 37 11 22 33 44"
done
reject_change '/^proc mBindCode /,/^}/s/address\*4+1/address*4+2/' 'assertion proof required'
reject_change '/^proc mPatchSite /,/^}/s/address-site-bias-4/address-site-bias*0-4/' 'assertion proof required'
reject_change '/^proc mPatchRecord /,/^}/s/262144%8388608/262144%4194304/' 'proof-required MachinePatchRecord'
reject_change '/^fn mPatchIndex /,/^}/s/site<=1048572/site<1048572/' 'proof-required MachinePatchIndex'
reject_change '/^proc mPatchBytes /,/^}/s/? position\[0\] : site/? 0 : site/' 'update-value position'
reject_change '/^proc mPatchBytes /,/^}/s/\[cells,b\] cells\[2\]=b%256/[cells,a] cells[2]=a%256/' 'assertion proof required'
sed -n '/^intent MachineCacheStart/,/^intent MachineCondition/{ /^intent MachineCondition/!p; }' \
    compiler/machine/lowering.cl > "$work/markers.cl"
# Each of these boundary errors must fail its contract, even when the
# modified implementation still handles ordinary fragments.
reject_change '/^fn mCacheBase /,/^}/s/528386-bank/528385-bank/' 'proof-required MachineCacheBase' markers
reject_change '/^fn mCacheSpan /,/^}/s/+3+n/+2+n/' 'proof-required MachineCacheSpan' markers
reject_change '/^fn mCacheSize /,/^}/s/7\*n/8*n/' 'proof-required MachineCacheSize' markers
reject_change '/^proc mCacheCapacity /,/^}/s/offset<4098/offset<4097/' 'proof-required MachineCacheCapacity' markers
reject_change '/^proc mCacheCapacity /,/^}/s/524285-offset/524286-offset/' 'proof-required MachineCacheCapacity' markers
reject_change '/^proc mCacheAdmit /,/^}/s/header\[2\]/header[1]/' 'proof-required MachineCacheAdmit' markers
reject_change '/^proc mCacheAdmit /,/^}/s/nPackets>room/nPackets>=room/' 'proof-required MachineCacheAdmit' markers
reject_change '/^proc mCacheAdmit /,/^}/s/header\[0\]/header[1]/' 'proof-required MachineCacheAdmit' markers
reject_change '/^proc mReuseLabels /,/^}/s/packets>0/packets>=0/' 'update-value nextLabel' markers
reject_change '/^proc mMarker /,/^}/s/label<first/label<=first/' 'proof-required MachineMarker' markers
# The key value, directory, cursor and header must describe one decision.
reject_change '/^proc mCacheRoom /,/^}/s/slotCell\[0\]=0/slotCell[0]=slotCell[0]/' 'update-value slotCell' markers
reject_change '/^proc mCachePublish /,/^}/s/+2+nPackets<524288/+2+nPackets<=524288/' 'assertion proof required' markers
reject_change '/^proc mCachePublish /,/^}/s/sizeBytes<=7\*nPackets/sizeBytes<=8*nPackets/' 'assertion proof required' markers
reject_change '/^proc mCachePublish /,/^}/s/524288-bank,1,1/524288-bank,0,1/' 'assertion proof required' markers
reject_change '/^proc mCachePublish /,/^}/s/slotCell\[0\]=0/slotCell[0]=slotCell[0]/' 'update-value slotCell' markers
reject_change '/^proc mCachePublish /,/^}/s/return ""/return "1"/' 'proof-required MachineCachePublish' markers
reject_change '/^proc mCachePublish /,/^}/s/\[writeAt\] writeAt\[0\]=writeAt\[0\];/[writeAt] writeAt[0]=4098;/' 'update-value writeAt' markers
reject_change '/^proc mCachePublish /,/^}/s/\[header\] header\[0\]=header\[0\];/[header] header[0]=0;/' 'update-value header' markers
reject_change '/^proc mCachePublish /,/^}/s/bankBit==1/bankBit==0/' 'update-value slotCell' markers
native "$seed" build "$work/markers.cl" mReuseLabels --strict -o "$work/reuse"
# A rejected header cannot consume a label. A hit returns the entire
# packet count and preserves the second cursor (the BSS byte count).
test "$(native "$work/reuse" 262143 17 1 12)" = '12 262144 17'
test "$(native "$work/reuse" 262143 17 2 12)" = '0 262143 17'
test "$(native "$work/reuse" 80000 17 1 0)" = '0 80000 17'
test "$(native "$work/reuse" 80000 17 -1 1)" = '0 80000 17'
test "$(native "$work/reuse" 262144 17 0 16382)" = '16382 262144 17'
for fn in Start Slot Room Publish Byte Step Base Span Size Capacity Admit; do
    native "$seed" build "$work/markers.cl" "mCache$fn" --strict -o "$work/$fn"
done
# Both directions of a bank swap, including the very last directory slot.
test "$(native "$work/Start" 0 0)" = '0 524288 4098'
test "$(native "$work/Start" 524288 524288)" = '0 0 4098'
for bank in 0 524288; do
    test "$(native "$work/Slot" "$bank" 1 0)" = "$((bank+2))"
    test "$(native "$work/Slot" "$bank" 4096 0)" = "$((bank+4097))"
    test "$(native "$work/Slot" "$bank" 4096 1)" = "$((524288-bank+4097))"
    # The directory must point to the opposite bank, past its directory
    # and with space for at least three header cells and one packet.
    first=$((528386-bank))
    last=$((1048572-bank))
    test "$(native "$work/Base" "$bank" 65535 1 "$first")" = "$first"
    test "$(native "$work/Base" "$bank" 1 1 "$last")" = "$last"
    test "$(native "$work/Base" "$bank" 0 1 "$first")" = 0
    test "$(native "$work/Base" "$bank" 1 0 "$first")" = 0
    test "$(native "$work/Base" "$bank" 1 1 "$((bank+4098))")" = 0
    test "$(native "$work/Base" "$bank" 1 1 "$((first-1))")" = 0
    test "$(native "$work/Base" "$bank" 1 1 "$((last+1))")" = 0
    test "$(native "$work/Span" "$last" 1)" = 1
    test "$(native "$work/Span" "$last" 2)" = 0
    test "$(native "$work/Span" "$first" 16382)" = 16382
    test "$(native "$work/Span" "$first" 16383)" = 0
    test "$(native "$work/Capacity" "$((first-1))")" = 0
    test "$(native "$work/Capacity" "$first")" = 16382
    test "$(native "$work/Capacity" "$last")" = 1
    test "$(native "$work/Capacity" "$((last+1))")" = 0
    # The two independent checks (publication and replay) must agree
    # at the exact packet limit and immediately beyond it.
    for slot in "$first" "$((last-16381))" "$((last-16380))" "$last"; do
        room=$(native "$work/Capacity" "$slot")
        for packets in "$room" "$((room+1))"; do
            span=$(native "$work/Span" "$slot" "$packets")
            test "$(native "$work/Admit" "$packets" 211 "$packets" "$room" 0)" = "$span"
        done
    done
done
test "$(native "$work/Admit" 7 0 1 1 8388601)" = 1
test "$(native "$work/Admit" 7 0 1 1 8388602)" = 0
test "$(native "$work/Admit" 1 0 1 0 0)" = 0
test "$(native "$work/Admit" 2 1 -1 5 0)" = 0
test "$(native "$work/Admit" 1 2 2 2 0)" = 0
test "$(native "$work/Admit" 15 2 2 2 0)" = 0
test "$(native "$work/Admit" 114674 0 16382 16382 0)" = 16382
test "$(native "$work/Span" 4098 -1)" = 0
test "$(native "$work/Span" 4098 0)" = 0
test "$(native "$work/Size" 0 16382 114674)" = 16382
test "$(native "$work/Size" 8388601 1 7)" = 1
test "$(native "$work/Size" 8388602 1 7)" = 0
test "$(native "$work/Size" 0 5 4)" = 0
test "$(native "$work/Size" 0 1 8)" = 0
test "$(native "$work/Size" 0 0 0)" = 0
# Opening a slot always retires its previous value, even for a full bank.
test "$(native "$work/Room" 1048572 4098)" = '16382 0'
test "$(native "$work/Room" 4098 507903)" = '16382 0'
test "$(native "$work/Room" 0 507904)" = '16381 0'
test "$(native "$work/Room" 4098 524284)" = '1 0'
test "$(native "$work/Room" 1048572 524285)" = '0 0'
test "$(native "$work/Room" 4098 524288)" = '0 0'
# The final packet, including a seven-byte packet, may end exactly at
# the last cell of a bank and the last byte of the image.
test "$(native "$work/Publish" 524284 2049 -2114674 0 0 1 1 4 3 8388604)" = '1 524288 1048572 4 3 1'
test "$(native "$work/Publish" 507903 2049 17 9 7 0 16382 114674 182144 8273934)" = '1 524288 507903 114674 182144 16382'
# An empty result precedes the first space. Only the directory slot
# changes. A later, smaller fragment can still claim this same cursor.
test "$(native "$work/Publish" 524284 2049 -2114674 9 7 1 2 4 3 0)" = ' 524284 0 -2114674 9 7'
test "$(native "$work/Publish" 4098 2049 17 9 7 0 1 8 3 0)" = ' 4098 0 17 9 7'
test "$(native "$work/Publish" 4098 2049 17 9 7 1 5 4 3 0)" = ' 4098 0 17 9 7'
test "$(native "$work/Publish" 4098 2049 17 9 7 1 1 7 3 8388602)" = ' 4098 0 17 9 7'
test "$(native "$work/Byte" 1 0)" = 256
test "$(native "$work/Byte" 562949953421311 255)" = 144115188075855871
test "$(native "$work/Step" 1 10 10)" = 7
test "$(native "$work/Step" 1 5 10)" = 4
test "$(native "$work/Step" 6 6 10)" = 0
test "$(native "$work/Step" 7 7 10)" = -1
test "$(native "$work/Step" 7 6 10)" = -1
test "$(native "$work/Step" 7 11 10)" = -1
native "$seed" build "$work/markers.cl" mMarker --strict -o "$work/mark"
# Function IDs are always before the first private label. The last
# record without a resource hint is one below 2^41.
test "$(native "$work/mark" 65536 80000 1 0 0 4 1)" = 0
test "$(native "$work/mark" 65537 80000 1 0 0 4 1)" = -65537
test "$(native "$work/mark" 69632 80000 1 0 0 4 1)" = -69632
test "$(native "$work/mark" 69633 80000 1 0 0 4 1)" = 0
test "$(native "$work/mark" 80000 80001 1 0 0 4 1)" = 0
test "$(native "$work/mark" 2199023255551 262143 1 0 0 4 1)" = -2000004
test "$(native "$work/mark" 2199023335552 80000 2 0 0 4 1)" = -100001
test "$(native "$work/mark" 288230376150925311 80000 3 0 0 4 1)" = -631070
test "$(native "$work/mark" 2199023335552 80000 3 0 0 4 131071)" = -368930
test "$(native "$work/mark" 80000 80000 1 0 1018 1022 1)" = -2001022
test "$(native "$work/mark" 80000 80000 1 0 4090 4094 1)" = -2004094
test "$(native "$work/mark" 80000 80000 16377 0 0 4094 1)" = -1995910
test "$(native "$work/mark" 80000 80000 1 0 114670 114674 1)" = -2114674
test "$(native "$work/mark" 80000 80000 458697 0 0 114674 1)" = -1885330
test "$(native "$work/mark" 80000 80000 3 0 0 4 1)" = 0
echo 'AMD64 incremental text and local storage passed'
