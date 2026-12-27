#!/bin/sh
# Heap arrays on AMD64: proofs, native runs, operating-system mappings,
# exhaustion, both import layouts and reuse against cold builds.
# The compiler and its generated programs run with an empty PATH.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
expect() {
    want=$1
    shift
    got=$(native "$@")
    if [ "$got" != "$want" ]; then
        echo "expected $want from $*, got $got" >&2
        exit 1
    fi
}
reject() {
    code=$1
    shift
    status=0
    native "$seed" "$@" > "$work/out" 2> "$work/error" || status=$?
    if [ "$status" = 0 ] || ! grep -q " $code" "$work/error"; then
        echo "expected $code from $*" >&2
        cat "$work/error" >&2
        exit 1
    fi
}

# Prove agreement with both capacity representations and with the
# original disjointness predicate over the entire heap domain.
cat compiler/checked.cl tests/window_equivalence.cl > "$work/windows.cl"
native "$seed" check "$work/windows.cl" --strict > "$work/windows-proof"
sed -n '/^intent RefReserve</,/^}/p; /^proc refReserve /,/^}/p' compiler/machine/reference_heap.cl > "$work/extent.cl"
cat tests/heap_equivalence.cl >> "$work/extent.cl"
native "$seed" check "$work/extent.cl" --strict > "$work/extent-proof"
grep -Fq 'VERIFIED heapExtent implements HeapExtent' "$work/extent-proof"
grep -Fq 'VERIFIED mapResult implements MapResult' "$work/extent-proof"
sed 's/var mapping=8\*room+8/var mapping=8*room/' "$work/extent.cl" > "$work/short.cl"
if native "$seed" check "$work/short.cl" --strict > "$work/out" 2> "$work/error"; then exit 1; fi
grep -Fq 'assertion proof required' "$work/error"

# Exercise binary64 declarations through the AMD64 heap range reader.
cat > "$work/mixed.cl" <<'SOURCE'
intent Pair<i64>(n: 2..1048576, x: -4.0..4.0) -> -8.0..8.0 {
    uses [];
    ensures result == x + x;
}
proc pair implements Pair {
    [n] var data[heap n]: -8.0..8.0 = 0.0;
    [data,x] data[0,2] = x;
    [data,x] data[0,2] = data[0,2] + x;
    [data] return data[1];
}
SOURCE
native "$seed" graph "$work/mixed.cl" > "$work/mixed.json"
native "$seed" source "$work/mixed.json" > "$work/mixed-src.cl"
native "$seed" build "$work/mixed-src.cl" pair --strict -o "$work/mixed"
expect -2.5 "$work/mixed" 2 -1.25
expect -2.5 "$work/mixed" 1048576 -1.25
cat > "$work/badsize.cl" <<'SOURCE'
intent Check<i64>(n: 5.0e-324..1.0e-323) -> 0..0 {
    uses [];
    ensures result==0;
}
proc checkSize implements Check {
    [n] var a[heap n]: 0..1 = 0;
    [a] return a[0];
}
SOURCE
reject 'type f64 length' check "$work/badsize.cl" --strict

# One million cells, the empty case and an early return that frees.
native "$seed" check examples/heap.cl > "$work/report"
grep -q '^VERIFIED heapBack implements HeapBack' "$work/report"
grep -q '^VERIFIED churn implements Churn' "$work/report"
native "$seed" build examples/heap.cl heapBack -o "$work/back"
expect 42 "$work/back" 1000000 999999 42
expect 0 "$work/back" 0 0 42
expect 0 "$work/back" 5 9 42
native "$seed" build examples/heap.cl churn -o "$work/churn"
expect 1000 "$work/churn" 500000 1000

# Source and graph forms carry the same marker.
native "$seed" graph examples/heap.cl > "$work/heap.json"
grep -q '\[\["heap","n"\],-100,100\]' "$work/heap.json"
native "$seed" check "$work/heap.json" > /dev/null
native "$seed" source examples/heap.cl > "$work/direct.cl"
native "$seed" source "$work/heap.json" > "$work/round.cl"
cmp "$work/direct.cl" "$work/round.cl"
grep -q 'var data\[heap n\]: -100..100 = 0;' "$work/round.cl"

# Each round maps two arrays and returns both. A limit below one round's
# request ends with the runtime message and the checked failure status.
status=0
(ulimit -v 5000; native "$work/churn" 500000 10) > "$work/out" 2> "$work/error" || status=$?
test "$status" = 2
test ! -s "$work/out"
test "$(cat "$work/error")" = 'runtime: out of memory'

probe() {
    printf '%s\n' "intent E($1) -> 0..9 { uses []; ensures $2; }" \
        "proc e implements E { $3 }" > "$work/probe.cl"
}
probe 'n: 0..2000000' 'result == 0' '[n] var a[heap n]: 0..9 = 0; [] return 0;'
reject 'array-size n' check "$work/probe.cl"
probe 'n: 1..100' 'result == 0' '[] var m: 1..9 = 5; [m] var a[heap m]: 0..9 = 0; [] return 0;'
reject 'unknown-value m' check "$work/probe.cl"
probe 'n: 1..100, i: 0..100' 'result >= 0' '[n] var a[heap n]: 0..9 = 0; [a,i] return a[i];'
reject 'index-range a' check "$work/probe.cl"
probe 'n: 1..100000' 'result >= 0' '[n] var a[heap n]: 0..9 = 0; [a] return a[2000];'
reject 'index-range a' check "$work/probe.cl"
probe 'n: 1..100' 'result >= 0' '[n] var a[heap n]: 0..9 = 0; [a] release a; [a] return a[0];'
reject 'released a' check "$work/probe.cl"
probe 'n: 1..500000' 'result == 1' \
    '[n] var a[heap n]: 0..9 = 0; [a] a[0] = 1; [a,n] a[n-1] = 5; [a] return a[0];'
reject 'proof-required E' check "$work/probe.cl"
probe 'n: 3000..500000' 'result == 0' \
    '[n] var a[heap n]: 0..9 = 0; [a] a[2000] = 1; [a] return a[2000];'
reject 'postcondition E' check "$work/probe.cl"
probe 'n: 3000..500000, i: 1024..2999, j: 1024..2999' 'result == 7' \
    '[n] var a[heap n]: 0..9 = 0; [a,i] a[i] = 7; [a,j] a[j] = 3; [a,i] return a[i];'
reject 'proof-required E' check "$work/probe.cl"
probe 'n: 3000..500000, i: 1024..2999' 'result == 7' \
    '[n] var a[heap n]: 0..9 = 0; [a,i] a[i] = 7; [a,i] return a[i];'
native "$seed" check "$work/probe.cl" > /dev/null

# Exercise both signs of the largest possible gap, then forward a loop
# write to the last cell. Its half-open region ends at 1048576 and must
# preserve the preceding cell, even after earlier individual stores.
native "$seed" build examples/heap_regions.cl across -o "$work/across"
expect 7 "$work/across" 1048576 0
expect 7 "$work/across" 1048576 1
sed '/var step/s/1048575/1048574/' examples/heap_regions.cl > "$work/inside.cl"
reject 'proof-required Across' check "$work/inside.cl"
sed '/var step/s/a\[1,1\]/a[1048575,1]/' examples/heap_regions.cl > "$work/shared.cl"
reject 'update-alias' check "$work/shared.cl"

# An event loop allocates and frees once per line. Its Windows image
# uses the wider import table, and the plain one the default width.
cat > "$work/events.cl" <<'END'
intent Tick(total[1]: 0..1000000, n: 1..100000, event: string) -> 0..1000000 {
    uses [];
    requires total[0] < 1000000;
    updates total[0] = total[0] + 1;
    ensures result == total[0] + 1;
}
proc tick implements Tick {
    [n] var scratch[heap n]: 0..1000000 = 0;
    [total] var next: 0..1000000 = total[0] + 1;
    [scratch,n,next] scratch[n-1] = next;
    [total,scratch,n] total[0] = scratch[n-1];
    [scratch,n] return scratch[n-1];
}
END
native "$seed" build "$work/events.cl" tick --events -o "$work/tick"
test "$(printf 'a\nb\nc\n' | native "$work/tick" 0 50000 | tr '\n' ' ')" = '1 2 3 '
for target in linux-amd64 windows-amd64; do
    native "$seed" build "$work/events.cl" tick --events --target "$target" -o "$work/tick-$target"
    native "$seed" build examples/heap.cl churn --target "$target" -o "$work/churn-$target"
    native "$seed" build examples/heap_capacity.cl resize --target "$target" -o "$work/resize-$target"
    native "$seed" build examples/length.cl readBack --target "$target" -o "$work/plain-$target"
done
for name in VirtualAlloc VirtualFree; do
    grep -q "$name" "$work/tick-windows-amd64"
    grep -q "$name" "$work/churn-windows-amd64"
    if grep -q "$name" "$work/plain-windows-amd64"; then
        echo "plain image imports $name" >&2
        exit 1
    fi
done

# Decode the linked allocator rather than relying on the presence of
# import names. PE calls must reach the actual IAT entry for each API
# with or without the event reader. The final jump exits with status 2.
for target in linux-amd64 windows-amd64; do
    for entry in tick churn resize plain; do
        od -An -tu1 -v "$work/$entry-$target" | awk -v entry="$entry" -v arch="$target" '
            {for(i=1;i<=NF;i++) {b[n++]=$i; hex=hex sprintf("%02x",$i)}}
            function word(p) {
                if(p<0 || p+4>n) exit 1
                return b[p]+256*b[p+1]+65536*b[p+2]+16777216*b[p+3]
            }
            function target(p,    d) {
                d=word(p)
                return p+4+(d>=2147483648 ? d-4294967296 : d)
            }
            function jump(at,to,    d) {
                d=b[base+at-1]
                if(at+(d>127 ? d-256 : d)!=to) exit 1
            }
            function api(at,slot,name,    p,rva,hint,k) {
                p=base+at
                if(b[p]!=255 || b[p+1]!=21) exit 1
                rva=target(p+2)+7168
                if(rva!=4096+8*slot || word(rva-3584+4)!=0) exit 1
                hint=word(rva-3584)-3584
                if(hint<512 || hint+length(name)+3>1024 || b[hint]!=0 || b[hint+1]!=0) exit 1
                for(k=1;k<=length(name);k++) if(sprintf("%c",b[hint+1+k])!=substr(name,k,1)) exit 1
                if(b[hint+2+length(name)]!=0) exit 1
            }
            END {
                win=(arch=="windows-amd64")
                p=index(hex,"e8060000004885c074")
                if(entry=="plain") {if(p) exit 1; exit 0}
                if(p%2!=1) exit 1
                base=(p-1)/2
                freeAt=win ? 90 : 100
                end=base+(win ? 191 : 161)
                if(target(base+1)!=base+11 || b[base+10]!=195) exit 1
                jump(10,win ? 136 : 137)
                jump(freeAt+5,freeAt-24)
                if(b[base+freeAt-24]!=195 || target(base+(win ? 161 : 150))!=base+freeAt-23) exit 1
                if(substr(hex,2*(base+freeAt-23)+1,46)!="72756e74696d653a206f7574206f66206d656d6f72790a") exit 1
                for(i=0;i<base-4;i++) if(b[i]==232) calls[target(i+1)-base]++
                if(!calls[entry=="resize" ? 11 : 0] || !calls[freeAt]) exit 1
                if(win) {
                    extra=(entry=="tick")
                    jump(136,57)
                    api(51,12+extra,"VirtualAlloc"); api(126,13+extra,"VirtualFree")
                    api(149,1,"GetStdHandle"); api(185,0,"WriteFile")
                    if(word(512+8*(11+extra)) || word(512+8*(14+extra))) exit 1
                } else {
                    jump(64,66); jump(132,137)
                    if(index(hex,"488d34cd08000000")==0 || index(hex,"0f05483d00f0ffff760231c0")==0) exit 1
                }
                if(b[end]!=233 || substr(hex,2*target(end+1)+1,14)!=(win ? "48c7c102000000" : "48c7c702000000")) exit 1
            }'
    done
done

# A session keeps the heap function's machine code while its callee's
# body changes. The reused image equals a cold build on both targets.
cat > "$work/input.clproj" <<'END'
project modules [
    Provider "provider.cl" uses [] exports [limit],
    Consumer "consumer.cl" uses [Provider] exports [consumer]
];
END
cat > "$work/consumer.cl" <<'END'
intent Consumer(n: 1..100000, item: 0..9) -> 0..9 {
    uses [Limit];
    ensures result == item;
}
proc consumer implements Consumer {
    [n] var data[heap n]: 0..9 = 0;
    [limit,item] var kept: 0..9 = limit(item);
    [data,n,kept] data[n-1] = kept;
    [data,n] return data[n-1];
}
END
provider() {
    cat > "$work/provider.cl" <<END
intent Limit(x: 0..9) -> 0..9 { uses []; ensures result == x; }
proc limit implements Limit {
    $1
    [x] return x;
}
END
}
cp "$work/consumer.cl" "$work/consumer.heap"
mkfifo "$work/go" "$work/log"
for target in linux-amd64 windows-amd64; do
    provider '[] var spare: 0..1 = 0;'
    native "$seed" build "$work/input.clproj" consumer --target "$target" \
        --incremental -o "$work/$target-first" < "$work/go" 2> "$work/log" &
    pid=$!
    exec 3> "$work/go" 4< "$work/log"
    # Changing the last heap user must also switch the PE import layout.
    # Reintroduce it without restarting the compiler or clearing a file.
    for step in first second plain restored; do
        case "$step" in
            second) provider '[] var spare: 0..2 = 1;';;
            plain) sed '/var data\[heap/d; /data\[n-1\] = kept/d; s/\[data,n\] return data\[n-1\]/[kept] return kept/' \
                "$work/consumer.heap" > "$work/consumer.cl";;
            restored) cp "$work/consumer.heap" "$work/consumer.cl";;
        esac
        if [ "$step" != first ]; then
            printf '%s\n' "$work/$target-$step" >&3
        fi
        counts=
        while IFS= read -r line <&4; do
            case $line in
                native*) counts=$line ;;
                incremental*) break ;;
                verify*) ;;
                *) echo "$line" >&2; exit 1 ;;
            esac
        done
        if [ "$step" = second ] && [ "$counts" != 'native compiled=1 code_hits=1' ]; then
            echo "$target unexpected native counts '$counts'" >&2
            exit 1
        fi
        native "$seed" build "$work/input.clproj" consumer --target "$target" -o "$work/$target-$step.cold"
        cmp "$work/$target-$step" "$work/$target-$step.cold"
    done
    exec 3>&- 4<&-
    wait "$pid"
    cmp "$work/$target-second" "$work/$target-restored"
    if grep -q 'VirtualAlloc' "$work/$target-plain"; then exit 1; fi
done
expect 7 "$work/linux-amd64-second" 100000 7
expect 7 "$work/linux-amd64-plain" 100000 7
expect 7 "$work/linux-amd64-restored" 100000 7
echo 'AMD64 heap bindings, mappings, imports and incremental replay passed'
