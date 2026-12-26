#!/bin/sh
# Optional debugger acceptance, separate from compiler and package checks.
# Only use the freshly built Linux examples with the configured debugger.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
addr() { sh tools/claddr.sh "$@"; }
native "$seed" build examples/simd_slice.cl repeatShift --strict --symbols -o "$work/geo"
native "$seed" build examples/heap.cl heapBack --strict --symbols -o "$work/heap"
start=$(addr "$work/geo" | awk '$3=="repeatShift" && $5==50 {print $1; exit}')
test -n "$start"
# Fixed instruction intervals are for locating the loop, not elapsed time.
cat > "$work/geo.gdb" <<'EOF'
set disable-randomization off
set confirm off
set pagination off
starti
set $base=(unsigned long)$pc-4096
break *($base+$loop)
continue
disable 1
set $i=0
while $i < 64
 printf "sample %ld\n",(unsigned long)$pc-$base
 stepi 17
 set $i=$i+1
end
printf "trace %ld %ld\n",(unsigned long)$pc-$base,*(unsigned long*)($rbp+8)-$base
continue
EOF
gdb -nx -q -batch -ex "set \$loop=$start" -x "$work/geo.gdb" --args "$work/geo" 65536 20 > "$work/geo.log"
awk '/^sample /{print $2}' "$work/geo.log" | addr --samples "$work/geo" > "$work/counts"
cat "$work/counts"
awk '$2=="shift" { found=$1 } END{exit !(found>32)}' "$work/counts"
set -- $(awk '/^trace /{print $2,$3}' "$work/geo.log")
test "$#" = 2
addr --stack "$work/geo" "$@" > "$work/trace"
cat "$work/trace"
test "$(awk '{print $3}' "$work/trace" | paste -sd, -)" = shift,repeatShift
# The allocator reports the error in its own frame. At the diagnostic
# write, the return PC locates the original allocation in heapBack.
cat > "$work/heap.gdb" <<'EOF'
set disable-randomization off
set confirm off
set pagination off
set exec-wrapper /usr/bin/prlimit --as=7000000
starti
set $base=(unsigned long)$pc-4096
catch syscall write
continue
printf "failure %ld %ld\n",(unsigned long)$pc-$base,*(unsigned long*)($rsp)-$base
disable 1
continue
EOF
gdb -nx -q -batch -x "$work/heap.gdb" --args "$work/heap" 1000000 25 4 > "$work/heap.log" 2> "$work/err"
grep -Fq 'runtime: out of memory' "$work/err"
set -- $(awk '/^failure /{print $2,$3}' "$work/heap.log")
test "$#" = 2
addr --stack "$work/heap" "$@" > "$work/trace"
cat "$work/trace"
grep -Eq 'heapBack[[:space:]]examples/heap.cl[[:space:]]10$' "$work/trace"
echo 'AMD64 sampled source locations and allocation failure passed'
