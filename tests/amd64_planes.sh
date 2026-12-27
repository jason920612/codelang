#!/bin/sh
# Reassemble and execute code in all seven planes. The final small caller
# must survive a cache hit with its literal and inter-module relocation.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
generate() {
    n=$1
awk -v dir="$work" -v count="$n" '
function zeros(n, h) {
    if (n==1) return "0.0"
    h=int(n/2)
    return "(" zeros(h) "+" zeros(n-h) ")"
}
BEGIN {
    tree=zeros(512)
    print "project modules ["
    for(i=1;i<=count;i++){
        prev=i-1
        file="m" i ".cl"
        path=dir "/" file
        print (prev ? "," : "") "M" i " \"" file "\" uses [" (prev ? "M" prev : "") "] exports [f" i "]"
        print "intent I" i "<i64>(x:0.5..0.5) -> 0.5..0.5 { uses [" (prev ? "I" prev : "") "]; ensures result==x; }" > path
        print "fn f" i " implements I" i " { return [x" (prev ? ",f" prev : "") "] = " (prev ? "f" prev "(x)" : "x") "+" tree "; }" > path
        close(path)
    }
    print ",Final \"final.cl\" uses [M" count "] exports [entry]];"
    print "intent Entry<i64>(x:0.5..0.5) -> string { uses [I" count "]; ensures result==\"ready\"; }" > (dir "/final.cl")
    print "fn entry implements Entry { return [f" count ",x] = f" count "(x)==0.5 ? \"ready\" : \"no\"; }" > (dir "/final.cl")
}' > "$work/app.clproj"
}
generate 150
for target in linux-amd64 windows-amd64; do
    native "$seed" build "$work/app.clproj" entry --separate --target "$target" -o "$work/$target"
    size=$(wc -c < "$work/$target")
    test "$size" -gt 7340032 && test "$size" -le 8388608 || exit 1
    # The pool fills partway through the 150 large functions. Partial
    # writes must leave room for the small caller at the very end.
    # A third request reads the generation built by replaying the second.
    printf '%s\n' "$work/$target.warm" "$work/$target.again" | \
        native "$seed" build "$work/app.clproj" entry --separate --incremental \
        --target "$target" -o "$work/$target.cold" 2>"$work/log"
    test "$(grep -Fc 'native compiled=87 code_hits=64' "$work/log")" = 2
    test "$(grep -Fc 'incremental verified=0 proof_hits=151' "$work/log")" = 2
    cmp "$work/$target" "$work/$target.cold"
    cmp "$work/$target" "$work/$target.warm"
    cmp "$work/$target" "$work/$target.again"
    echo "$target $size bytes"
done
test "$(native "$work/linux-amd64.warm" 0.5)" = ready
generate 153
for target in linux-amd64 windows-amd64; do
    status=0
    native "$seed" build "$work/app.clproj" entry --separate --target "$target" -o "$work/rejected" \
        > "$work/out" 2> "$work/err" || status=$?
    test "$status" = 1
    grep -Eq 'image too large|invalid RIP' "$work/err" || { cat "$work/err" >&2; exit 1; }
    test ! -s "$work/out"
    test ! -e "$work/rejected"
done
echo 'AMD64 wide image relocation, publication and size checks passed'
