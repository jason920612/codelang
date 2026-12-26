#!/bin/sh
# The only external commands prepare or inspect fixtures, never compile them.
set -eu
seed=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=$work/app.clproj
reject() {
    error=$1
    shift
    status=0
    native "$seed" "$@" > "$work/out" 2>"$work/err" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "$error" "$work/err"; then
        cat "$work/err" >&2
        echo "Expected $error, status $status" >&2
        exit 1
    fi
    test ! -e "$work/rejected"
}
measure() {
    if [ -x /usr/bin/time ]; then
        /usr/bin/time -f 'Peak resident set %M KiB' env PATH='' "$@"
    else
        native "$@"
    fi
}
# Use the same 1,024 physical files for ordinary projects and separate
# builds. The chain ends just across a page boundary in the compact case.
chain() {
    awk -v dir="$work" -v width="$1" 'BEGIN {
        print "project modules ["
        for (i=1;i<=1024;i++) {
            prev=i-1
            file="m" i ".cl"
            print (prev ? "," : "") "M" i " \"" file "\" uses [" (prev ? "M" prev : "") "] exports [f" i "]"
            path=dir "/" file
            head="intent I" i "(x:0..9) -> " i ".." (i+9) " { uses [" (prev ? "I" prev : "") "]; ensures result==x+" i "; }\n"
            tail="fn f" i " implements I" i " { return [x" (prev ? ",f" prev : "") "] = " (prev ? "f" prev "(x)" : "x") "+1; }"
            if (width) printf "%*s",width-length(head)-length(tail),"" > path
            else if (i==1024) for(j=0;j<32768;j++) print "" > path
            printf "%s%s",head,tail > path
            close(path)
        }
        print "];"
    }' > "$project"
}
chain 0
plain=$work/plain.clproj
awk 'BEGIN {
    printf "project ["
    for (i=1;i<=1024;i++) printf "%s\"m%d.cl\"", i==1 ? "" : ",", i
    print "];"
}' > "$plain"
native "$seed" build "$plain" f1024 --strict -o "$work/plain"
test "$(native "$work/plain" 7)" = 1031
printf '%s\n' "$work/repeat" | native "$seed" build "$project" f1024 --incremental \
    --proof-costs -o "$work/compact" 2>"$work/log"
grep -Fq 'native compiled=0 code_hits=1024' "$work/log"
grep -Fq 'incremental verified=0 proof_hits=1024' "$work/log"
grep -Fq 'm1024.cl:32770' "$work/log"
cmp "$work/compact" "$work/repeat"
cmp "$work/compact" "$work/plain"
for manifest in "$plain" "$project"; do
    native "$seed" context "$manifest" f1024 --links > "$work/out"
    grep -Fq 'm1024.cl","line":32770' "$work/out"
    grep -Fq '"op":"call","line":32770' "$work/out"
done
sed 's/];$/,"missing.cl"];/' "$plain" > "$work/too-many.clproj"
reject 'limit' check "$work/too-many.clproj"
printf '\n?' >> "$work/m1024.cl"
reject 'm1024.cl:32771:' diagnose "$plain"
grep -Fq 'm1024.cl","line":32771' "$work/out"

# The ordinary 2 MiB ceiling is independent of the source count. Separate
# builds accept the full 64 MiB at exactly 64 KiB per member.
chain 65536
reject 'm33.cl:1: limit project bytes' check "$project"
measure "$seed" build "$project" f1024 --separate -o "$work/all"
test "$(native "$work/all" 7)" = 1031
printf '%s\n' "$work/warm" | native "$seed" build "$project" f1024 --module M1024 --incremental --separate \
    --proof-costs -o "$work/cold" 2>"$work/log"
grep -Fq 'native compiled=0 code_hits=1024' "$work/log"
grep -Fq 'incremental verified=0 proof_hits=1024' "$work/log"
grep -Fq 'module=M1024 function=f1024 kind=cache' "$work/log"
grep -Fq 'm1024.cl:2' "$work/log"
cmp "$work/all" "$work/cold"
cmp "$work/all" "$work/warm"
printf ' ' >> "$work/m1024.cl"
reject 'm1024.cl:1: limit project bytes' build "$project" f1024 --separate -o "$work/rejected"

# Reuse pages with a different length and leave a syntax error just
# after a page boundary. The JSON and text must both identify the file.
printf '%*s' 32768 '' | tr ' ' '\n' > "$work/m1024.cl"
printf '?' >> "$work/m1024.cl"
reject 'm1024.cl:32769:' diagnose "$project" --separate
grep -Fq 'm1024.cl","line":32769' "$work/out"

# All body members together exceed 16,383 statements and 65,535 edge
# slots. Each batch fits. Compile both with and without proof reuse.
awk -v dir="$work" 'BEGIN {
    print "project modules ["
    for (i=1;i<=16;i++) {
        prev=i-1
        file="m" i ".cl"
        print (prev ? "," : "") "M" i " \"" file "\" uses [" (prev ? "M" prev : "") "] exports [f" i "]"
        path=dir "/" file
        print "intent I" i "(x:0..9) -> 0..9 { uses [" (prev ? "I" prev : "") "]; ensures result==x; }" > path
        print "proc f" i " implements I" i " {" > path
        for (j=0;j<2100;j++) print "[x] assert x>=0;" > path
        print "[x" (prev ? ",f" prev : "") "] return " (prev ? "f" prev "(x)" : "x") "; }" > path
        close(path)
    }
    print "];"
}' > "$project"
reject 'limit' build "$project" f16 -o "$work/rejected"
measure "$seed" build "$project" f16 --separate -o "$work/statements"
test "$(native "$work/statements" 7)" = 7
printf '%s\n' "$work/again" | native "$seed" build "$project" f16 --separate --incremental \
    -o "$work/initial" 2>"$work/stats"
cmp "$work/statements" "$work/initial"
cmp "$work/statements" "$work/again"
grep -Fq 'incremental verified=0 proof_hits=16' "$work/stats"
grep -Fq 'native compiled=0 code_hits=16' "$work/stats"
sed '3s/\[x\]/[]/' "$work/m16.cl" > "$work/wrong"
mv "$work/wrong" "$work/m16.cl"
reject 'm16.cl:3: missing-dependency x' build "$project" f16 --separate -o "$work/rejected"
# Recycle the same statement slots first as heap and loop declarations,
# then as floating locals, and finally as ordinary integer assignments.
cp examples/heap.cl "$work/m1.cl"
cat > "$work/m2.cl" <<'EOF'
intent Same<i64>(x:0.0..9.0) -> 0.0..9.0 { uses []; ensures result==x; }
proc same implements Same {
    [x] var y:0.0..9.0 = x;
    [y] return y;
}
EOF
cat > "$work/m3.cl" <<'EOF'
intent Relay(x:0..9) -> 0..9 { uses [HeapBack]; ensures result==x; }
proc relay implements Relay {
    [x] var y = x;
    [y,heapBack] return heapBack(1,0,y);
}
EOF
cat > "$project" <<'EOF'
project modules [
    Heap "m1.cl" uses [] exports [heapBack],
    Real "m2.cl" uses [] exports [same],
    Integer "m3.cl" uses [Heap] exports [relay]
];
EOF
native "$seed" build "$project" relay --separate -o "$work/relay"
test "$(native "$work/relay" 9)" = 9
native "$seed" build "$project" same --separate -o "$work/real"
test "$(native "$work/real" 3.5)" = 3.5
for report in effects contracts modules check; do
    native "$seed" "$report" "$project" > "$work/ordinary"
    native "$seed" "$report" "$project" --separate > "$work/by-module"
    cmp "$work/ordinary" "$work/by-module"
done
echo 'AMD64 separate file, source, statement and dependency capacity passed'
