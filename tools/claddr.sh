#!/bin/sh
# Print executable-relative source intervals or look up sampled PCs.
# The build itself needs none of these inspection utilities.
set -eu
mode=locate
expect=
base=0
die() { printf '%s\n' "$*" >&2; exit 1; }
while [ "$#" -gt 0 ]; do
    case "$1" in
        --base) base=${2:?missing load base}; shift 2 ;;
        --expect) expect=${2:?missing image ID}; shift 2 ;;
        --id|--stack|--samples|--list) mode=${1#--}; shift ;;
        --) shift; break ;;
        -*) die "unknown option $1" ;;
        *) break ;;
    esac
done
test "$#" -gt 0 || die "usage: claddr.sh [--base ADDRESS] [--expect ID] [--list|--id|--stack|--samples] IMAGE [PC ...]"
file=$1
shift
# Use one open image even if the path is replaced during inspection.
exec 3< "$file"
image=/proc/self/fd/3
size=$(wc -c < "$image")
[ "$size" -ge 12 ] && [ "$size" -le 8388608 ] || die "invalid image size"
if [ -n "$expect" ] || [ "$mode" = id ]; then
    id=$(sha256sum < "$image")
    id=${id%% *}
    [ -z "$expect" ] || [ "$id" = "$expect" ] || die "image ID mismatch"
    if [ "$mode" = id ]; then printf '%s\n' "$id"; exit 0; fi
fi
end=$((size-12))
magic=$(od -An -tx1 -j "$((end+4))" -N8 "$image" | tr -d ' \n')
[ "$magic" = 434c4d4150303031 ] || die "no CLMAP001 symbols"
start=$(od -An -tu4 -j "$end" -N4 "$image" | tr -d ' \n')
[ "$start" -ge 1024 ] && [ "$start" -lt "$end" ] || die "invalid map offset"
if [ "$mode" = locate ] && [ "$#" = 0 ]; then mode=list; fi
if [ "$mode" = stack ] && [ "$#" = 0 ]; then die "missing stack PCs"; fi
if [ "$mode" = samples ] && [ "$#" != 0 ]; then die "supply one PC per line on stdin"; fi
export LC_ALL=C
{
    od -An -v -tu1 -j "$start" -N "$((end-start))" "$image" || exit 1
    echo END
    if [ "$mode" = samples ]; then cat; else for pc do printf '%s\n' "$pc"; done; fi
} | awk -v base="$base" -v mode="$mode" -v lengthBytes="$((end-start))" '
function bad(msg) { print msg > "/dev/stderr"; failed=1; exit 1 }
function decimal(x,    i,n,d) {
    if (x ~ /^[0-9]+$/) n=x+0
    else {
        if (x !~ /^0[xX][0-9a-fA-F]+$/) bad("invalid address")
        n=0
        for(i=3;i<=length(x);i++) {
            d=index("0123456789abcdef",tolower(substr(x,i,1)))-1
            n=n*16+d
        }
    }
    if (n>9007199254740991) bad("address too large")
    return n
}
function closeSpan() {
    if (at<prev) bad("backward map")
    if (active && at>prev) {
        lo[++rows]=prev
        hi[rows]=at
        owner[rows]=moduleName=="" ? fn : moduleName "." fn
        source[rows]=path
        lines[rows]=line
    }
    prev=at
}
function octet(b) {
    if (strings) {
        if (b) { text=text sprintf("%c",b); return }
        if (strings==3) fn=text
        else if (strings==2) path=text
        else {
            moduleName=text
            if (!length(fn) || !length(path)) bad("empty source")
            active=1
        }
        text=""; strings--; return
    }
    word+=b*power
    power*=256
    if (++part<4) return
    power=1; part=0
    if (!marker) { at=word; word=0; marker=1; return }
    tag=word%4
    if (tag==3 || at>8395776 || word>8388610 || (tag==1 ? active : !active)) bad("invalid symbol record")
    closeSpan()
    line=int(word/4)
    if (tag==1) strings=3
    if (tag==2) active=0
    word=0; marker=0
}
function resolve(pc,     l,r,m) {
    l=1; r=rows
    while(l<=r) {
        m=int((l+r)/2)
        if(pc<lo[m]) r=m-1
        else if(pc>=hi[m]) l=m+1
        else return m
    }
    return 0
}
function display(i) {
    if(i) printf "%d\t%d\t%s\t%s\t%d\n",lo[i],hi[i],owner[i],source[i],lines[i]
    else print "<unmapped>"
}
BEGIN { power=1; base=decimal(base) }
!done && $0=="END" {
    if (bytes!=lengthBytes || !rows || part || marker || strings || active) bad("incomplete map")
    done=1
    if(mode=="list") for(i=1;i<=rows;i++) display(i)
    next
}
!done { for(i=1;i<=NF;i++){ octet($i); bytes++ } next }
{
    if (NF!=1) bad("expected one PC per line")
    pc=decimal($1)-base
    if(mode=="stack" && depth++) pc--
    row=resolve(pc)
    if(mode=="samples") hits[row ? owner[row] : "<unmapped>"]++
    else display(row)
}
END {
    if(failed) exit 1
    if(!done) bad("truncated symbol stream")
    if(mode=="samples") for(name in hits) printf "%d\t%s\n",hits[name],name
}'
