#!/bin/sh
# Verify the single-source edition against the complete AMD64 project.
set -eu
if [ "$#" != 1 ]; then
    echo "Usage: sh tests/reference_pack.sh AMD64_CLSELF" >&2
    exit 2
fi
seed=$1
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/codelang-pack.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
project=compiler/reference.clproj
src=$work/reference.cl
awk -f bootstrap/pack-reference.awk "$project" > "$src"
for report in graph contracts effects exemptions; do
    native "$seed" "$report" "$project" > "$work/project"
    native "$seed" "$report" "$src" --require-contracts compiler/reference_contracts.json \
        --require-effects compiler/reference_effects.json > "$work/packed"
    cmp "$work/project" "$work/packed"
    if [ "$report" = graph ]; then
        # Strict definitions cannot call exempt procedures. The explicit
        # raw uses lists therefore suffice to walk the raw graph from main.
        # Include every ledger name and visit each at most once, even in
        # a mutually recursive group with no edge from the entry point.
        awk '
        NR==FNR {
            if ($0 ~ /^"[A-Za-z_][A-Za-z0-9_]*":\{"statements":/) {
                split($0, field, "\"")
                raw[field[2]]=1
            }
            next
        }
        /^\{"unverified":true,"proc":"/ {
            split($0, field, "\"")
            name=field[6]
            if (!(name in raw) || name in edges) exit 1
            if (!sub(/^[^[]*"args":\[[^]]*\],"uses":\[/, "")) exit 1
            sub(/\].*$/, "")
            gsub(/"/, "")
            edges[name]=$0
        }
        END {
            if (!("main" in raw)) exit 1
            seen["main"]=1
            queue[1]="main"
            last=1
            for (i=1; i<=last; ++i) {
                if (!(queue[i] in edges)) exit 1
                n=split(edges[queue[i]], uses, ",")
                for (j=1; j<=n; ++j) {
                    key=uses[j]
                    if ((key in raw) && !(key in seen)) {
                        seen[key]=1
                        queue[++last]=key
                    }
                }
            }
            for (key in raw) if (!(key in seen) || !(key in edges)) {
                print "No reference entry path to " key
                exit 1
            }
        }
        ' "$project.limits.json" "$work/project"
    fi
    if [ "$report" = exemptions ]; then cmp "$work/project" "$project.limits.json"; fi
done
native "$seed" build "$project" main --allow-procedures -o "$work/project-ref"
native "$seed" build "$src" main --allow-procedures --require-contracts compiler/reference_contracts.json \
    --require-effects compiler/reference_effects.json -o "$work/packed-ref"
cmp "$work/project-ref" "$work/packed-ref"

# Simulate per-file BOM, CRLF and a string that looks like a comment.
# An early raw section must follow later strict declarations in the output.
root=$PWD
mkdir "$work/compiler"
cd "$work"
printf '\357\273\277project [\r\n    "one.cl",\r\n    "two.cl"\r\n];\r\ncontracts "reference_contracts.json";\r\neffects "reference_effects.json";\r\n' > "$project"
printf '\357\273\277buffer raw[1];\r\n' > compiler/one.cl
printf '\357\273\277  // skip\r\n    fn quoted implements Q { return [] = "// kept"; }\r\n' > compiler/two.cl
printf '%s\n' 'fn quoted implements Q { return [] = "// kept"; }' 'buffer raw[1];' > expected
awk -f "$root/bootstrap/pack-reference.awk" "$project" > actual
cmp actual expected
sed 's/two.cl/one.cl/' "$project" > duplicate
if awk -f "$root/bootstrap/pack-reference.awk" duplicate > actual 2> err; then exit 1; fi
test ! -s actual
grep -Fq 'duplicate source' err
echo 'Reference graph, locks, exemptions and executable agree'
