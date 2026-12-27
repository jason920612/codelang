# From the repository root:
# LC_ALL=C awk -f bootstrap/pack-reference.awk compiler/reference.clproj
#
# LC_ALL=C awk -v profile=arm64 -f bootstrap/pack-reference.awk compiler/arm64.clproj
#
# The classic project reader parses every checked prefix before binding
# the buffers and raw procedures. Reproduce that order in one source.
# Keep tokens and strings intact. The native build verifies all three
# original baselines and the release digest independently of this tool.
BEGIN {
    FS="\""
    if (!length(profile)) profile="reference"
    if (profile!="arm64" && profile!="reference") fail("unknown profile")
}
function fail(message) {
    failed=1
    print "pack-reference: " message > "/dev/stderr"
    exit 1
}
function source(path,    status,line,inBody,n,started) {
    if (seen[path]++) fail("duplicate source " path)
    while ((status=(getline line < path)) > 0) {
        if (!started++) sub(/^\357\273\277/, "", line)
        sub(/\r$/, "", line)
        sub(/^[ \t]+/, "", line)
        if (!length(line) || line ~ /^\/\//) continue
        ++n
        if (line ~ /^(buffer[ \t]|unverified[ \t]+proc[ \t])/) inBody=1
        if (inBody) tail[++raw]=line
        else head[++checked]=line
        bytes+=length(line)+1
    }
    close(path)
    if (status<0 || !n) fail("missing or empty source " path)
}
{
    sub(/\r$/, "")
    if (NR==1) sub(/^\357\273\277/, "")
    if (NR==1 && $0=="project [") { stage=1; next }
    if (stage==1 && $0 ~ /^    "((machine|macos)\/)?[A-Za-z0-9_]+\.cl",?$/) {
        if (profile!="arm64" && $2 ~ /^macos\//) fail("unexpected Mac source")
        if (last) fail("missing comma")
        last=($0 !~ /,$/)
        source("compiler/" $2)
        next
    }
    if (stage==1 && last && $0=="];") { stage=2; next }
    if (stage==2 && $0==("contracts \"" profile "_contracts.json\";")) { stage=3; next }
    if (stage==3 && $0==("effects \"" profile "_effects.json\";")) { stage=4; next }
    fail("unexpected manifest line " NR)
}
END {
    if (failed) exit 1
    if (stage!=4 || !checked || !raw) fail("incomplete project")
    if (bytes>1048576) fail("single-source capacity")
    for (i=1;i<=checked;++i) print head[i]
    for (i=1;i<=raw;++i) print tail[i]
}
