#!/bin/sh
# Check the contracts in isolation, then exercise their caller through
# saved reads. A failed proof must name the altered rule or assertion.
set -eu
seed=${1:-./clself}
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
trap 'exit 1' HUP INT TERM
check() { PATH='' "$seed" check "$1" --strict > "$d/out"; }
reject() {
    sed "$1" "$d/source.cl" > "$d/changed.cl"
    status=0
    check "$d/changed.cl" 2>"$d/err" || status=$?
    if [ "$status" != 1 ] || ! grep -Eq "$2" "$d/err"; then
        cat "$d/err" >&2
        echo "Expected $2 for $1" >&2
        exit 1
    fi
}

sed -n '/^intent Relation(/,/^}/p; /^fn relation /,/^}/p' compiler/order.cl > "$d/source.cl"
awk '/^intent ReadSlot\(/ { active=1 }
     active { print }
     /^proc readExclusion / { last=1 }
     last && /^}/ { exit }' compiler/radix.cl >> "$d/source.cl"
check "$d/source.cl"
reject 's/loA > hiB/loA >= hiB/' 'proof-required IndexBounds'
reject 's/side <= 1/side <= 2/' '(postcondition|proof-required) IndexOrder'
reject 's/rightId > last/rightId >= last/' 'proof-required IndexOrder'
reject 's/x\*1024+y/y*1024+x/' 'proof-required ReadPair'
reject 's/answer != relation/answer == relation/' '(postcondition|proof-required) ReadExclusion'
reject 's/used == 32/used == 31/' 'proof-required ReadExclusion'

# Equal values alone do not imply equal positions. A strict difference
# excludes equal positions only within the same array and version.
cat > "$d/source.cl" <<'EOF'
intent Separate(a[4]: 0..9, i: 0..3, j: 0..3) -> 0..0 {
    uses [];
    ensures result == 0;
}
proc separate implements Separate {
    [a,i] var first = a[i];
    [a,j] var second = a[j];
    [first,second] if (first < second) {
        [i,j] assert i != j;
    }
    [] return 0;
}

intent Snap(a[4]: 0..9, i: 0..3, j: 0..3) -> 0..9 {
    uses []; updates a[i] = 0; ensures result == a[i];
}
proc snap implements Snap {
    [a,i] var x = a[i];
    [a,j] var y = a[j];
    [a,i] a[i] = 0;
    [i,j] if (i == j) { [x,y] assert x == y; }
    [x] return x;
}


intent SharedEnd(i: 0..1, j: 1..2) -> 0..9 {
    uses [];
    ensures result == (i == j ? 5 : 0);
}
proc sharedEnd implements SharedEnd {
    [] var data[3]: 0..9 = 0;
    [data,i] data[i] = 5;
    [data,j] var saved = data[j];
    [data,i] data[i] = 9;
    [saved] return saved;
}
EOF
check "$d/source.cl"
reject 's/first < second/first <= second/' 'assertion proof required'
reject 's/first < second/first == second/; s/assert i != j/assert i == j/' 'assertion proof required'
reject '/^intent Separate/s/a\[4\]: 0\.\.9,/a[4]: 0..9, b[4]: 0..9,/; s/\[a,j\] var second = a\[j\]/[b,j] var second = b[j]/' 'assertion proof required'
reject 's/\[x,y\] assert x == y/[a,i,y] assert a[i] == y/' 'assertion proof required'
reject 's/i == j ? 5/i == j ? 0/' 'proof-required SharedEnd'
reject 's/i == j ? 5/i == j ? 9/' 'proof-required SharedEnd'

# Exercise both read gates with their original signed input domains.
sed -n '/^intent ReadAxis</,/^}/p; /^proc readAxis /,/^}/p' compiler/radix.cl > "$d/source.cl"
sed -n '/^intent LiteralByte</,/^}/p; /^proc literalByte /,/^}/p' compiler/unit_rules.cl >> "$d/source.cl"
check "$d/source.cl"
reject 's/least >= #text/least > #text/' 'index-range text'
reject 's/least != most/least > most/' 'proof-required LiteralByte'
reject 's/#text != expected/#text > expected/' 'proof-required LiteralByte'
reject 's/position == 16/position == 15/' 'proof-required ReadAxis'
reject 's/afterRead <= before/afterRead < before/' 'proof-required ReadAxis'

cat > "$d/source.cl" <<'EOF'
intent Position(i: 0..1) -> 65..66 {
    uses [];
    ensures result == 65+i;
}
proc position implements Position {
    [] var source: string = "AB";
    [i] if (i == 0) { [source,i] return source[i]; }
    [source] return source[1];
}

intent Input(data[4]: 0..9, i: 0..3) -> 1..9 {
    uses [];
    requires data[i] > 0 && data[i] < 10;
    ensures result == data[i];
}
proc input implements Input {
    [data,i] return data[i];
}
EOF
check "$d/source.cl"
reject 's/source\[1\]/source[2]/' 'index-range source'
reject 's/source\[1\]/source[0]/' 'proof-required Position'
reject 's/data\[i\] > 0/data[i] >= 0/' 'output-range input'
echo 'Index evidence, snapshot separation, saved reads, literal bytes and entry axes passed'
