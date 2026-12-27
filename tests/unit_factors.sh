#!/bin/sh
# Shared unit normalization for the native, application and reference readers.
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
native() { PATH='' "$@"; }
cat > "$work/mixed.cl" <<'EOF'
intent Mix(x:0..9 @Z*A*B/B/C/S/S) -> 0..9 @A*Z/C/S/S { uses []; ensures result==x; }
fn mix implements Mix { return [x] = x; }
intent Inverse(x:0..9 @B/B/S/A) -> 0..9 @1/A/S { uses []; ensures result==x; }
fn inverse implements Inverse { return [x] = x; }
intent Ratio(x:0..9 @1/A/B, y:1..3 @1/B/C) -> 0..9 @C/A { uses []; ensures result==x/y; }
fn ratio implements Ratio { return [x,y] = x/y; }
EOF

# Sixteen 63-byte divisors produce the full 1,025-byte reciprocal.
atom=$(printf 'A%062d' 1)
product=1
for i in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16; do product=$product/$atom; done
test "${#product}" -eq 1025
cat >> "$work/mixed.cl" <<EOF
intent Long(x:0..9 @$product) -> 0..9 @$product { uses []; ensures result==x; }
fn longUnit implements Long { return [x] = x; }
EOF
sed 's|@1/A/S|@1/S/A/A|' "$work/mixed.cl" > "$work/wrong.cl"
sed "s|@$product|@$product/Q|" "$work/mixed.cl" > "$work/extra.cl"
sed -n '/^intent FactorPiece(/,/^}/p; /^fn factorPiece /,/^}/p' compiler/unit_rules.cl > "$work/piece.cl"
sed '/^fn factorPiece /,/^}/s|"1/"|"/"|' "$work/piece.cl" > "$work/reciprocal.cl"
sed '/^fn factorPiece /,/^}/s|"\*"|"/"|' "$work/piece.cl" > "$work/product.cl"

reject() {
    if native "$reader" check "$work/$1.cl" --strict > "$work/out" 2> "$work/err"; then
        echo "$reader accepted $1" >&2
        exit 1
    fi
    grep -Eq "$2" "$work/err" || { cat "$work/err" >&2; exit 1; }
}
test "$#" -gt 0
for reader do
    native "$reader" check "$work/piece.cl" --strict > "$work/out"
    native "$reader" graph "$work/mixed.cl" --strict > "$work/graph"
    for expected in 'A*Z/C/S/S' '1/A/S' 'C/A' "$product"; do
        grep -Fq "\"output\":[0,9,\"$expected\"]" "$work/graph"
    done
    native "$reader" source "$work/graph" --strict > "$work/source"
    native "$reader" graph "$work/source" --strict > "$work/again"
    cmp "$work/graph" "$work/again"
    if [ -f "$work/first" ]; then cmp "$work/first" "$work/graph"; else cp "$work/graph" "$work/first"; fi
    reject wrong unit-mismatch
    reject extra unit-limit
    reject reciprocal '(postcondition|proof-required) FactorPiece'
    reject product '(postcondition|proof-required) FactorPiece'
done
echo 'Unit products, reciprocal spelling, cancellation, maximum width and rejection passed'
