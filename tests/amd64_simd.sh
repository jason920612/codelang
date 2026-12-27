#!/bin/sh
# Probe the emitted SSE2 loop and compare independent lanes, the scalar
# tail, and programs whose dependencies require sequential evaluation.
set -eu
seed=$1
src=examples/simd_slice.cl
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
image() { od -An -v -tx1 "$1" | tr -d ' \n'; }
scalar() {
    case "$(image "$1")" in
        *f3410f6f00*|*f3410f7f00*) echo "unexpected packed loop in $1" >&2; exit 1 ;;
    esac
}
for target in linux-amd64 windows-amd64; do
    out="$work/$target"
    printf '%s\n' "$out.warm" | native "$seed" build "$src" probe --target "$target" \
        --strict --incremental -o "$out" 2> "$work/log" || { cat "$work/log" >&2; exit 1; }
    grep -Fq 'native compiled=0' "$work/log"
    cmp "$out" "$out.warm"
    # CMP remaining,2; JB tail; MOVDQU; MULPD; ADDPD; MOVDQU;
    # ADD pointer,16; SUB remaining,2; JMP guard.
    case "$(image "$out")" in
        *4983f9020f82*f3410f6f00*660f59c1*660f58c1*f3410f7f004983c0104983e902e9*) ;;
        *) echo "missing packed multiply/add in $out" >&2; exit 1 ;;
    esac
done
p=$work/linux-amd64
for n in 0 1 2 3 17 1000000; do
    size=$((n+2))
    expect -2.0 "$p" "$n" "$size" 0 1.5
    expect -1.0 "$p" "$n" "$size" "$((n+1))" 1.5
    if [ "$n" -gt 0 ]; then
        expect 0.0 "$p" "$n" "$size" 1 -2.0
        expect 1.1102230246251565e-16 "$p" "$n" "$size" "$n" -1.9999999999999998
    fi
    if [ "$n" -gt 1 ]; then
        expect 2.0 "$p" "$n" "$size" 2 1.9999999999999998
        expect 1.0 "$p" "$n" "$size" "$((n-1))" 5e-324
    fi
done
# Rounding before subtraction gives zero. FMA would give a nonzero value.
sed 's/-2\.0\.\.2\.0/-10.0..10.0/g; s/0\.5 + 1\.0/0.1 - 1.0/g' "$src" > "$work/rounded.cl"
native "$seed" build "$work/rounded.cl" probe --strict -o "$work/rounded"
for pos in 1 2 3; do expect 0.0 "$work/rounded" 3 5 "$pos" 10.0; done

# The map is still checked, but a conditional must keep its scalar arms.
sed 's/data\[each\] \* 0\.5 + 1\.0/data[each] < 0.0 ? -data[each] : data[each]/g; s/x \* 0\.5 + 1\.0/(x < 0.0 ? -x : x)/' \
    "$src" > "$work/conditional.cl"
native "$seed" build "$work/conditional.cl" probe --strict -o "$work/conditional"
scalar "$work/conditional"
expect 1.5 "$work/conditional" 4 6 2 -1.5

# The first assignment changes the next lane's input or destination.
cat > "$work/ordered.cl" <<'EOF'
intent Overlap<i64>() -> 2.0..2.0 { uses []; ensures result == 2.0; }
proc overlap implements Overlap {
    [] var v[3]: 0.0..2.0 = 0.0;
    [v] v[1,2] = v[0,2] + 1.0;
    [v] return v[2];
}
intent Moving<i64>() -> 1.0..1.0 { uses []; ensures result == 1.0; }
proc moving implements Moving {
    [] var v[3]: 0.0..1.0 = 0.0;
    [v] v[(v[0] == 0.0 ? 0 : 1),2] = 1.0;
    [v] return v[2];
}
EOF
for fn in overlap moving; do
    native "$seed" build "$work/ordered.cl" "$fn" --strict -o "$work/$fn"
    scalar "$work/$fn"
done
expect 2.0 "$work/overlap"
expect 1.0 "$work/moving"
native "$seed" build examples/vectors.cl dot --strict -o "$work/dot"
scalar "$work/dot"
expect 1.0e-20 "$work/dot" 1 1e-20 -1 1e-20 1 1 1 1
# Identical source operations, but only binary64 may use packed doubles.
# At 2^24 the binary32 addition of one rounds to the even lower endpoint.
cat > "$work/narrow.cl" <<'EOF'
intent Gap<i64>(x[2]:f32 -16777216.0..16777216.0, step:f32 1.0..1.0,
                out[2]:f32 -40000000.0..40000000.0) -> 0..0 {
    uses [];
    updates out[0] = (x[0]+step)-x[0];
    updates out[1] = (x[1]+step)-x[1];
    ensures result == 0;
}
proc gap implements Gap {
    [out,x,step] out[0,2] = (x[0,2]+step)-x[0,2];
    [] return 0;
}
EOF
sed 's/f32 //g' "$work/narrow.cl" > "$work/wide.cl"
for width in narrow wide; do
    native "$seed" build "$work/$width.cl" gap --strict -o "$work/$width"
done
expect '0 0.0 1.0' "$work/narrow" 16777216 -16777216 1 0 0
expect '0 1.0 1.0' "$work/wide" 16777216 -16777216 1 0 0
case "$(image "$work/narrow")" in
    *660f58c1*|*660f5cc1*) echo 'binary32 used packed doubles' >&2; exit 1 ;;
    *f30f58c1*f30f5cc1*) ;;
    *) echo 'missing scalar binary32 operations' >&2; exit 1 ;;
esac
case "$(image "$work/wide")" in
    *660f58c1*660f5cc1*) ;;
    *) echo 'missing paired binary64 operations' >&2; exit 1 ;;
esac
echo 'AMD64 packed dynamic slices, tails and sequential fallbacks passed'
