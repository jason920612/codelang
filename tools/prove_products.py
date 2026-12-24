"""Integer certificates for the one-sided bounds used by multiplication.

The caller supplies exact affine operands over the same axes, enclosing
intervals and a checked overflow guard for any end lacking a certificate.
The graph audit must bind the implementation to these premises.
Only mathematical integers occur here, including in the corner products.
"""
from itertools import combinations_with_replacement, product

from prove_runtime import (MAX, MIN, ONE, ID, LAST, OFF, LEN, POS, START,
                           Linear, entails, require)

LIMIT = 6_074_000_999
PEAK = 9_223_372_033_963_249_500
ZERO = ONE.times(0)


def _mul(a, b):
    """Expand two affine forms in the basis 1, x_i, x_i*x_j (i <= j)."""
    require(len(a) == len(b) == len(ONE), "product certificate dimensions")
    return Linear(a[i]*b[j] if i == j else a[i]*b[j] + a[j]*b[i]
                  for i, j in combinations_with_replacement(range(len(ONE)), 2))


def _span():
    # With opposite coefficients for a sum or equal ones for a difference,
    # the entire variable part cancels, even for normalized fractional axes.
    a, b, variation = ID, LAST, OFF
    bound = ONE.times(1 << 54)
    box = (a - bound, ZERO - bound - a, b - bound, ZERO - bound - b)
    for side in (-1, 1):
        k = a + b.times(side)
        require((a + variation) + (b - variation.times(side)).times(side) == k,
                "fixed affine sum or difference")
        entails(box, (k - bound.times(2), ZERO - k - bound.times(2)), "product span")
    require(1 << 55 <= MAX, "signed span and absolute value")


def _extrema():
    # k = a + side*b. For either sign of k, m = |k| = 2q+r, q >= 0.
    # Both divisions in ProductPeak are therefore ordinary floors.
    q, a = ID, LAST
    for parity in (0, 1):
        r = ONE.times(parity)
        m, up = q.times(2) + r, q + r
        require(m + ONE == up.times(2) + (ONE - r) and
                m + ONE + ONE == (q + ONE).times(2) + r, "upper half rounding")
        entails((ZERO - q,), (ZERO - up, up - m), "nonnegative halves")
        entails((ZERO - q, m - ONE.times(LIMIT)),
                (m + ONE - ONE.times(MAX),), "peak operands")
        peak = _mul(q, up)
        # F(m+1)-F(m) = ceil(m/2) >= 0 for every m, including beyond
        # the machine cutoff. Checking its two neighbors thus suffices.
        require(_mul(up, q + ONE) - peak == _mul(up, ONE), "peak monotonicity")
        for sign, side in product((-1, 1), repeat=2):
            k = m.times(sign)
            require(_mul(k, k) == peak.times(4) + _mul(r, ONE), "floor(k^2/4)")
            # Eliminate b exactly. F - side*a*b = x*(x-r). There is
            # no integer between x <= 0 and x >= 1.
            b, x = (k - a).times(side), a.times(sign) - q
            require(a + b.times(side) == k and peak - _mul(a, b).times(side) == _mul(x, x-r),
                    "product extremum identity")
            entails((x,), (x-r,), "both residual factors nonpositive")
            entails((ONE-x,), (r-x,), "both residual factors nonnegative")
            # These are global extrema for the fixed relation. A smaller
            # operand rectangle need not contain the attaining pair.
            for left, right in ((q, up), (up, q)):
                u, v = left.times(sign), right.times(sign*side)
                require(u + v.times(side) == k and _mul(u, v) == peak.times(side),
                        "attainment of product extremum")

    at = (LIMIT // 2) * ((LIMIT + 1) // 2)
    following = ((LIMIT + 1) // 2) * ((LIMIT + 2) // 2)
    require(0 <= at == PEAK <= MAX and following > -MIN and LIMIT + 1 <= 1 << 55,
            "largest span with a representable positive or negative extremum")


def _corners():
    # For each direction choose x at the end selected by side*b, then
    # y at the end selected by side*x. The two signs include ties.
    a, b, al, ah, bl, bh = ID, LAST, OFF, LEN, POS, START
    box = (al-a, a-ah, bl-b, b-bh)
    for side, dx, dy in product((-1, 1), repeat=3):
        x = ah if dx > 0 else al
        y = bh if dy > 0 else bl
        u, v = (x-a).times(dx), b.times(side*dx)
        w, z = (y-b).times(dy), x.times(side*dy)
        # Each sign choice makes a nonnegative factor, even when the
        # selected corner need not be attained by the actual operands.
        branch = (b.times(-side*dx), x.times(-side*dy))
        entails((*box, *branch), (ZERO-u, ZERO-v, ZERO-w, ZERO-z), "corner factors")
        require((_mul(x, y) - _mul(a, b)).times(side) == _mul(u, v) + _mul(w, z),
                "four-corner product enclosure")


def _partial():
    # Let q, r be the magnitudes of the checked quotient and remainder.
    # Truncation gives |x| = q*|d| + r and r >= 0. Use mathematical
    # magnitudes only here, so MIN needs no machine negation.
    q, r, d, m = ID, LAST, OFF, LEN
    for divisor_sign, dividend_sign in product((-1, 1), repeat=2):
        absolute_d, absolute_m = d.times(divisor_sign), m.times(divisor_sign)
        same_side = (ONE-absolute_d, ZERO-absolute_m, absolute_m-absolute_d)
        gap = absolute_d-absolute_m
        entails((*same_side, ZERO-q, ZERO-r, r+ONE-absolute_d),
                (ZERO-q, ZERO-r, ZERO-gap, ZERO-absolute_m), "partial product factors")
        quotient = q.times(divisor_sign*dividend_sign)
        x = _mul(quotient, d) + _mul(r.times(dividend_sign), ONE)
        value = _mul(quotient, m)
        # Both oriented distances, from zero and from x, are sums
        # of products of the nonnegative factors established above.
        require(value.times(dividend_sign) == _mul(q, absolute_m) and
                (x-value).times(dividend_sign) == _mul(q, gap) + _mul(r, ONE),
                "partial multiple lies between zero and the dividend")


def _clip():
    # Orient each end as an upper bound: p = side*a*b, c its dominating
    # corner, h the maximum of all four oriented, clipped corners.
    p, c, h, peak = ID, LAST, OFF, LEN
    for side in (-1, 1):
        low, high = sorted((side*MIN, side*MAX))
        lo, hi = ONE.times(low), ONE.times(high)
        entails((p-c, lo-c, c-hi, c-h), (p-h,), "ordinary corner")
        entails((p-c, c+ONE-lo, lo-h), (p-h,), "opposite overflow corner")
        # Only an applicable, nonnegative peak supplies p <= hi. On the
        # other end, or with sentinel -1, productEnd needs its old proof
        # of p <= hi or must reject. A bound on -p cannot replace it.
        valid = (p-peak, ZERO-peak, peak-ONE.times(PEAK))
        for proof in (valid, (p-hi,)):
            entails((p-c, hi+ONE-c, hi-h, *proof), (p-h, p-hi), "overflow direction")
        # min(h,peak) is max(lower,-peak) in the original lower direction.
        for end, order in ((h, h-peak), (peak, peak-h)):
            entails((*valid, p-h, lo-h, h-hi, order), (p-end, lo-end, end-hi, end-h, end-peak),
                    "one-sided product intersection")
        a = 1 << 32
        b = -side*a
        require(a + side*b == 0 and side*a*b < low, "opposite end needs an independent proof")


def prove_products():
    require((MIN, MAX) == (-(1 << 63), (1 << 63) - 1), "signed product width")
    _span()
    _extrema()
    _corners()
    _partial()
    _clip()


if __name__ == "__main__":
    prove_products()
