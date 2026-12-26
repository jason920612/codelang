"""Integer certificates for addition, subtraction and multiplication.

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


def _name_match():
    # SameName encodes equality as a zero square for WriteTarget.
    # The branches below use mathematical integers, not machine products.
    name, candidate = ID, LAST
    limit = ONE.times(65535)
    bound = (ONE-name, name-limit, ZERO-candidate, candidate-limit)
    delta = name-candidate
    entails(bound, (delta-limit, ZERO-delta-limit+ONE), "name difference")
    require(65535**2 <= MAX, "name square width")
    for side in (-1, 1):
        # For different IDs one of the two signed distances is at least 1.
        # Both factors of each difference of squares are then nonnegative.
        t = delta.times(side)
        entails((*bound, ONE-t), (ONE-t, ZERO-t-ONE, t-limit, ZERO-limit-t), "nonzero name distance")
        require(_mul(delta, delta) - _mul(ONE, ONE) == _mul(t-ONE, t+ONE)
                and _mul(limit, limit) - _mul(delta, delta) == _mul(limit-t, limit+t),
                "name square in 1..65535^2")
    require(_mul(name-name, name-name) == _mul(ZERO, ZERO), "equal names have zero square")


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


def _offset_guards():
    # SumShape only uses equality with zero for the nonnegative first
    # row. The smallest positive row must still rule out an empty offset.
    for mode, left, right in product((-1, 0, 1), (0, 1), (0, 1)):
        shift = mode*mode
        require((shift == 0) == (mode == 0) and 1 + shift > 0 and 32767 + shift <= MAX,
                "missing offset exactly at zero row and zero mode")
        require(((mode+1)*right > 0) == (mode >= 0 and right == 1)
                and (1-left)*(1-right) == int(left == right == 0), "opaque interval selection")
    for k, side in product((-1, 0, 1), repeat=2):
        require((k*k + side*side == 2) == (k != 0 and side != 0), "signed endpoint factors")

    # Signed arithmetic over mathematical integers. Match the four
    # selections of HasBound/OffsetRow without negating MIN at runtime.
    a, b, n = ID, LAST, OFF
    # k, rule, matched comparison left/right, direction
    cases = ((1, 2, a, n-b, 1), (1, 3, b, n-a, 1),
             (-1, 2, a, n+b, 1), (-1, 1, a, b+n, 1), (-1, -1, b, a-n, -1))
    for k, rule, x, term, direction in cases:
        result = a+b.times(k)
        require((x-term).times(direction) == result-n, "affine offset rule " + str(rule))
        for side, strict in product((-1, 1), (0, 1)):
            # Orient <=, >=, < and > as an upper bound. Equality uses
            # both weak directions. A strict step is at least one.
            step = ONE.times(strict)
            premise = (x-term).times(side*direction)+step
            entails((premise,), ((result-n).times(side)+step,), "transfer offset comparison")

    # When k is negative use the other endpoint of b. Check both
    # corners, including the sign of any unrepresentable result.
    x, y, a, b = ID, LAST, OFF, LEN
    low, high = ONE.times(MIN), ONE.times(MAX)
    box = (low-x, x-high, low-y, y-high)
    for side, k in product((-1, 1), repeat=2):
        corner = x+y.times(k)
        target = a+b.times(k)
        extrema = ((a-x).times(side), (b-y).times(side*k))
        entails(extrema, ((target-corner).times(side),), "monotone signed endpoints")
        limit = high if side == 1 else low
        overflow = (limit-corner).times(side)+ONE
        # Subtracting MIN can overflow even for x == 0. All downward
        # overflows require x < 0, including subtraction of MAX.
        sign_x = ZERO-x if side > 0 else x+ONE
        entails((*box, overflow), (ONE-y.times(side*k), sign_x), "signed overflow direction")
        # An endpoint beyond the limit may be clipped only with
        # evidence for this same side of every feasible result.
        bound = POS
        entails(((target-bound).times(side), (bound-limit).times(side)),
                ((target-limit).times(side),), "independent sum bound")


def _inverse_bounds():
    # total=a+k*b. The peer is the other operand. For each operand,
    # solve symbolically, then prove both oriented corners enclose it.
    a, b, tlo, thi, plo, phi = ID, LAST, OFF, LEN, POS, START
    low, high = ONE.times(MIN), ONE.times(MAX)
    for k in (-1, 1):
        total = a + b.times(k)
        for value, peer, mode in ((a, b, int(k < 0)), (b, a, -int(k < 0))):
            # mode 0: t-p, 1: t+p, -1: p-t. The signs determine which
            # endpoint of each interval is needed. No machine negation.
            ts, ps = (-1 if mode < 0 else 1), (-1 if mode == 0 else 1)
            require(total.times(ts) + peer.times(ps) == value, "inverse sum identity")
            box = (tlo-total, total-thi, plo-peer, peer-phi, low-value, value-high)
            for side in (-1, 1):
                t = thi if side*ts > 0 else tlo
                p = phi if side*ps > 0 else plo
                end = t.times(ts) + p.times(ps)
                encloses = lambda limit: ((value-limit).times(side),)
                entails(box, encloses(end), "inverse arithmetic corner")
                # The value is itself an i64. When clipping the corner
                # at either extreme, the resulting bound still holds.
                entails((*box, end-low), encloses(low), "inverse below MIN")
                entails((*box, high-end), encloses(high), "inverse above MAX")


def _quotient_guard():
    # Orient each result as an upper bound. D is the divisor magnitude,
    # Q and R the quotient and remainder magnitudes. When the comparison
    # is strict there is an integral gap of at least one whole divisor.
    q, r, d, gap = ID, LAST, OFF, LEN
    for side, ds, ns, strict in product((-1, 1), (-1, 1), (-1, 1), (0, 1)):
        step = ONE.times(strict)
        box = (ONE-d, ZERO-q, ZERO-r, r+ONE-d, step-gap)
        divisor = d.times(ds)
        quotient = q.times(ds*ns)
        numerator = _mul(quotient, divisor) + _mul(r.times(ns), ONE)
        x = quotient - gap.times(ds*side)
        value = _mul(x, divisor).times(side)
        require(numerator.times(ns) == _mul(q, d) + _mul(r, ONE),
                "truncated quotient decomposition")
        # For a non-strict guard, orient the whole-multiple bound as
        # min(0,side*n+radius) when the numerator points away from it.
        # radius uses the farther endpoint, hence it dominates r.
        aligned = side == ns
        oriented = numerator.times(side)
        radius = POS
        box = (*box, d-ONE-radius)
        entails(box, (ZERO-q, ZERO-r, ONE-d, ZERO-d, step-gap, r-radius, r+ONE-d),
                "nonnegative quotient gap factors")
        if aligned:
            require(oriented-value-_mul(step, ONE) ==
                    _mul(r, ONE) + _mul(gap-step, d) + _mul(step, d-ONE),
                    "quotient gap in numerator direction")
        elif strict:
            require(oriented-value-_mul(ONE, ONE) ==
                    _mul(d-ONE-r, ONE) + _mul(gap-ONE, d),
                    "strict gap exceeds the entire remainder")
        else:
            require(_mul(ZERO, ONE)-value == _mul(q, d) + _mul(gap, d) and
                    oriented+_mul(radius, ONE)-value == _mul(radius-r, ONE) + _mul(gap, d),
                    "whole multiple respects zero and the remainder bound")

    # A nonzero divisor lies within the indicated endpoints. Its
    # magnitude minus one fits even when the divisor is MIN.
    left, right, divisor = ID, LAST, OFF
    box = (ONE.times(MIN)-left, left-divisor, divisor-right, right-ONE.times(MAX))
    for sign, premise, radius in [(1, ONE-left, right-ONE), (-1, right+ONE, ZERO-(left+ONE))]:
        entails((*box, premise), (divisor.times(sign)-ONE-radius, ZERO-radius, radius-ONE.times(MAX)),
                "far divisor endpoint bounds the remainder")
    # Clamping a strict extreme to the extreme itself only weakens it.
    # Intersect the new bound with the previous one even if it is negative.
    p, old, fresh = ID, LAST, OFF
    entails((p+ONE-fresh,), (p-fresh,), "strict extreme")
    for end, order in ((old, old-fresh), (fresh, fresh-old)):
        entails((p-old, p-fresh, order), (p-end, end-old, end-fresh), "quotient intersection")

    # The affine caller uses cap = floor(M/abs(scale)) once per row.
    # For either sign the two thresholds are -cap and cap. If
    # abs(value) <= cap, M-abs(value*scale) has two nonnegative terms.
    cap, rem, mag, value = ID, LAST, OFF, LEN
    box = (ONE-mag, ZERO-rem, rem+ONE-mag, ZERO-value, value-cap)
    total = _mul(cap, mag) + _mul(rem, ONE)
    require(total-_mul(value, mag) == _mul(cap-value, mag)+_mul(rem, ONE),
            "scaled coefficient magnitude")
    entails(box, (ZERO-mag, ZERO-rem, value-cap), "scaled coefficient factors")
    require(0 < (1 << 54) <= MAX, "coefficient range fits signed arithmetic")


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
        # other end, or with sentinel -1, productEnd needs a separate
        # proof of p <= hi. A bound on -p cannot replace it.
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
    _name_match()
    _span()
    _extrema()
    _corners()
    _partial()
    _offset_guards()
    _inverse_bounds()
    _quotient_guard()
    _clip()


if __name__ == "__main__":
    prove_products()
