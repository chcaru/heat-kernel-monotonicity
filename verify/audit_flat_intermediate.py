"""Independent checks for the intermediate type A calculations.

For 10 <= n <= 142 use a direct interval proof in z=exp(-s) with
no estimates for ratios of coset masses. For n=6 use coordinate
polynomial multiplication. Requires python-flint.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache

from flint import arb, arb_poly, ctx

ctx.prec = 192


def table(z):
    # C_L(r)*z^(-r) uses z^(i^2-i) for each summand i. All coefficients
    # are nonnegative. Retain -8 <= i <= 8, with a uniform bound on the
    # omitted part. The full sum per factor is less than 2.01.
    assert z >= 0 and z < arb("0.044")
    R = 8
    limit = arb("0.044")
    mass = 2+2*limit**2/(1-limit**2)
    missing = 2*limit**(R*(R+1))/(1-limit)
    err = arb(0, 139*missing*mass**138)
    assert err.abs_upper() < arb("1e-50")
    base = arb_poly([z**(j*j-j) for j in range(-R, R+1)])
    powers = arb_poly([1])
    result = {}
    for L in range(1, 140):
        powers *= base
        if L >= 7:
            result[L] = [powers[L*R+r]+err for r in range(L//2+1)]
    return result


def direct():
    @lru_cache(None)
    def rows(n, k):
        L = n-3
        start = F(4, 3)-(F(4, n) if k == 2 else 0)
        result = []
        for b in range(1-k*((1+4*L)//k), 3, k):
            if L+3*b == 0:
                continue
            r = min(b % L, (-b) % L)
            cost = F((L+3*b)**2, 3*n*L)+F(r*(L-r), L)
            assert cost >= start, (n, k, b)
            result.append((L+3*b, r, cost-start))
        return result

    # Normalize by the smallest power of z. Below b=-4L the exponent
    # D(b)-4/3 exceeds 26 and grows by at least 22/142 at each step.
    # H_L(b) <= (1+2z/(1-z))^139. The unscaled linear factor at -4L
    # is 11L, and the step increases its magnitude by 3.
    zmax = arb(1)/23
    assert (-arb.pi()).exp() < zmax
    q = zmax**(arb(22)/142)
    rem = zmax**26 * (1+2*zmax/(1-zmax))**139 * (
        11*139/(1-q)+3*q/(1-q)**2)
    assert rem < arb("1e-25")
    count = 0
    steps = 24
    bottom = table(arb(0))
    for i in range(steps):
        lo = zmax*i/steps
        hi = zmax*(i+1)/steps
        top = table(hi)

        @lru_cache(None)
        def factor(exponent, is_lower):
            if not exponent:
                return arb(1)
            if is_lower and i == 0:
                return arb(0)
            return (lo if is_lower else hi)**(arb(exponent.numerator)/exponent.denominator)

        for n in range(10, 143):
            L = n-3
            for k in range(2, n//2+1):
                if n % k:
                    continue
                total = arb(0)
                for y, r, exponent in rows(n, k):
                    coeff = (top if y < 0 else bottom)[L][r]
                    total += y*coeff*factor(exponent, y > 0)
                assert total > 12+rem, (i, n, k, total)
                count += 1
        bottom = top
    assert count == 438*steps
    print(f"Direct bounds on Gaussian products passed on {count} intervals for 438 pairs.")


def rank_five(k, dual):
    # All numerators are in sixths. Each h is a common fractional part
    # of the six coordinates, modulo the integers. Use polynomial products
    # carrying total coordinate sum, distance, phase and first moment.
    q = (3, 1, 0, 0, -1, -3) if k == 2 else (2, 2, -4, 0, 0, 0)
    v = q if k == 2 else (2, 2, 2, -2, -2, -2)
    end = (11 if dual else 5)*36
    count = 0
    coeffs = Counter()
    for h in range(0, 6, 6//k if dual else k):
        poly = {(0, 0, 0): (1, 0)}
        for a, b in zip(q, v):
            tmp = {}
            for z in range(h-24, 25, 6):
                x = z if dual else z-a
                for (weight, norm, angle), (c, f) in poly.items():
                    if norm+x*x >= end:
                        continue
                    key = weight+z, norm+x*x, (angle+z*a) % 36 if dual else 0
                    m, g = tmp.get(key, (0, 0))
                    tmp[key] = m+c, g+f+x*b*c
            poly = tmp
        for (weight, norm, angle), (c, f) in poly.items():
            if weight:
                continue
            if not dual:
                assert norm >= sum(a*a for a in q)
            assert not dual or not norm or norm >= 36
            count += c
            if dual:
                if angle % 18 == 0:
                    continue
                assert angle % 6 == 0
                f *= 1 if angle > 18 else -1
            coeffs[norm] += f
    assert count == {(2, 0): 368, (2, 1): 1703, (3, 0): 237, (3, 1): 2343}[k, dual]
    lo = min(r for r, c in coeffs.items() if c)
    t = arb.pi()**2*2/9 if dual else arb(9)/2
    scale = arb(3).sqrt()/72 if dual else arb(1)/36
    # Horner intervals with exponent mesh 1/36. The leading term is positive.
    for j in range(128):
        x = arb(2*j+1, 1)/256*(-t/36).exp()
        y = arb(0)
        for r in range(max(coeffs), lo-1, -1):
            y = y*x+coeffs[r]
        assert y*scale > arb("0.02")
    # Bound the theta mass at s=1/2 by dropping the final coordinate
    # and its Gaussian and bounding the five remaining sums by the
    # centered circle value (integral bound). The derivative factor
    # is at most sqrt(R). Normalize by the actual leading exponential.
    bound = (6//(6//k if dual else k))*(1+(2*arb.pi()).sqrt())**5
    tail = bound*(arb(end)/36).sqrt()*(arb(end)/72-(end-lo)*t/36).exp()
    assert tail < arb("0.01")
    print(f"A5, k={k}, {'dual' if dual else 'image'}: "
          f"{count} vectors from residue classes, 128 interval checks and tail.")


if __name__ == "__main__":
    direct()
    for kind in (2, 3):
        for side in (False, True):
            rank_five(kind, side)
