"""Numerical spectral cross-check of the short-time cancellation in B3.

Uses the SO(8) dimension formula and the triangular action in Section 2,
independently of the transport and cut-locus expansions. Truncation and
roundoff are not bounded. These values are diagnostics, not certificates.
Run from the repository root with mpmath.
"""
from decimal import Decimal, getcontext
from collections import Counter
from itertools import permutations, product
from math import prod

from mpmath import mp


def cas(a):
    # Four times the value c_lambda, using doubled coordinate weights.
    return sum(x*(x+6-2*i) for i, x in enumerate(a))


def dimension(a):
    def vandermonde(b):
        return prod(b[i]**2-b[j]**2 for i in range(4) for j in range(i+1, 4))
    top = tuple(x+3-i for i, x in enumerate(a + (0,)))
    return vandermonde(top) // vandermonde((3, 2, 1, 0))


def lower(a):
    # Use orbit averages, so summing both endpoints of a reflection
    # string contributes half the interior coefficient per endpoint.
    weights = Counter()
    for root in product((-1, 0, 1), repeat=3):
        length = sum(x*x for x in root)
        if length not in (1, 2) or root < (0, 0, 0):
            continue
        m = 3 - length
        v = sum(x*y for x, y in zip(a, root))
        assert v >= 0
        for h in range(1, v // length):
            b = tuple(sorted((abs(x-2*h*y) for x, y in zip(a, root)), reverse=True))
            weights[b] += m*v
    return weights


def at_foot(a):
    # Value and u-derivative in units of pi*sqrt(3) at u=1/3.
    co = (2, 1, -1, -2, -1, 1)
    si = (0, 1, 1, 0, -1, -1)
    value = slope = 0
    for x, y, z in permutations(a):
        i, j, k = (2*x) % 6, y % 6, z % 6
        value += co[i]*co[j]*co[k]
        slope += (x*si[i]*co[j]*co[k] - y*co[i]*si[j]*co[k]
                  - z*co[i]*co[j]*si[k])
    return value, slope  # both multiplied by 48


def levels(bound):
    indices = sorted((cas((x, y, z)), (x, y, z))
                     for x in range(int(bound**0.5)+1)
                     for y in range(x % 2, x+1, 2)
                     for z in range(x % 2, y+1, 2) if cas((x, y, z)) <= bound)
    number = {a: i for i, (_, a) in enumerate(indices)}
    edges = [[(number[b], c) for b, c in lower(a).items()] for _, a in indices]
    data = [at_foot(a) for _, a in indices]
    for i, (lam, a) in enumerate(indices):
        coeff = [0] * (i+1)
        coeff[i] = Decimal(1)
        value = slope = norm = 0
        for j in range(i, -1, -1):
            if not coeff[j]:
                continue
            f = coeff[j] if i == j else coeff[j] / (lam-indices[j][0])
            norm += f
            value += f * data[j][0]
            slope += f * data[j][1]
            for k, w in edges[j]:
                coeff[k] += f*w
        mult = dimension(a) / (48*norm)
        yield lam, mp.mpf(str(mult*value)), mp.mpf(str(mult*slope))


def diagnostic():
    mp.dps = getcontext().prec = 78
    expected = mp.mpf(405)/4 - 27*mp.sqrt(3)*mp.pi/4 - 6*mp.pi**2
    print("Predicted coefficient", mp.nstr(expected, 14))
    spec = list(levels(4450))
    print(len(spec), "dominant weights")
    samples = []
    for d in (200, 225, 250, 275, 300, 325, 350, 375, 400):
        t = mp.one/d
        estimates = []
        for bound in (4200, 4450):
            value = slope = 0
            for lam, a, b in spec:
                if lam > bound:
                    break
                weight = mp.exp(-mp.pi**2*lam*t)
                value += a*weight
                slope += b*weight
            estimates.append(mp.pi*mp.sqrt(3)*slope/(t*value))
        print(f"1/{d}:  ", *(mp.nstr(v, 14) for v in estimates))
        samples.append((t, estimates[-1]))
    for n in (3, 4, 5, 6, 7):
        # Interpolation in t, evaluated at zero. Purely exploratory.
        last = samples[-n:]
        limit = mp.fsum(y*mp.fprod(z/(z-x) for z, _ in last if z != x)
                        for x, y in last)
        print("Extrapolation from", n, "points:", mp.nstr(limit, 12))


if __name__ == "__main__":
    diagnostic()
