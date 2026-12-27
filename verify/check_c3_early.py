"""Certify S(t) < 0 from 1/64 to 1/8 for all six adjoint spaces of type C3.

Run python verify/check_c3_early.py. Optional arguments are case indices 0..5.
Uses only integer and rational arithmetic. The estimates below give a
coefficientwise upper polynomial in Bernstein coordinates. For the separate
transposed recurrence and ball check see audit_c3_early.py.
"""

from __future__ import annotations

from hashlib import sha256
from itertools import permutations, product
from math import isqrt
from sys import argv
from flint import fmpq as F, fmpz, fmpz_poly
from check_c3 import C3, cases

LIMIT = 36000


def require(ok, *note):
    if not ok:
        raise ArithmeticError(note)


ZERO = (0, 0, 0)
SHIFTS = {r: [s for s in product((-1, 0, 1), repeat=3) if s.count(0) == 3 - r] for r in (1, 2, 3)}
# E_r is the elementary symmetric polynomial in 2*cos(r_i). At
# (pi,a,a), a=pi/4, list constant and sqrt(2) parts of value and
# derivative with respect to a.
ELEMENTARY = {1: (-2, 2, 0, -2), 2: (2, -4, -4, 4), 3: (-4, 0, 8, 0)}


def multiply(value, elem):
    a, b, c, d = value
    e, f, g, h = elem
    return (
        a * e + 2 * b * f,
        a * f + b * e,
        c * e + 2 * d * f + a * g + 2 * b * h,
        c * f + d * e + a * h + b * g,
    )


def subtract(x, a, y):
    return x[0] - a * y[0], x[1] - a * y[1], x[2] - a * y[2], x[3] - a * y[3]


def shifts(mu, m, ell, r):
    """The r-coordinate coefficients for e_r(2 cos), with x twice the spectral point."""
    u, v, w = mu
    x = (2 * u + 2 * m + ell, 2 * v + m + ell, 2 * w + ell)
    if r == 1:
        for j, (xj, xk, xl) in enumerate(
            ((x[0], x[1], x[2]), (x[1], x[0], x[2]), (x[2], x[0], x[1]))
        ):
            for s in (-1, 1):
                if s < 0 and (mu[j] == (mu[j + 1] if j < 2 else 0)):
                    continue
                if s > 0 and j > 0 and mu[j] == mu[j - 1]:
                    continue
                z = xj * s
                num = (z + ell) * ((z + m) ** 2 - xk * xk) * ((z + m) ** 2 - xl * xl)
                den = z * (z * z - xk * xk) * (z * z - xl * xl)
                yield mu[:j] + (mu[j] + s,) + mu[j + 1 :], F(num, den)
        return
    for s in SHIFTS[r]:
        nu = (u + s[0], v + s[1], w + s[2])
        if not nu[0] >= nu[1] >= nu[2] >= 0:
            continue
        num = den = 1
        for i, sign in enumerate(s):
            if not sign:
                continue
            z = sign * x[i]
            num *= z + ell
            den *= z
            for j, b in enumerate(s):
                if not b:
                    num *= (z + m) ** 2 - x[j] ** 2
                    den *= z**2 - x[j] ** 2
                elif j > i:
                    t = z + b * x[j]
                    num *= (t + m) * (t + 2 + m)
                    den *= t * (t + 2)
        yield nu, F(num, den)


def cost(a, m, ell):
    x, y, z = a
    return x * (x + 2 * m + ell) + y * (y + m + ell) + z * (z + ell)


def pieri(target, vals, m, ell):
    """Raise the entire first block of equal parts. Lower terms are already known."""
    i, j, k = target
    r = 1 if i > j else (2 if j > k else 3)
    mu = (i - 1, j - int(r >= 2), k - int(r == 3))
    value = vals[mu]
    out = multiply(value, ELEMENTARY[r])
    lead = None
    total = moment = 0
    for nu, coeff in shifts(mu, m, ell, r):
        total += coeff
        if r == 3:
            moment += coeff * cost(nu, m, ell)
        if nu == target:
            lead = coeff
        else:
            out = subtract(out, coeff, vals[nu])
    require(lead and lead > 0, target)
    if r == 1:
        require(total == 6, mu)
    elif r == 2:
        out = subtract(out, 12 - total, value)
    else:
        # Here mu=(a,a,a). Only two one-step terms can occur.
        # At the origin E3 has value 8 and Laplacian -8*dim.
        a, b, c = mu
        re = 8 - total
        tax = 8 * (cost(mu, m, ell) + 3 + 3 * ell + 6 * m) - moment
        hi = (a + 1, b, c)
        lo = (a, b, c - 1)
        chi = cost(hi, m, ell)
        if a:
            clo = cost(lo, m, ell)
            down = (re * chi - tax) / (chi - clo)
            out = subtract(out, down, vals[lo])
            re -= down
        else:
            require(re * chi == tax, mu)
        out = subtract(out, re, vals[hi])
    return tuple(z / lead for z in out)


def cross(model, a, row):
    """Compare both values and common-angle derivatives with the cosine expansion."""

    # At a=pi/4, cosine and sine of each integer multiple are dyadic
    # linear combinations of 1 and sqrt(2). Use twice their values.
    def cs(k):
        return ((2, 0), (0, 1), (0, 0), (0, -1), (-2, 0), (0, -1), (0, 0), (0, 1))[k % 8]

    def trig(k):
        u, v = cs(k)
        s, t = cs(k - 2)
        return u, v, -k * s, -k * t

    def jet(nu):
        i, j, k = nu
        return [(-1) ** i * t for t in multiply(trig(j), trig(k))]

    b = model.data(a)
    result = (0, 0, 0, 0)
    for key, coeff in b.items():
        for p in permutations(key):
            result = subtract(result, -coeff, jet(p))
    div = 24 * model.dimension(a)
    require(tuple(d / div for d in result) == row, a, row, result, div)


def compute(m, ell, cut, validate):
    model = C3(m, ell)
    v = {ZERO: (F(1), F(0), F(0), F(0))}
    a = [F(0)] * (cut + 1)
    b = [F(0)] * (cut + 1)
    n = n2 = tests = 0
    for i in range(1, isqrt(cut) + 1):
        # All jumps change a coordinate by at most one, from a
        # parent whose first coordinate is i-1.
        v = {p: r for p, r in v.items() if p[0] >= i - 2}
        for j in range(i + 1):
            for k in range(j + 1):
                t = (i, j, k)
                c = cost(t, m, ell)
                if c > cut:
                    break
                p = v[t] = pieri(t, v, m, ell)
                n += 1
                if (i + j + k) % 2:
                    continue
                n2 += 1
                d = model.dimension(t)
                a[c] += d * p[2]
                b[c] += d * p[3]
                if c <= validate:
                    cross(model, t, p)
                    tests += 1
    model.data.cache_clear()
    model.down.cache_clear()
    model.cas.cache_clear()
    return a, b, n, n2, tests


def tail():
    """Exponential bound by alternating Taylor sums and a geometric series."""
    n = LIMIT
    top = F(8065, 8192)  # greater than exp(-1/64)
    low = F(1) - F(1, 8) + F(1, 128) - F(1, 3072)  # less than exp(-1/8)
    require(F(3585, 4096) < low < top < F(3585, 4096) * F(9, 8))
    require(top * (1 + F(1, n)) ** 53 < F(99, 100))
    require(n < 190**2)
    require(1600 * n**2 * 761**51 * top**n < F(1, 10**84))


def coefficient_bounds(a, b, bits):
    """Upper integers for 2^bits (3585/4096)^j (a[j]+sqrt(2)*b[j])."""
    unit = 1 << bits
    root = isqrt(2 * unit**2)
    lower = upper = unit
    whole = []
    for x, y in zip(a, b, strict=True):
        if not x and not y:
            whole.append(0)
        else:
            num = (int(x.p) * int(y.q) << bits) + int(y.p) * int(x.q) * (root + int(y > 0))
            den = int(x.q) * int(y.q)
            ceiling = -((-num) // den)
            factor = upper if ceiling >= 0 else lower
            whole.append(-((-factor * ceiling) >> bits))
        lower = (lower * 3585) >> 12
        upper = -((-upper * 3585) >> 12)
    return whole


def integer(a, b):
    """Two integer shifts by 1, with upward rounding between them."""
    bits, h = 8192, 512
    n = len(a) - 1
    require(n == LIMIT)
    whole = coefficient_bounds(a, b, bits)
    shift = fmpz_poly([1, 1])
    translated = fmpz_poly(whole)(shift)
    # v^j is replaced by x^j/8^j. Reverse the order for the second shift.
    upper = [-((-translated[j]) >> (bits + 3 * j - h)) for j in range(n, -1, -1)]
    del translated
    bern = fmpz_poly(upper)(shift)
    weight = fmpz(1) << h
    for j in range(n + 1):
        require(-bern[j] * 10**74 > weight, "Bernstein coefficient", n - j)
        weight = weight * (n - j) // (j + 1)
    return n + 1


def main():
    tail()
    for idx in list(map(int, argv[1:])) or range(len(cases)):
        m, ell, _, _, cap = cases[idx]
        a, b, n, ne, tests = compute(m, ell, LIMIT, cap)
        require(tests == [380, 432, 422, 430, 390, 489][idx])
        # For comparison only, serialize the exact polynomial in Q[sqrt(2)].
        checksum = sha256(
            "".join(f"{u},{v}\n" for u, v in zip(a, b, strict=True)).encode()
        ).hexdigest()
        print("Spectrum", m, ell, checksum, flush=True)
        count = integer(a, b)
        print(
            "C3",
            m,
            ell,
            "generated",
            n,
            "retained",
            ne,
            "compared",
            tests,
            "negative",
            count,
            flush=True,
        )


if __name__ == "__main__":
    main()
