"""Independent Mellin check for the SU(4) ray.

Use confluent alternants with a differentiated quotient. Integrate on
dyadic intervals by Taylor series with a Cauchy remainder instead of
incomplete gamma functions. No data from the Jacobi-Trudi check are read.
"""

from collections import defaultdict
from itertools import combinations
from math import comb, prod

from flint import acb, arb, arb_poly, ctx

BINS = (-24974255267, 3854339169750, 5912797531299, 999988695994)
DEN = 10**12
CUT = 69
DEPTH = 180
PANELS = 10


def heat(s):
    # For triple coincidence replace the velocities by their average
    # on the coincident block. Conjugation invariance preserves the derivative.
    if s == 1:
        params = ((5, -1, 0), (5, -1, 1), (5, -1, 2), (1, 3, 0))
    else:
        params = ((5, 15, 0), (5, 15, 1), (1, 3, 0), (-11, -33, 0))

    # The columns are exponential functions and their derivatives in the turn.
    # Drop the common (2 pi i)^r in order r.
    def col(z, v, r):
        y = s * z / 8
        vals = []
        for j in range(CUT + 3):
            f = acb((y * j).cos_pi(), (y * j).sin_pi()) * j**r
            vals.append((f, f * acb(0, arb.pi() * j * v / 24)))
        return vals

    cols = [col(*a) for a in params]

    def minor(i):
        A, B = cols[i : i + 2]
        tab = {}
        for b, a in combinations(range(CUT + 3), 2):
            x, dx = A[a]
            y, dy = B[b]
            z, dz = B[a]
            w, dw = A[b]
            tab[a, b] = x * y - z * w, dx * y + x * dy - dz * w - z * dw
        return tab

    left, right = minor(0), minor(2)
    slots = [
        (i, j, *[k for k in range(4) if k != i and k != j], (-1) ** (i + j - 1))
        for i, j in combinations(range(4), 2)
    ]

    def det(t):
        a, b = acb(0), acb(0)
        for i, j, k, q, sign in slots:
            x, dx = left[t[i], t[j]]
            y, dy = right[t[k], t[q]]
            a += sign * x * y
            b += sign * (dx * y + x * dy)
        return a, b

    D, dD = det((3, 2, 1, 0))
    assert not D.contains(0)
    value, slope = defaultdict(acb), defaultdict(acb)
    count = 0
    for x, y, z in combinations(range(1, CUT + 3), 3):
        t = (z, y, x, 0)
        diffs = [v - u for u, v in combinations(t[::-1], 2)]
        p = sum(q * q for q in diffs) - 20
        if p == 0:
            continue
        d = prod(diffs) // 12
        a, b = det(t)
        u = d * a / D
        value[p] += u
        slope[p] += (d * b - dD * u) / D
        count += 1
    assert count + 1 == comb(CUT + 2, 3)
    assert all(v.imag.contains(0) for table in (value, slope) for v in table.values())
    assert min(slope) == 15
    print(count, "nonconstant alternants at", s.str(14), flush=True)
    return [{p: v.real for p, v in table.items()} for table in (value, slope)]


def errors(a):
    # Uniform Gaussian estimate proved in the paper, with a different cutoff.
    q = arb("6.4") / a
    assert 10**19 * a ** (-arb(27) / 2) * (-q).exp() / (q - arb(27) / 2) < arb("1e-23")

    def term(m, t):
        c = arb(m) * (m + 6) / 2
        den = c - 6 / t
        assert den > 0
        return (m + 1) ** 14 * (13 * m) * (t ** (-2)).max(t**6) * (-c * t).exp() / den

    for m, t in [(CUT, a), (1, a * 2**PANELS)]:
        # Decreasing successive ratios, bounding t^(beta-1) for -1<=beta<=7.
        ratio = (
            (arb(m + 2) / (m + 1)) ** 14 * (m + 1) / m * (-(2 * m + 7) * t / 2).exp()
        )
        assert ratio < arb(1) / 2 and 2 * term(m, t) < arb("1e-23")


def integrate(data, betas, start):
    # On each panel take t=c*(1+x/3), -1<=x<=1. On |x|=2,
    # |(1+x/3)^(beta-1)|<=max(3^2,(5/3)^6)<22.
    # Each heat factor is bounded by exp(-c*p/12).
    M = DEPTH
    poly = []
    for b in betas:
        f = [arb(1)]
        for j in range(1, M):
            f.append(f[-1] * (b - j) / (3 * j))
        poly.append(arb_poly(f))
    out = [arb(0)] * len(betas)
    err = arb(0)
    for i in range(PANELS):
        c = 3 * start * 2**i / 2
        bound = arb(0)
        H = [arb(0)] * M
        for p, w in data.items():
            z = -c * p / 12
            bound += abs(w) * z.exp()
            u = w * (3 * z).exp()
            for j in range(M):
                H[j] += u
                u = u * z / (j + 1)
        scale = (1 / c).max(c**7)
        # Integrate the tail and include dt/t at x=0.
        err += scale * 22 * bound * 2 / 2**M * 2 / 3
        for j, b in enumerate(betas):
            v = poly[j] * arb_poly(H)
            out[j] += 2 * c**b / 3 * sum(v[k] / (k + 1) for k in range(0, M, 2))
    assert err < arb("1e-23")
    return out


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    ctx.prec = 232
    a = arb(1) / 21
    errors(a)
    A, B = heat(arb(1))
    C, D = heat(arb(143) / 144)
    for j, f in enumerate((B, {p: A[p] - C[p] for p in A}, D, None)):
        x = [arb(BINS[j] + i) / DEN for i in (0, 1)]
        if j == 3:
            v = [integrate(heat(h)[1], [arb(0)], a)[0] for h in x]
        else:
            assert -1 < x[0] and x[1] < 7
            v = integrate(f, x, a)
        for i, sgn in enumerate((-1, 1)):
            assert v[i] * sgn > arb("5e-18") + 4 * arb("1e-23")
            print("Test", j + 1, BINS[j] + i, v[i].str(14), flush=True)
    print("Alternants and dyadic integration passed all eight sign tests.")


if __name__ == "__main__":
    main()
