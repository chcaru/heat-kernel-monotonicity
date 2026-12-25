"""Checks for bridge-covariance.tex using python-flint 0.9.0.

The static examples are exact. For the interval, use diameter one,
generator Delta, and coordinates u in (0,1) with observable x=u-1/2.
"""

from collections import Counter
from functools import cache
from itertools import product
from flint import arb, arb_mat, ctx, fmpq as Q, fmpq_poly as Poly


def static_examples(counts):
    x = Poly([0, 1])

    def mass(density, a, b):
        H = density.integral()
        return H(b) - H(a)

    for m, cubic in product([1, 2, 4, 11], [Q(0), Q(1, 7), Q(1, 3)]):
        w = (1 - x * x)**m
        G = x - x**3 * cubic
        C = mass(w * x * G, -1, 1) / mass(w, -1, 1)
        # Modulus-preserving weights and asymmetric restrictions.
        for d, k, (a, b) in product(
            [Q(0), Q(1, 2), Q(-1)], [1, 3, 9],
            [(-1, 1), (Q(-1, 3), 1), (-1, Q(2, 7)), (Q(1, 5), Q(1, 2))],
        ):
            p = w * (1 + x * d)**k
            Z = mass(p, a, b)
            signed = p * (G - mass(p * G, a, b) / Z) / Z
            assert mass(signed, a, b) == 0
            value = mass(x * signed, a, b)
            assert 0 < value <= C
            assert (value == C) == (not d and a == -1 and b == 1)
            # Nonmonotone, piecewise linear 1-Lipschitz test.
            q = (a + 2 * b) / Q(3)
            value = mass((q - x) * signed, a, q) + mass((x - q) * signed, q, b)
            assert abs(value) < C
            counts["static rational inequalities"] += 2


def geometric(first, ratio):
    assert 0 < ratio < 1
    return first / (1 - ratio)


def mixed_checks(counts):
    pi = arb.pi()
    for num in [1, 2, 3, 4, 5, 8, 16, 24, 32, 48, 64, 96, 127, 180, 256]:
        t = arb(num) / 128
        a = pi**2 * t
        n = 96
        p = 2 * sum((-a * j**2).exp() for j in range(1, n + 1, 2))
        h = 2 * pi**2 * sum(j**2 * (-a * j**2).exp() for j in range(2, n + 1, 2))
        j = n + 1
        err = geometric(2 * pi**2 * j**2 * (-a * j**2).exp(),
                        (arb(j + 1) / j)**2 * (-a * (2 * j + 1)).exp())
        B = (h + arb(0, err)) / (p + arb(0, err))
        # Reflection series for the center value and mixed derivative.
        q = 1 / (4 * t)
        f = 1 + 2 * sum((-1)**j * (-q * j**2).exp() for j in range(1, n + 1))
        g = 1 + 2 * sum((1 - 2 * q * j**2) * (-q * j**2).exp()
                        for j in range(1, n + 1))
        j = n + 1
        err = geometric(2 * (1 + 2 * q * j**2) * (-q * j**2).exp(),
                        (arb(j + 1) / j)**2 * (-q * (2 * j + 1)).exp())
        R = (g + arb(0, err)) / (f + arb(0, err))
        assert 0 < R < 1 and 0 < 2 * t * B < 1
        assert (R - 2 * t * B).contains(0)
        counts["image versus spectral"] += 1


def stationary_checks(counts):
    # For j>=1, the variance term is <=256/(81*pi^4*j^6).
    pi = arb.pi()
    n = 1000
    M = 256 / (81 * pi**4)
    V, R = arb(0), arb(0)
    for j in range(1, n + 1):
        gap = 4 * j * j - 1
        v = 256 * j * j / (pi**4 * gap**4)
        V += v
        R += 2 * v / (pi**2 * gap)
    assert 0 < (arb(1) / 12 - 1 / (2 * pi**2)) - V < M / (5 * n**5)
    assert 0 < (15 - pi**2) / (24 * pi**4) - R < 2 * M / (21 * pi**2 * n**7)
    counts["stationary sums"] += 2


def bridge_checks(counts):
    # Insert a positive linear weight (1+d*x)/2 at the first observation.
    # This is a convex potential concentrated in time, allowed by a limit.
    n = 40
    m = range(1, n + 1)
    pi = arb.pi()

    def position(i, j):
        if (i + j) % 2 == 0:
            return arb(0)
        return 2 / pi**2 * (arb(1) / (i + j)**2 - arb(1) / (i - j)**2)

    def square(i, j):
        if i == j:
            return arb(1) / 12 - 1 / (2 * pi**2 * i**2)
        if (i + j) % 2 == 1:
            return arb(0)
        return 2 / pi**2 * (arb(1) / (i - j)**2 - arb(1) / (i + j)**2)

    I = arb_mat([[int(i == j) for j in m] for i in m])
    X = arb_mat([[position(i, j) for j in m] for i in m])
    XX = arb_mat([[square(i, j) for j in m] for i in m])

    @cache
    def heat(q):
        a = pi**2 * arb(q)
        return [(-a * i**2).exp() for i in m]

    @cache
    def column(q, y):
        return arb_mat([[(arb(y) * i).sin_pi() * v * arb(2).sqrt()]
                        for i, v in zip(m, heat(q))])

    def cov(x, y, d, lengths):
        a, b, c = lengths
        left = column(a, x).transpose()
        right = column(c, y)
        middle = heat(b)
        # Uniform error of a single kernel projection for each segment.
        g = pi**2 * arb(min(lengths))
        j = n + 1
        e = geometric(2 * (-g * j**2).exp(), (-g * (2 * j + 1)).exp())
        assert e < 1
        err = 3 * e * (2 * n + 1)**2   # telescoping, volume one
        assert abs(d) <= 1

        def moment(f, h):
            u = left * f
            v = h * right
            return sum(u[0, i] * p * v[i, 0] for i, p in enumerate(middle)) + arb(0, err)

        P = (I + X * d) * arb("1/2")
        A = (X + XX * d) * arb("1/2")
        Z = moment(P, I)
        assert Z > 0
        return moment(A, X) / Z - moment(A, I) * moment(P, X) / Z**2

    half = Q(1, 2)
    for l in [(1, 1, 1), (1, 2, 3), (3, 2, 1), (2, 3, 5),
              (4, 9, 8), (7, 8, 16), (12, 14, 13), (24, 28, 32)]:
        lengths = tuple(Q(j, 48) for j in l)
        C = cov(half, half, 0, lengths)
        assert C > 0
        for x, y, d in product([Q(1, 3), Q(1, 17), half],
                               [Q(1, 3), Q(7, 8), Q(32, 33), half], [-1, 0, 1]):
            if x == y == half and d == 0:
                continue
            actual = cov(x, y, d, lengths)
            assert 0 < actual < C
            counts["interval bridge inequalities"] += 1


def main():
    ctx.prec = 480
    counts = Counter()
    static_examples(counts)
    mixed_checks(counts)
    stationary_checks(counts)
    bridge_checks(counts)
    print(dict(counts))
    print("PASS")


if __name__ == "__main__":
    main()
