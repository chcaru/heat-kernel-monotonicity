"""Check the covariance and transport identities in winding-flow.tex.

Python 3.12, python-flint 0.9.0. The finite identities use fractions.
The infinite product and the group heat values use separate Arb bounds.
Run from the repository root with python verify/check_winding_flow.py.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import prod

from flint import arb, arb_mat, arb_poly, ctx

from edge_fourier import coefficient, tables


def weights(z):
    return [Q(1, 2) + sum(x / (x - y) for y in z if x != y) for x in z]


def rate(x, y):
    return x * y / (x - y) ** 2


def rational(z, beta, counts):
    """Use z=exp X and beta=exp Y. No transcendental evaluations."""
    n = len(z)
    labels = range(n)
    pairs = list(combinations(labels, 2))
    g = weights(z)
    f = weights(beta)
    p = [[u / (u + x) for x in z] for u in beta]
    for i, u in enumerate(beta):
        for a, x in enumerate(z):
            q = p[i][a]
            yp = sum(p[i]) - f[i]
            xp = g[a] - sum(1 - row[a] for row in p)
            left = sum(rate(u, v) * (p[k][a] - q) for k, v in enumerate(beta) if k != i)
            right = sum(rate(x, y) * (p[i][b] - q) for b, y in enumerate(z) if b != a)
            assert left - right == (yp - xp) * q * (1 - q)
            counts["matrix entries"] += 1

    for k in range(1, n):
        states = {a: 1 / prod(z[i] for i in a) for a in combinations(labels, k)}
        norm = sum(states.values())
        rho = [sum(v for a, v in states.items() if i in a) / norm for i in labels]

        def cov(i, j):
            return (
                sum(v for a, v in states.items() if i in a and j in a) / norm
                - rho[i] * rho[j]
            )

        assert sum(g[i] * rho[i] for i in labels) == Q(k * k, 2)
        var = (
            sum(
                v * (sum(g[i] for i in a) - Q(k * k, 2)) ** 2 for a, v in states.items()
            )
            / norm
        )
        force = Q(0)
        for i, j in pairs:
            assert cov(i, j) < 0
            x, y = z[i], z[j]
            force += rate(x, y) * (x + y) / (y - x) * (rho[i] - rho[j])
        assert force == var
        for i in labels:
            assert (
                sum(
                    cov(i, j) * (g[i] - g[j]) - rate(z[i], z[j]) * (rho[i] - rho[j])
                    for j in labels
                    if j != i
                )
                == 0
            )
            counts["conditioning rows"] += 1
        for row in p:
            odds = [u / (1 - u) for u in row]
            below = sum(
                (sum(row) - size)
                * sum(prod(odds[i] for i in a) for a in combinations(labels, size))
                for size in range(k + 1)
            )
            mass = sum(prod(odds[i] for i in a) for a in states)
            assert below / mass == sum(row[i] * (1 - rho[i]) for i in labels)
            counts["call values"] += 1
        call = [sum(row[i] * (1 - rho[i]) for i in labels) for row in p]
        put = [sum((1 - row[i]) * rho[i] for i in labels) for row in p]
        mat = {(a, b): -cov(a, b) for a, b in pairs}
        for i, x in enumerate(beta):
            total = Q(0)
            for h, y in enumerate(beta):
                entry = sum(
                    mat[a, b] * (p[i][a] - p[i][b]) * (p[h][a] - p[h][b])
                    for a, b in pairs
                )
                assert entry > 0
                if i != h:
                    assert (y - x) * entry == (
                        x * call[h] * put[i] - y * call[i] * put[h]
                    )
                    total += entry
                else:
                    dc = sum(p[i][a] * (1 - p[i][a]) * (1 - rho[a]) for a in labels)
                    dr = -sum(p[i][a] * (1 - p[i][a]) * rho[a] for a in labels)
                    assert entry == dc * put[i] - call[i] * (put[i] + dr)
                counts["divided differences"] += 1
            plus = [2 * g[a] + sum(row[a] for row in p) for a in labels]
            deficit = sum(
                mat[a, b] * (p[i][a] - p[i][b]) * (plus[b] - plus[a]) for a, b in pairs
            )
            assert deficit == call[i] * put[i] - total
            counts["closed equations"] += 1
        counts["variances"] += 1


def wronskian(n, T, D, X, second=False):
    """Direct Gaussian Wronskian at -exp(X), without Fourier inversion.

    Strip the common exp((X-2 T u)h - T h^2) from turn jets at u.
    This is unit triangular for each repeated block. The row shifts
    used below are column shifts in this transposed representation.
    """
    assert abs(X) <= 3 * T and 0 <= D <= 1
    r = 21
    # On |h|=1, for |ell|>=r, dominate each jet by the bound for
    # that circle and sum both geometric tails. Order <= n+1.
    first = (r + 2) ** (n + 1) * (-T * (r**2 - 7 * r - 4)).exp()
    ratio = 2 ** (n + 1) * (-T * (2 * r - 6)).exp()
    assert ratio < 1
    tail = arb(0, (2 * first / (1 - ratio)).upper())
    cols = n + 1 + int(second)
    rows = []
    for u, size in [(0, n)] if D == 0 else [(0, n - 1), (D, 1)]:
        block = [[tail] * cols for _ in range(size)]
        for ell in range(1 - r, r):
            v = u + ell
            h = [(-1) ** ((n * ell) % 2) * ((X - T * v) * v).exp()]
            for p in range(1, size):
                h.append(-2 * T * ell * h[-1] / p)
            for c in range(cols):
                for i, a in enumerate(h):
                    block[i][c] += a
                h = [v * a + b for a, b in zip(h, [0] + h)]
        rows.extend(block)

    def minor(*extra):
        return arb_mat(
            [a[: n - len(extra)] + [a[i] for i in extra] for a in rows]
        ).det()

    det, dx = minor(), minor(n)
    if not second:
        return det, dx
    # V- = [11]/[1] - D, V+ = [2]/[1] - D.
    assert det.contains(0) and not dx.contains(0)
    return minor(n - 1, n) / dx - D, minor(n + 1) / dx - D


def roots(n, T, D, counts):
    """Iteration proposes brackets. Signs, periodicity and sum certify them."""
    points = []
    weights = []
    for a in range(n):
        x = T * (2 * a + 1 + 2 * D) / n
        for _ in range(30):
            det, dx = wronskian(n, T, D, x)
            delta = (det / (dx - (D + a + arb(1) / 2) * det)).mid()
            x = (x - delta).mid()
            if abs(delta) < arb(2) ** -288:
                break
        width = arb(2) ** -280
        lo, hi = x - width, x + width
        assert wronskian(n, T, D, lo)[0] * wronskian(n, T, D, hi)[0] < 0, (
            n,
            T,
            D,
            a,
            x,
        )
        points.append(lo.union(hi))
        weights.append(wronskian(n, T, D, points[-1], True))
    assert all(x < y for x, y in zip(points, points[1:]))
    assert points[-1] < points[0] + 2 * T
    err = sum(points) - T * (n + 2 * D)
    assert err.contains(0) and abs(err) < T
    counts["bracketed roots"] += n

    def factor(a):
        h, i = divmod(a, n)
        u, v = weights[i]
        return points[i] + 2 * h * T, u + (n - 1) * h, v + (n + 1) * h

    for i in range(n):
        assert all(x < y for x, y in zip(factor(i), factor(i + 1)))
    return factor


def jet_product(factors):
    """Four polynomials for Z, Z_s, Z_t, Z_st indexed by flip count."""
    if len(factors) == 1:
        z, u, v = factors[0]
        return [arb_poly([int(i == 0), a * z]) for i, a in enumerate((1, u, v, u * v))]
    k = len(factors) // 2
    a, b, c, d = jet_product(factors[:k])
    e, f, g, h = jet_product(factors[k:])
    return a * e, b * e + a * f, c * e + a * g, a * h + b * g + c * f + d * e


def covariance(n, T, j, get):
    mid = (get(j)[0] + get(j - 1)[0]) / 2
    # On |s|,|t|<=eps, block h on either side has odds <= e*q^h.
    # Bound the omitted products by marking one omitted flip. Cauchy's
    # inequality bounds all four jets with the same enlarged error.
    base = max(abs(v).upper() for a in range(j - n, j + n) for v in get(a)[1:])
    eps = 1 / (2 * (base + n + 1))
    q = (1 - 2 * T).exp()
    mu = 2 * n * arb(1).exp() / (1 - q)
    blocks = 1
    while mu.exp() * mu * q**blocks > arb(2) ** -200:
        blocks += 1
    tail = arb(0, (mu.exp() * mu * q**blocks / eps**2).upper())

    def side(sign, start):
        def weight(a):
            x, u, v = get(a)
            return (sign * (mid - x)).exp(), sign * u, sign * v

        return jet_product([weight(start + sign * h) for h in range(n * blocks)])

    left = side(-1, j - 1)
    right = side(1, j)

    def pair(i, k):
        return sum(a * b for a, b in zip(left[i].coeffs(), right[k].coeffs()))

    z = pair(0, 0) + tail
    u = pair(1, 0) + pair(0, 1) + tail
    v = pair(2, 0) + pair(0, 2) + tail
    uv = sum(pair(i, 3 - i) for i in range(4)) + tail
    assert z > 0
    return uv / z - (u / z) * (v / z)


def main():
    counts = Counter()
    for n in range(2, 10):
        z = [Q(k**3 + 13, k + 7) for k in range(1, n + 1)]
        beta = [Q(k**2 + 1, 7) for k in range(1, n)]
        rational(z, beta, counts)
    print(dict(counts), flush=True)
    ctx.prec = 548
    for n in range(2, 10):
        for t in (3, 7, 16):
            T = arb(t)
            data = tables(n, T)
            for d in (0, 1, 2):
                D = arb(d) / 4
                get = roots(n, T, D, counts)
                for j in range(n):
                    W = coefficient(n, T, D, j, data)
                    # W/A_j is constant times exp(T*(j+D^2)).
                    direct = ((W[0, 1] / W[0, 0]) ** 2 - 2 * W[0, 2] / W[0, 0]) / 4
                    cov = covariance(n, T, j, get)
                    assert direct > 0 and cov > 0, (n, t, d, j, cov, direct)
                    assert (cov - direct).contains(0) and abs(cov / direct - 1) < arb(
                        2
                    ) ** -90, (n, t, d, j, cov, direct)
                    counts["curvatures"] += 1
    print(dict(counts), flush=True)


if __name__ == "__main__":
    main()
