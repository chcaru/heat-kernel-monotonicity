"""Numerical audits of the formulas in gap-derivatives.tex.

Run in the project root with python-flint 0.9.0. All comparisons use
real balls. The tensor tests are necessary conditions, not CP algorithms.
"""

from collections import Counter
from itertools import combinations, product
from math import comb

from flint import arb, ctx

from check_heat_hessian import casimir, characters, pd, positions, terms, vertex
from check_time_concavity import harmonics, volume


def sigma():
    pi = arb.pi()

    def values(x):
        c = pi * x.cot_pi()
        s = pi**2 + c**2
        d = [
            s,
            s * c,
            s * (2 * c * c + s) / 3,
            s * c * (c * c + 2 * s) / 3,
            s * (2 * c**4 + 11 * c * c * s + 2 * s * s) / 15,
        ]
        # Last entry D6 = -D5'/5.
        coeff = [1, 1 - 3 * x, 3 * x * x - 2 * x, x * x * (1 - x)]
        return [3 / pi**2 * sum(a * b for a, b in zip(coeff, d[i:])) for i in (0, 1)]

    lo = arb(41386094930891432911) / 10**20
    hi = lo + arb(1) / 10**20
    assert values(lo)[1] > 0 and values(hi)[1] < 0
    val = values(lo.union(hi))[0]
    assert 51883 < 100000 * val < 51884
    print("minimizer and minimum", lo.union(hi).str(18), val.str(17))
    return val


def interval(gaps, counts):
    # The two families in the image formula have exponent -L(a) R(b).
    a = gaps[:2]
    b = gaps[2:]
    r = range(4)
    # All gaps between 1/2 and 3, so u,v>=1 and |L|,|R|<=6*(|k|+1).
    # After at most three derivatives, one term with |k|>=2 is at most
    # 1000*(|k|+1)^6 exp(-(|k|-1)^2).
    assert all(arb(1) / 2 <= x <= 3 for x in gaps)
    n = 34
    err = (8000 * (n + 1) ** 6 * arb(-((n - 1) ** 2)).exp()).upper()

    def zero():
        return arb(0, err)

    p = zero()
    u = [zero() for i in r]
    v = [[zero() for j in r] for i in r]
    w = [[[zero() for k in r] for j in r] for i in r]
    for k, sign in product(range(1 - n, n), (1, -1)):
        # k^2 u v + k(a[1]v-u b[1]) and (ku+a[1])(kv+b[1])
        left, right = [k, k + 1], [k, k - sign]
        x = sum(i * j for i, j in zip(a, left))
        y = sum(i * j for i, j in zip(b, right))
        h = sign * (-x * y).exp()
        if sign == 1:
            # k^2 U V + k(A V - B U) differs by +AB.
            h *= (-a[1] * b[1]).exp()
        d = [-i * y for i in left] + [-j * x for j in right]
        if sign == 1:
            d[1] -= b[1]
            d[3] -= a[1]
        M = [[0] * 4 for _ in r]
        for i, j in product(range(2), repeat=2):
            M[i][j + 2] = M[j + 2][i] = -left[i] * right[j] - int(i == j == sign == 1)
        p += h
        for i in r:
            u[i] += h * d[i]
            for j in r:
                v[i][j] += h * (d[i] * d[j] + M[i][j])
                for idx in r:
                    w[i][j][idx] += h * (
                        d[i] * d[j] * d[idx]
                        + d[i] * M[j][idx]
                        + d[j] * M[i][idx]
                        + d[idx] * M[i][j]
                    )
    assert p > 0 and p < 1 and all(x > 0 for x in u)
    A = [[u[i] * u[j] / p**2 - v[i][j] / p for i in r] for j in r]
    assert all(x > 0 for row in A for x in row)
    pd(A)
    counts["interval Hessians"] += 1
    for i in r:
        D = [
            [
                w[i][j][idx] / p
                - (u[i] * v[j][idx] + u[j] * v[i][idx] + u[idx] * v[i][j]) / p**2
                + 2 * u[i] * u[j] * u[idx] / p**3
                for idx in r
            ]
            for j in r
        ]
        assert all(x > 0 for row in D for x in row)
        pd(D)
        counts["interval third derivative slices"] += 1


def time_derivatives(A, t, beta, ell, dist2):
    p, a, b, c = (A[i, 0] for i in range(4))
    assert p > 0
    f = a / p
    g = b / p - f * f
    h = c / p - 3 * f * b / p + 2 * f * f * f
    J = t * (beta - f) - arb(ell) / 2 + dist2 / (4 * t)
    C = 2 * t * (beta - f) - arb(ell) / 2 - t * t * g
    R = t * (2 * (beta - f) - 4 * t * g - t * t * h)
    return J, C, R


def sphere(d, den, eta, counts):
    pi = arb.pi()
    t = arb(1) / den
    n = max(d, 5)
    while True:
        e = 2 * arb(n + d) ** (d + 6) * (-t * n * (n + d - 1)).exp()
        if e < arb(2) ** -2100 and t * (2 * n + d) > 1 + arb(d + 6) / (n + d):
            break
        n += 2
    lam = [-j * (j + d - 1) for j in range(n)]
    wt = [
        (comb(j + d, d) - comb(j + d - 2, d)) * (t * v).exp() for j, v in enumerate(lam)
    ]
    xs = [arb(0), pi / 3, pi / 2, 3 * pi / 5, pi]
    pts = [[a[0] for a in harmonics(d, r, n)] for r in xs]
    m = d - 1
    k = arb(m) / 2
    b3 = k * k - eta * (k * k - arb(d * m) / 6)
    for i, j in product(range(5), repeat=2):
        x, y = xs[i], xs[j]
        w = [a * b * z for a, b, z in zip(pts[i], pts[j], wt)]
        A = {
            (idx, 0): arb(0, (2 * e).upper()) + sum(a * r**idx for a, r in zip(w, lam))
            for idx in range(4)
        }
        length = abs(x - y)
        J, C, R = time_derivatives(A, t, b3, 1, length * length)
        P = k * (int(i in (0, 4)) + int(j in (0, 4)) - int(i == j and i in (0, 4)))
        assert C > J > P and R > 0, (
            d,
            den,
            i,
            j,
            [x.str(8) for x in (C, J, P, R)],
            (J - P).str(12),
        )
        if i in (0, 4) and j in (0, 4):
            coeff = arb(1) if i == j else volume(m) * pi**m
        elif i in (0, 4) or j in (0, 4):
            coeff = (length / length.sin()) ** k
        else:
            coeff = 1 / (volume(m) * (x.sin() * y.sin()) ** k)
        ratio = (A[0, 0] / volume(d)) * (4 * pi * t) ** (arb(1) / 2 + P)
        ratio *= (length * length / (4 * t) - b3 * t).exp() / coeff
        assert 0 < ratio < 1, (d, i, j, t, ratio)
        counts["sphere orbital tests"] += 1


def cutoff(n, t):
    # Group by largest part r. Time and angular derivatives, total <=3.
    # dim^2 <= (1+r)^(n(n-1)), at most (1+r)^(n-2) partitions
    # in the layer. lambda <= n*(r+n)^2. Any edge derivative
    # of a character costs at most 2*pi*n*r per weight.
    r = 4
    p = n * n + 6
    while True:
        e = (7 * n) ** 3 * arb(r + n) ** p * (-t * (arb(r * r) / 2 + (n - 1) * r)).exp()
        if e < arb(2) ** -250 and t * (r + n - 1) > 1 + arb(p) / (r + n):
            return r, arb(0, (2 * e).upper())
        r += 1


def walls(x):
    def flag(i, j):
        r = x[i] - x[j]
        if r.contains(0):
            return 0
        if (r - 2 * arb.pi()).contains(0):
            return 1
        return -1

    return {
        (i, j, flag(i, j)) for i, j in combinations(range(len(x)), 2) if flag(i, j) >= 0
    }


def orbital(t, n, x, y, X, Y, spec, err, cnt):
    A = {(i, 0): err for i in range(4)}
    for weight, w in spec:
        v = (X[weight][()] * Y[weight][()].conjugate()).real
        for i in range(4):
            A[i, 0] += v * w[i]
    c = arb(n * (n * n - 1)) / 12
    J, C, R = time_derivatives(
        A, t, c, n - 1, sum((a - b) * (a - b) for a, b in zip(x, y))
    )
    P = len(walls(x) | walls(y))
    assert C > J > P and R > 0, (n, t, x, y, C - J, J - P, R)
    cnt["SU orbital tests"] += 1


def direction(n, j, D):
    a = vertex(n, j)
    b = vertex(n, j + 1)
    return [u + D * (v - u) for u, v in zip(a, b)], [v - u for u, v in zip(a, b)]


def directional(n, phi, u):
    out = {}
    for r, k in phi.items():
        d = sum(k[i,] * u[i] for i in range(n - 1))
        dd = sum(
            k[min(i, j), max(i, j)] * u[i] * u[j]
            for i, j in product(range(n - 1), repeat=2)
        )
        out[r] = (k[()].real, d.real, dd.real)
    return out


def edge(t, n, D, x, u, X, dim, spec, err, cnt):
    A = {(i, d): err for d in range(3) for i in range(4 - d)}
    for z, w in spec:
        for i, d in A:
            A[i, d] += dim[z] * X[z][d] * w[i]
    c = arb(n * (n * n - 1)) / 12
    J, C, R = time_derivatives(A, t, c, n - 1, sum(v * v for v in x))
    p = A[0, 0]
    a, b = A[1, 0] / p, A[0, 1] / p
    m = A[1, 1] / p - a * b
    e = A[2, 1] / p - b * A[2, 0] / p - 2 * a * m
    g = A[1, 2] / p - a * A[0, 2] / p - 2 * b * m
    Ct = -2 * t * m - t * t * e
    Jt = -t * m + sum(v * h for v, h in zip(x, u)) / (2 * t)
    Jtt = -t * g + sum(h * h for h in u) / (2 * t)
    assert -(C - J) / (1 - D) < -Jt < (C - J) / D
    assert -R / D < Ct < R / (1 - D)
    assert R * Jtt > Ct * Ct
    assert R + (2 * D - 1) * Ct > D * (1 - D) * Jtt
    cnt["SU edge tests"] += 1


def special(n, ds, cnt):
    idx = terms(n, cutoff(n, arb(1) / max(ds))[0])
    xs = positions(n)
    X = [characters(x, 0, idx) for x in xs]
    dim = {v: g[()].real for v, g in X[2].items()}
    inner = []
    for j in range(1, n - 1):
        for d in (1, 2, 3):
            D = arb(d) / 4
            y, u = direction(n, j, D)
            inner.append((D, y, u, directional(n, characters(y, 2, idx), u)))
    for den in ds:
        t = arb(1) / den
        r, err = cutoff(n, t)
        spec = []
        for z in X[0]:
            if z[0] < r:
                lam = casimir(z)
                h = (-lam * t).exp()
                spec.append((z, [h, -lam * h, lam * lam * h, -lam * lam * lam * h]))
        for i, j in product(range(len(xs)), repeat=2):
            orbital(t, n, xs[i], xs[j], X[i], X[j], spec, err, cnt)
        for D, y, u, Y in inner:
            edge(t, n, D, y, u, Y, dim, spec, err, cnt)
        print("SU", n, den, r, dict(cnt), flush=True)


if __name__ == "__main__":
    cnt = Counter()
    ctx.prec = 2450
    eta = sigma()
    for d in (3, 4, 5, 8, 13):
        for den in (2, 8, 32, 128):
            sphere(d, den, eta, cnt)
    ctx.prec = 448
    for g in product([arb(1) / 2, arb(1), arb(3)], repeat=4):
        interval(g, cnt)
    for n, ds in [(2, [4, 2, 1]), (3, [4, 2, 1]), (4, [2, 1]), (5, [1])]:
        special(n, ds, cnt)
    print("PASS")
