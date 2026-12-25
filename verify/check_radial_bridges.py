"""Reproduce the tests in radial-bridges.tex with python-flint 0.9.0."""

from collections import Counter

from flint import arb, acb, ctx
from check_heat_hessian import (
    casimir, characters, pd, positions, spectral_cut, terms,
)
from check_time_concavity import harmonics, series


def interval_B(t, D2):
    # Lower bound is enough for the strict tests.
    a = arb.pi()**2 * t / D2
    m = 512
    q = (-a * (2 * m + 1)).exp()
    tail = (-a * m**2).exp() / (1 - q)
    odd = sum((-a * j**2).exp() for j in range(1, m, 2)) + tail
    even = sum(j**2 * (-a * j**2).exp() for j in range(2, m, 2))
    return a * even / (t * odd)


def spheres(counts):
    pi = arb.pi()
    for d, proj in [(2, False), (3, True), (3, False), (4, False), (6, False)]:
        for k in (16, 32, 64, 128):
            t = arb(1) / k
            if proj:
                r = pi / 2 - (2 * t).sqrt()
            elif d == 2:
                r = pi - 2 * (2 * t).sqrt()
            else:
                r = pi * 3 / 5
            weights, err = series(d, t, proj)
            p, h, b = [arb(0, err) for _ in range(3)]
            for (w, _), (f, g, _) in zip(weights, harmonics(d, r, len(weights))):
                p += w * f**2
                h += w * f * g
                b += w * g**2
            assert p > 0
            mixed = 2 * t * (b / p - (h / p)**2)
            if d == 2 or proj:
                print("failure", d, proj, k, mixed.str(14))
                assert mixed > 1
                counts["quotient or wall failures"] += 1
            else:
                assert 0 < mixed < 2 * t * interval_B(t, pi**2)
                counts["sphere bounds"] += 1


def project(v):
    n = len(v) + 1
    a = sum(v) / n
    return [z - a for z in v] + [-a]


def center_matrix(M):
    return list(zip(*(project(u) for u in zip(*(project(row) for row in M)))))


def stochastic(M, name, counts):
    for rows in (M, zip(*M)):
        for row in rows:
            assert all(a > 0 for a in row) and sum(row).contains(1)
    counts[name] += 1


def pair(n, t, x, y, spec, err, cnt, center):
    # The character jets use directions e_i - e_n.
    rg = range(n)
    phases = [(acb(0, 2 * arb.pi() * j / n)).exp() for j in rg]
    A = [[arb(err) for _ in rg] for _ in rg]
    L = [[arb(err) for _ in rg] for _ in rg]
    for v, weight, degree in spec:
        xx = [x[v][()]] + [x[v][i,] for i in range(n - 1)]
        yy = [y[v][()]] + [y[v][i,] for i in range(n - 1)]
        yy = [z.conjugate() * weight for z in yy]
        endpoints = [yy[0] * phases[(degree * j) % n] for j in rg]
        for i, z in enumerate(xx):
            for j in rg:
                A[i][j] += (z * yy[j]).real
                L[i][j] += (z * endpoints[j]).real

    a = A[0][0]
    assert a > 0 and all(a > 0 for a in L[0])
    M = center_matrix([
        [2 * t * (A[i][j] / a - A[i][0] * A[0][j] / a**2)
         for j in range(1, n)] for i in range(1, n)
    ])
    stochastic([[u + arb(1) / n for u in row] for row in M],
               "mixed matrices", cnt)
    diam2 = 4 * arb.pi()**2 * (n * n // 4) / n
    b = 2 * t * interval_B(t, diam2)
    if center:
        # For n=2 the second node has angle spread pi, the interval midpoint.
        # At these times the series tail is < 2^-300. Check agreement.
        assert n == 2 and abs(2 * M[0][0] - b) < arb(2)**-110
        cnt["midpoint checks"] += 1
    else:
        pd([[b**2 * int(i == j) - sum(M[k][i] * M[k][j] for k in rg)
             for j in rg] for i in rg])
        cnt["strict diameter tests"] += 1

    cols = []
    for j in rg:
        k = (j + 1) % n
        delta = project([L[i][k] / L[0][k] - L[i][j] / L[0][j] for i in range(1, n)])
        cols.append([arb(1) / n + t * u / arb.pi() for u in delta])
    stochastic(cols, "initial winding matrices", cnt)


def unitary(n, den, cnt):
    rec = terms(n, spectral_cut(n, arb(1) / max(den))[0])
    chars = [characters(x, 1, rec) for x in positions(n)]
    for d in den:
        t = arb(1) / d
        r, err = spectral_cut(n, t)
        spec = [(v, (-t * casimir(v)).exp(), sum(v) % n)
                for v in chars[0] if v[0] < r]
        for i, X in enumerate(chars):
            for j, Y in enumerate(chars):
                pair(n, t, X, Y, spec, err, cnt, n == 2 and i == j == 1)
        print("SU", n, d, r, dict(cnt), flush=True)


def main():
    cnt = Counter()
    ctx.prec = 900
    spheres(cnt)
    ctx.prec = 448
    for n, den in [(2, [4, 2, 1]), (3, [4, 2, 1]), (4, [2, 1]), (5, [1])]:
        unitary(n, den, cnt)
    print("PASS")


if __name__ == "__main__":
    main()
