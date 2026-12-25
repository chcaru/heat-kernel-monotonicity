"""Interval proof for two moving points on each left central edge, n=4..12.

Run with Python 3.12 and python-flint 0.9.0. All bounds and sign tests use
integers, rationals or real balls. Floats are only for progress reports.
For a partial run, list the desired degrees on the command line.
The optional --direct check recomputes the lift coefficients by slower
column-subset expansion. By default it does this only through cost one.
"""

import argparse
import time
from collections import defaultdict
from functools import lru_cache
from math import comb, factorial, isqrt

from flint import arb, arb_mat, arb_poly, ctx, fmpz_poly
from audit_su_projections import cofactors, lifts


# For each (degree, edge) the rows are the intervals i=1,...,9 in x=n/T.
# Each tuple gives x nodes, 10 rho_x, D nodes, 10 rho_D, last cost.
SIZES = {
    (4, 1): [
        (37, 40, 23, 120, 12),
        (22, 50, 18, 120, 4),
        (21, 46, 19, 85, 2),
        (19, 50, 18, 85, 1),
        (19, 50, 18, 85, 1),
        (21, 50, 19, 85, 1),
        (22, 50, 20, 85, 1),
        (22, 50, 20, 85, 1),
        (23, 50, 21, 85, 1),
    ],
    (5, 1): [
        (53, 40, 36, 85, 13),
        (29, 46, 28, 61, 4),
        (25, 46, 26, 61, 2),
        (22, 50, 25, 61, 1),
        (22, 50, 26, 61, 1),
        (21, 50, 27, 45, 1),
        (21, 50, 27, 45, 1),
        (23, 50, 29, 45, 1),
        (23, 50, 29, 45, 1),
    ],
    (6, 1): [
        (74, 40, 48, 85, 15),
        (41, 39, 39, 61, 5),
        (29, 46, 33, 45, 2),
        (24, 50, 31, 45, 1),
        (25, 50, 32, 45, 1),
        (25, 50, 32, 45, 1),
        (25, 50, 33, 45, 1),
        (25, 50, 36, 45, 1),
        (26, 50, 40, 34, 1),
    ],
    (6, 2): [
        (59, 40, 30, 180, 13),
        (29, 46, 20, 180, 4),
        (24, 50, 18, 180, 2),
        (23, 50, 18, 120, 1),
        (23, 50, 18, 120, 1),
        (24, 50, 19, 120, 1),
        (24, 50, 19, 120, 1),
        (25, 50, 20, 120, 1),
        (25, 50, 20, 120, 1),
    ],
    (7, 1): [
        (98, 40, 62, 85, 16),
        (53, 39, 50, 61, 5),
        (36, 46, 42, 45, 2),
        (28, 50, 40, 45, 1),
        (29, 50, 44, 34, 1),
        (28, 50, 44, 34, 1),
        (28, 50, 44, 34, 1),
        (28, 50, 44, 34, 1),
        (30, 50, 45, 34, 1),
    ],
    (7, 2): [
        (75, 40, 43, 120, 15),
        (35, 46, 29, 85, 4),
        (27, 50, 25, 85, 2),
        (24, 50, 23, 85, 1),
        (24, 50, 22, 85, 1),
        (23, 50, 22, 85, 1),
        (25, 50, 23, 85, 1),
        (25, 50, 23, 85, 1),
        (26, 50, 24, 85, 1),
    ],
    (8, 1): [
        (129, 40, 79, 85, 18),
        (69, 39, 62, 61, 6),
        (42, 46, 50, 45, 2),
        (33, 50, 50, 34, 1),
        (32, 50, 49, 34, 1),
        (32, 50, 49, 34, 1),
        (32, 50, 50, 34, 1),
        (33, 50, 63, 26, 1),
        (33, 50, 63, 26, 1),
    ],
    (8, 2): [
        (100, 40, 56, 120, 16),
        (45, 39, 38, 85, 5),
        (30, 50, 31, 61, 2),
        (27, 50, 29, 61, 1),
        (26, 50, 28, 61, 1),
        (26, 50, 28, 61, 1),
        (27, 50, 29, 61, 1),
        (27, 50, 29, 61, 1),
        (27, 50, 29, 61, 1),
    ],
    (8, 3): [
        (88, 40, 40, 180, 16),
        (38, 50, 24, 180, 5),
        (30, 50, 20, 180, 2),
        (27, 50, 19, 180, 1),
        (27, 50, 19, 180, 1),
        (28, 50, 19, 180, 1),
        (27, 50, 19, 180, 1),
        (29, 50, 20, 180, 1),
        (29, 50, 20, 180, 1),
    ],
    (9, 1): [
        (164, 37, 94, 120, 20),
        (88, 39, 75, 61, 6),
        (50, 39, 62, 34, 3),
        (38, 50, 57, 34, 1),
        (37, 50, 60, 34, 1),
        (37, 50, 70, 26, 1),
        (37, 50, 70, 26, 1),
        (37, 50, 70, 26, 1),
        (38, 50, 72, 26, 1),
    ],
    (9, 2): [
        (129, 37, 71, 120, 18),
        (59, 39, 49, 61, 5),
        (35, 46, 37, 61, 2),
        (30, 50, 34, 61, 1),
        (29, 50, 34, 61, 1),
        (29, 50, 37, 45, 1),
        (29, 50, 37, 45, 1),
        (29, 50, 37, 45, 1),
        (29, 50, 37, 45, 1),
    ],
    (9, 3): [
        (109, 37, 53, 180, 17),
        (45, 46, 32, 120, 5),
        (33, 50, 26, 120, 2),
        (28, 50, 23, 120, 1),
        (27, 50, 23, 120, 1),
        (27, 50, 22, 120, 1),
        (28, 50, 23, 120, 1),
        (28, 50, 23, 120, 1),
        (29, 50, 24, 120, 1),
    ],
    (10, 1): [
        (203, 37, 110, 120, 22),
        (108, 32, 87, 61, 7),
        (60, 39, 73, 34, 3),
        (43, 50, 66, 34, 1),
        (40, 50, 77, 26, 1),
        (42, 50, 79, 26, 1),
        (41, 50, 79, 26, 1),
        (41, 50, 79, 26, 1),
        (41, 50, 79, 26, 1),
    ],
    (10, 2): [
        (160, 37, 87, 120, 20),
        (73, 32, 60, 61, 6),
        (40, 46, 46, 45, 2),
        (34, 50, 43, 45, 1),
        (31, 50, 41, 45, 1),
        (31, 50, 40, 45, 1),
        (32, 50, 42, 45, 1),
        (32, 50, 42, 45, 1),
        (32, 50, 42, 45, 1),
    ],
    (10, 3): [
        (137, 37, 69, 120, 19),
        (55, 46, 41, 85, 6),
        (36, 50, 32, 85, 2),
        (31, 50, 29, 85, 1),
        (29, 50, 28, 85, 1),
        (29, 50, 28, 85, 1),
        (28, 50, 28, 85, 1),
        (28, 50, 27, 85, 1),
        (30, 50, 29, 85, 1),
    ],
    (10, 4): [
        (125, 40, 54, 180, 19),
        (50, 50, 30, 180, 6),
        (37, 50, 24, 180, 2),
        (31, 50, 21, 180, 1),
        (30, 50, 21, 180, 1),
        (29, 50, 20, 180, 1),
        (31, 50, 21, 180, 1),
        (30, 50, 21, 180, 1),
        (32, 50, 22, 180, 1),
    ],
    (11, 1): [
        (246, 37, 128, 120, 24),
        (131, 32, 100, 61, 8),
        (69, 39, 84, 34, 3),
        (47, 50, 76, 34, 1),
        (45, 50, 86, 26, 1),
        (46, 50, 88, 26, 1),
        (46, 50, 87, 26, 1),
        (46, 50, 87, 26, 1),
        (46, 50, 87, 26, 1),
    ],
    (11, 2): [
        (197, 37, 103, 120, 22),
        (89, 32, 72, 61, 6),
        (47, 46, 54, 45, 3),
        (38, 50, 48, 45, 1),
        (35, 50, 46, 45, 1),
        (34, 50, 45, 45, 1),
        (34, 50, 45, 45, 1),
        (35, 50, 47, 45, 1),
        (35, 50, 54, 34, 1),
    ],
    (11, 3): [
        (168, 37, 84, 120, 21),
        (67, 39, 52, 85, 6),
        (40, 50, 39, 85, 2),
        (34, 50, 36, 85, 1),
        (32, 50, 35, 61, 1),
        (31, 50, 34, 61, 1),
        (30, 50, 34, 61, 1),
        (30, 50, 34, 61, 1),
        (30, 50, 34, 61, 1),
    ],
    (11, 4): [
        (150, 37, 66, 180, 20),
        (57, 50, 37, 180, 6),
        (40, 50, 28, 180, 2),
        (34, 50, 25, 180, 1),
        (31, 50, 24, 180, 1),
        (30, 50, 24, 180, 1),
        (31, 50, 25, 120, 1),
        (31, 50, 25, 120, 1),
        (32, 50, 26, 120, 1),
    ],
    (12, 1): [
        (294, 37, 150, 120, 27),
        (156, 32, 113, 61, 8),
        (78, 39, 96, 34, 3),
        (52, 50, 91, 34, 1),
        (52, 50, 97, 26, 1),
        (51, 50, 96, 26, 1),
        (51, 50, 96, 26, 1),
        (51, 50, 126, 26, 1),
        (51, 50, 129, 20, 1),
    ],
    (12, 2): [
        (239, 37, 122, 120, 24),
        (108, 32, 85, 61, 7),
        (53, 46, 61, 45, 3),
        (41, 50, 53, 45, 1),
        (38, 50, 57, 45, 1),
        (38, 50, 58, 34, 1),
        (39, 50, 60, 34, 1),
        (39, 50, 60, 34, 1),
        (39, 50, 60, 34, 1),
    ],
    (12, 3): [
        (201, 37, 101, 120, 22),
        (82, 39, 63, 61, 7),
        (44, 50, 46, 61, 3),
        (37, 50, 40, 61, 1),
        (34, 50, 38, 61, 1),
        (33, 50, 37, 61, 1),
        (32, 50, 37, 61, 1),
        (32, 50, 37, 61, 1),
        (33, 50, 38, 61, 1),
    ],
    (12, 4): [
        (183, 37, 82, 180, 22),
        (66, 46, 46, 120, 6),
        (44, 50, 35, 120, 2),
        (36, 50, 30, 120, 1),
        (33, 50, 28, 120, 1),
        (31, 50, 27, 120, 1),
        (30, 50, 27, 120, 1),
        (31, 50, 27, 120, 1),
        (31, 50, 27, 120, 1),
    ],
    (12, 5): [
        (170, 37, 71, 180, 22),
        (63, 50, 37, 180, 6),
        (45, 50, 28, 180, 2),
        (37, 50, 24, 180, 1),
        (34, 50, 23, 180, 1),
        (33, 50, 22, 180, 1),
        (34, 50, 23, 180, 1),
        (33, 50, 23, 180, 1),
        (35, 50, 23, 180, 1),
    ],
}


def early(n):
    m = n - 1
    c = arb(n) - arb(1) / n
    pi = arb.pi()
    T = arb(9) * n / 10
    y = c * pi**2 / T
    q = (-y).exp()
    assert y > 4

    # d^2 e^{-a y} times a^k for k=0..3, a=C/c.
    def moments():
        B = arb(1)
        u = v = w = arb(0)
        for h in range(1, n):
            r = arb(h * (n - h)) / m
            x = comb(n, h) ** 2 * (-r * y).exp()
            assert x < 1
            B /= 1 - x
            u += r * x / (1 - x)
            v += r**2 * x / (1 - x) ** 2
            w += r**3 * x * (1 + x) / (1 - x) ** 3
        A = 2 * n * n * q
        return B - 1 - A, B * u - A, B * (u**2 + v) - A, B * (u**3 + 3 * u * v + w) - A

    M = moments()
    assert all(v > 0 for v in M)
    R = 2 * pi * arb(m).sqrt() / n
    A = 2 * n * n * q
    z = 1 - A - M[0]
    assert z > 0

    def b(k, d):
        if d == 0:
            return M[k]
        if d == 2:
            return R**2 * M[k + 1]
        return R * (M[k] * M[k + 1]).sqrt()

    def u(k, d):
        return b(k, d) + A * R**d

    # H_D
    r = (
        y
        / (2 * T)
        * (
            u(1, 2) / z
            + (2 * u(0, 1) * u(1, 1) + u(0, 2) * u(1, 0)) / z**2
            + 2 * u(0, 1) ** 2 * u(1, 0) / z**3
        )
        * n
        / m
    )
    # H_T
    s = arb(0)
    for j in range(1, (n - 2) // 2 + 1):
        p = arb(j) / m
        a = (
            8
            * pi
            * m
            * min(
                (p.sin_pi() * p.cos_pi()).lower(), (arb(2 * j + 1) / n).sin_pi().lower()
            )
            * q
        )
        t = y / (y - 2)
        d = (
            t * b(2, 1) / a
            + (1 + b(0, 1) / a) * (t * u(2, 0) / z + 2 * t * u(1, 0) ** 2 / z**2)
            + 2 * t * (1 + b(1, 1) / a) * u(1, 0) / z
        )
        assert 1000 * d < 686
        s = max(s, d.upper())
    assert 1000 * r < 17
    print(n, "spectral tests", float(r), float(s), flush=True)


def translates(m, h, r, top):
    # Translation and reflection of the lifts send the cost h to g>=h.
    B = 1 + isqrt(2 * top // m)
    for flip in [False, True] if 0 < 2 * r < m else [False]:
        k = m - r if flip else r
        for s in range(-B, B + 1):
            g = h + s * k + m * s * (s - 1) // 2
            assert g >= h
            if g <= top:
                yield (k + m * s, g), (-1 if flip else 1), (1 + s if flip else -s)


def dense_row(a, d, sgn, t):
    # sgn^d P(sgn*z+t) for the polynomial in the last row.
    if sgn == 1 and t == 0:
        return a
    return [
        sum((a[i] * comb(i, k) * t ** (i - k) for i in range(k, d + 1)), fmpz_poly())
        * sgn ** (d + k)
        for k in range(d + 1)
    ]


def rec_coef(n, top):
    """Two Wronskian identities in the formal cost variable.

    Keys are (winding, cost). Values are polynomials in T, one for each
    power of the last coordinate when the last row is present. Division
    uses the lowest term from the denominator at winding zero, cost zero.
    """
    m = n - 1
    one = fmpz_poly([1])
    W = {(0, 0): one}
    J = {(0, 0): one}
    C = {(0, 0): [one]}
    for i in range(1, m + 1):
        # W=J[i-2], J=J[i-1], C=C[i-1]. V and S will be J[i] and C[i].
        V = {}
        S = {}
        for h in range(top + 1):
            for r in range(i // 2 + 1):
                if i == 1:
                    a = one if h == 0 else fmpz_poly()
                else:
                    a = fmpz_poly()
                    for (ell, g), p in J.items():
                        q = J.get((r - ell, h - g))
                        if q is not None:
                            # combine the symmetric terms
                            a += p * q * fmpz_poly([i - 1, -((2 * ell - r) ** 2)])
                    for (ell, g), p in W.items():
                        if (ell, g) == (0, 0):
                            continue
                        q = V.get((r - ell, h - g))
                        if q is not None:
                            a -= p * q
                    a = a / W[0, 0][0]
                if a:
                    for k, _, _ in translates(i, h, r, top):
                        V[k] = a
        for h in range(top + 1):
            for r in range(i // 2 + 1):
                row = [fmpz_poly() for _ in range(i + 1)]
                for (ell, g), p in V.items():
                    q = C.get((r - ell, h - g))
                    if q is not None:
                        for k, v in enumerate(q):
                            u = p * v
                            row[k + 1] += u
                            row[k] += u * (r - 2 * ell)
                for (ell, g), p in J.items():
                    if (ell, g) == (0, 0):
                        continue
                    q = S.get((r - ell, h - g))
                    if q is not None:
                        for k, v in enumerate(q):
                            row[k] -= p * v
                if any(row):
                    a = [v / J[0, 0][0] for v in row]
                    assert a[-1] == V.get((r, h), 0)
                    for key, sgn, t in translates(i, h, r, top):
                        S[key] = dense_row(a, i, sgn, t)
        W, J = J, V
        C = S
    return C


def crosscheck(n, top, H):
    direct = cofactors(n, top)
    expected = {k: row for k, row in direct.items() if any(row)}
    assert expected == {k: v for k, v in H.items() if k[1] <= top}
    print(n, "cofactors checked through", top, len(expected), flush=True)


@lru_cache(12)
def grid(n):
    return [(1 - (arb(2 * j + 1) / (2 * n)).cos_pi()) / 2 for j in range(n)]


@lru_cache(12)
def convert(n):
    """Lagrange values at the n Chebyshev roots to Bernstein coefficients."""
    nodes = grid(n)
    w = [comb(n - 1, j) for j in range(n)]
    columns = []
    for i, t in enumerate(nodes):
        f = arb_poly([1])
        d = arb(1)
        for j, u in enumerate(nodes):
            if i != j:
                f *= arb_poly([-u, 1 - u])
                d *= t - u
        columns.append([f[k] / (d * w[k]) for k in range(n)])
    return arb_mat(columns).transpose()


def norm_data(n, j, H, top):
    m = n - 1
    b = j * (m - j)
    c = abs(H[j, 0][m - j][b])
    assert c > 0 and m >= 3
    return b, c, [(h, ell, row) for h, ell, row in lifts(n, j, H, top) if any(row)]


def base_data(n, j, data, top):
    b, c, parts = data
    groups = defaultdict(list)
    for h, ell, row in parts:
        g = h + min(ell, 0)
        if g > top:
            continue
        p = [
            [arb_poly([u * (k - b) ** r for k, u in enumerate(t)]) for t in row]
            for r in range(3)
        ]
        groups[ell].append((g, p))
    return b, c, groups


def jets(n, T, block, ds):
    # The sorted array at each node consists of Euler derivatives of
    # orders 0,1,2, first D derivatives of each, then second D derivatives
    # of the first two. The Euler operator is T times partial_T.
    b, c, groups = block
    mats = [[arb(0)] * 8 for _ in ds]
    for ell, items in groups.items():
        sums = [[arb(0)] * n for _ in range(3)]
        for g, (P, Q, R) in items:
            a = -2 * g * T
            v = a.exp()
            for i in range(n):
                p = P[i](T) * v
                q = Q[i](T) * v
                r = R[i](T) * v
                sums[0][i] += p
                sums[1][i] += q + a * p
                sums[2][i] += r + 2 * a * q + (a + a * a) * p
        P, Q, R = map(arb_poly, sums)
        h = -2 * T * ell
        s = arb_poly([2 * T * (ell * ell + min(ell, 0)), h])
        U = Q + s * P
        V = R + 2 * s * Q + (s + s * s) * P

        def step(p):
            return p.derivative() + h * p

        P1, U1, V1 = step(P), step(U), step(V)
        jet = [P, U, V, P1, U1, V1, step(P1), step(U1)]
        for d, dst in zip(ds, mats):
            v = (-2 * T * (ell * d - min(ell, 0))).exp()
            z = d + ell
            for k, w in enumerate(jet):
                dst[k] += v * w(z)
    scale = 1 / (T**b * c)
    for row in mats:
        yield [v * scale for v in row]


def signs(row, lam):
    # Multiply d_D^2 E log W and -d_D (E+lambda-1) E log W by W^3.
    p, u, v, d, a, b, r, s = row
    f = p * (p * s - u * r) - 2 * d * (a * p - d * u)
    g = p * (d * v - p * b) + ((lam - 1) * p - 2 * u) * (d * u - p * a)
    return f, g


def samples(n, nx, nd, block, x0, x1, d0, d1, lam):
    Xs = [x0 + (x1 - x0) * t for t in grid(nx)]
    Ds = [d0 + (d1 - d0) * d for d in grid(nd)]
    rows = []
    for x in Xs:
        row = [signs(J, lam) for J in jets(n, n / x, block, Ds)]
        rows.append(row)
    return rows


def certify(rows):
    n, m = len(rows), len(rows[0])
    L = convert(n)
    R = convert(m).transpose()
    res = []
    for k in (0, 1):
        B = (L * arb_mat([[cell[k] for cell in row] for row in rows]) * R).entries()
        res.append(min(v.lower() for v in B))
    return res


def lg(a):
    return round(float(arb(a).log() / arb(10).log()), 3)


def shell_tail(n, b, c, top, X, a):
    # Bound on each normalized jet on T>=n/X. For top=-1 the
    # external exp(-7T/(5m)) in ultra supplies the decay.
    m = n - 1
    d = m * (m - 1) // 2
    T = n / X
    A = arb(a)
    assert A < arb(196) / 100 * T
    assert top < 0 or (d - b + 2) < arb(196) / 100 * T * (top + 1)
    K = 20
    assert (1 + arb(1) / K) ** (2 * m) * (-A * K).exp() < arb(1) / 2
    es = [(-A * k * (k - 1) / 2).exp() * (2 if k == K else 1) for k in range(K + 1)]
    z = es[0] + 2 * sum((k + 1) ** m * es[k] for k in range(1, K + 1))
    B = factorial(n) * z
    for i in range(m):

        def s(k):
            return (arb(205 * k + 112) / 100) ** i * max(1, k) ** m

        # k in [-K,...,K], two tails charged by doubling both ends.
        B *= s(0) + sum(s(k) * es[k] * (1 + (-A * k).exp()) for k in range(1, K + 1))
    return (
        4
        * (64 + 4 * m) ** 3
        * B
        / c
        * T ** (d - b)
        / (arb(98) / 100) ** b
        * ((A - arb(196) / 100 * T) * (top + 1)).exp()
    )


def majorant(n, data, top, x0, x1, d0, d1, rhoX, rhoD):
    m = n - 1
    d = m * (m - 1) // 2
    b, c, parts = data
    assert rhoX == 1 or rhoD == 1
    xRad = (x1 - x0) * (rhoX + 1 / rhoX) / 4
    dRad = (d1 - d0) * (rhoD + 1 / rhoD) / 4
    XL = (x1 + x0) / 2 - xRad
    XU = (x1 + x0) / 2 + xRad
    D = (d0 + d1) / 2
    assert XL > 0
    tl = n / XU
    tu = n / XL
    powers = [(tl if k < b else tu) ** (k - b) / c for k in range(d + 1)]
    J0 = J3 = arb(0)
    for h, ell, ps in parts:
        if h + min(ell, 0) > top:
            continue
        e = h + ell * D - abs(ell) * dRad
        f = min((tl * e).lower(), (tu * e).lower())
        z = abs(ell + D) + dRad
        # One complex coordinate at a time. The other stays real.
        a = arb(0)
        for u, w in enumerate(ps):
            v = sum(abs(q) * powers[k] for k, q in enumerate(w) if q)
            a += v * (z**u)
        base = (-2 * f).exp() * a
        L = d + m + 4 + 2 * tu * (h + abs(ell) * (1 + D + dRad)) + m / z
        J0 += base
        J3 += base * L**3
    return J0, J3


def panels_mu(n, j, i):
    assert 1 <= i <= 9
    x0 = arb(1) / 2**i
    x1 = 2 * x0 if i > 1 else arb(10) / 9
    d0, d1 = arb(j) / (n - 1), arb(1) / 2
    lam = arb(9) / 4 if i > 1 else arb(0)
    return x0, x1, d0, d1, lam


def ultra(n, j, H):
    data = norm_data(n, j, H, 0)
    b, c, parts = data
    m = n - 1
    x1 = arb(1) / 512
    T = n / x1
    assert len([z for z in parts if z[0] == 0 and z[1] == 0]) == 1
    p = next(ps for h, ell, ps in parts if h == 0 and ell == 0)
    assert all(a.degree() <= b for a in p)
    narrow = b + (m - 1) * m // 2
    assert T * 7 / (5 * m) > narrow + 2
    A = arb(n)
    assert arb(196) / 100 * T - A > 7 * T / (5 * m)
    tail = shell_tail(n, b, c, -1, x1, A) * (-7 * T / (5 * m)).exp()
    J = sum(abs(v) * T ** (u - b) for a in p for u, v in enumerate(a)) / c
    L = J * (narrow + m + 1) ** 3
    # Difference in either cubic at x <= x1 is <= errors*x^2
    errors = 30 * tail * (J + tail) * (L + tail) / x1**2
    N, M = 3 * b, 3 * m + 1
    zero = base_data(n, j, data, 0)
    zero[2].pop(1, None)
    zero[2].pop(-1, None)
    assert sorted(zero[2]) == [0]
    ds = [arb(j) / m + (arb(1) / 2 - arb(j) / m) * d for d in grid(M)]
    rows = []
    for y in grid(N):
        x = x1 * y
        vals = [signs(row, arb(9) / 4) for row in jets(n, n / x, zero, ds)]
        rows.append([(p / x, q / x) for p, q in vals])
    left, right = convert(N), convert(M).transpose()
    margins = []
    for k in (0, 1):
        B = left * arb_mat([[r[k] for r in row] for row in rows]) * right
        for i in range(N):
            for h in range(M):
                if i == 0 and h == M - 1 and k == 1:
                    assert B[i, h].contains(0)
                    continue
                margins.append((B[i, h] - errors * x1 * i / (N - 1)).lower())
    gap = min(margins)
    assert gap > 0
    print(n, j, "infinite interval, log10 margin", lg(gap), flush=True)
    return 2 * N * M - 1


def compact(n, j, i, H, nx, rx, nd, rd, top):
    x0, x1, d0, d1, lam = panels_mu(n, j, i)
    data = norm_data(n, j, H, top)
    b, c, _ = data
    rx = arb(rx) / 10
    rd = arb(rd) / 10
    assert rx > 1 and rd > 1 and top >= 0
    J, L = majorant(n, data, top, x0, x1, d0, d1, arb(1), arb(1))
    tail = min(shell_tail(n, b, c, top, x1, a) for a in range(1, n + 1))
    e1 = 30 * tail * (J + tail) * (L + tail)
    a, B = majorant(n, data, top, x0, x1, d0, d1, rx, arb(1))
    e2 = 40 * a * a * B / (rx ** (nx - 1) * (rx - 1))
    a, B = majorant(n, data, top, x0, x1, d0, d1, arb(1), rd)
    e3 = 80 * nx * a * a * B / (rd ** (nd - 1) * (rd - 1))
    errors = e1 + e2 + e3
    block = base_data(n, j, data, top)
    rows = samples(n, nx, nd, block, x0, x1, d0, d1, lam)
    z = certify(rows)
    assert all(t > 700 * errors for t in z), (n, j, i, z, errors)
    return 2 * nx * nd, min(z) / errors


def check(n, direct):
    start = time.time()
    assert 4 <= n <= 12
    js = range(1, (n - 2) // 2 + 1)
    early(n)
    top = max(row[4] for j in js for row in SIZES[n, j])
    H = rec_coef(n, top)
    crosscheck(n, top if direct else 1, H)
    count = 0
    for j in js:
        count += ultra(n, j, H)
        ratios = []
        assert len(SIZES[n, j]) == 9
        for i, params in enumerate(SIZES[n, j], 1):
            tests, q = compact(n, j, i, H, *params)
            ratios.append(q)
            count += tests
        print(n, j, "nine panels, minimum ratio", float(min(ratios)), flush=True)
    print(
        n,
        "positive Bernstein tests",
        count,
        "seconds",
        round(time.time() - start, 1),
        flush=True,
    )
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("degrees", type=int, nargs="*")
    p.add_argument("--direct", action="store_true")
    args = p.parse_args()
    ctx.prec = 1152
    ns = args.degrees or list(range(4, 13))
    print("Degrees", ns, flush=True)
    print("Total strict Bernstein tests", sum(check(n, args.direct) for n in ns))
