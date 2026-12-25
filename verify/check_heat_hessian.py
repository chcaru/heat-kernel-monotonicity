"""Independent tests for heat-hessian.tex with python-flint 0.9.0.

The SU computations use the spherical expansion, with characters and
all needed derivatives formed by the elementary symmetric Pieri rule.
No moving alcove, determinant zeros or probabilities enter those tests.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import prod

from flint import acb, arb, ctx
from check_time_concavity import dot, gram_matrix, jets


def pd(H):
    """Positive definite assertion by real ball elimination."""
    D = [row[:] for row in H]
    for i, row in enumerate(D):
        for j in range(i):
            assert (row[j] - D[j][i]).contains(0)
    n = len(D)
    for i in range(n):
        assert D[i][i] > 0, (i, D[i][i])
        for j in range(i + 1, n):
            c = D[j][i] / D[i][i]
            for k in range(i + 1, n):
                D[j][k] -= c * D[i][k]


def roots(family, n):
    G = gram_matrix(family, n)
    pending = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    if family == "BC":
        pending.append(tuple(2 * a for a in pending[-1]))
    seen = set()
    while pending:
        v = pending.pop()
        if v in seen:
            continue
        seen.add(v)
        for j in range(n):
            a, rem = divmod(2 * dot(v, G[j]), G[j][j])
            assert rem == 0
            pending.append(tuple(b - a * (k == j) for k, b in enumerate(v)))
    positive = [v for v in seen if min(v) >= 0]
    top = max(positive, key=sum)
    assert all(max(b - a for a, b in zip(top, v)) <= 0 for v in positive)
    return G, positive, top


def scalar(z):
    return arb(z.numerator) / z.denominator


def affine_signs(family, n, checks):
    G, positive, top = roots(family, n)
    # Coordinates are the simple roots divided by pi. The overall
    # positive powers of pi in the scalar products cancel for signs.
    pi = arb.pi()
    beta = [tuple(-a for a in top)] + [
        tuple(int(i == j) * a for j in range(n)) for i, a in enumerate(top)
    ]
    normals = [[dot(row, b) for row in G] for b in beta]
    for i, v in enumerate(normals):
        assert all(i == j or dot(v, b) <= 0 for j, b in enumerate(beta))
    for gaps in ([1] * (n + 1), [i * i + 2 for i in range(n + 1)]):
        x = [Q(k, a * sum(gaps)) for k, a in zip(gaps[1:], top)]
        M = [[arb(0) for _ in beta] for _ in beta]
        P = [[[arb(0) for _ in x] for _ in x] for _ in beta]
        for r in positive:
            scale = 1 + dot(r, [dot(row, r) for row in G])
            u = scalar(dot(r, x))
            angle = pi * u
            c = 1 / angle.sin() ** 2
            v = -2 * pi * c * angle.cot()
            w = pi**2 * (6 * c**2 - 4 * c)
            d = pi**2 * (12 * c - 4) * v
            for j, value in enumerate([0] + [Q(a, b) for a, b in zip(r, top)]):
                z = scalar(value) - u
                # For F=-q^-2 V(z/q), differentiate gradient and Hessian.
                a, b = scale * (3 * v - z * w), scale * (4 * w - z * d)
                for i in range(n + 1):
                    M[i][j] += dot(r, normals[i]) * a
                for i in range(n):
                    for k in range(n):
                        P[j][i][k] += r[i] * r[k] * b
        for j in range(n + 1):
            for i in range(n + 1):
                if i != j:
                    assert M[i][j] > 0, (family, n, gaps, i, j, M[i][j])
                    checks["affine signs"] += 1
            pd(P[j])
            checks["killing matrices"] += 1
    checks["root systems"] += 1


def check_roots(counts):
    for family, lo, hi in [
        ("A", 1, 8),
        ("B", 2, 8),
        ("C", 2, 8),
        ("D", 4, 8),
        ("BC", 1, 8),
        ("E", 6, 8),
        ("F", 4, 4),
        ("G", 2, 2),
    ]:
        for rank in range(lo, hi + 1):
            affine_signs(family, rank, counts)


def sphere_checks(counts):
    for d in range(2, 10):
        for t in [arb(1) / 32, arb(1) / 6, arb(1), arb(3)]:
            for k in [0, 2, 5, 7, 8]:
                r = arb.pi() * k / 8
                _, _, _, _, h, _ = jets(d, t, r)
                # jets includes the inverse Gaussian. Get the mixed
                # derivative of its logarithm by a separate harmonic sum.
                from check_time_concavity import harmonics, series

                modes, err = series(d, t)
                z, zt, zr, zrt, zrr, zrrt = [arb(0, err) for _ in range(6)]
                for (p, lam), (a, b, c) in zip(modes, harmonics(d, r, len(modes))):
                    z += p * a
                    zt -= p * lam * a
                    zr += p * b
                    zrt -= p * lam * b
                    zrr += p * c
                    zrrt -= p * lam * c
                h1 = zrt / z - zt * zr / z**2
                h2 = zrrt / z - zt * zrr / z**2 - 2 * h1 * zr / z
                assert (h1 - r / (2 * t * t) - h).contains(0)
                radial = arb(1) / 2 - t**2 * h2
                angular = radial if k in [0, 8] else arb(1) / 2 - t**2 * h1 * r.cot()
                if d >= 3:
                    assert radial > 0 and angular > 0
                    counts["spherical Hessians"] += 1
                elif k == 7 and t == arb(1) / 32:
                    assert radial < 0
                    print("S^2 failure", radial.str(12))
                    counts["spherical failures"] += 1


def orders(n, degree):
    return [
        k
        for s in range(degree + 1)
        for k in combinations_with_replacement(range(n - 1), s)
    ]


def split(order):
    return [
        (
            tuple(i for i, k in zip(order, bits) if k),
            tuple(i for i, k in zip(order, bits) if not k),
        )
        for bits in product((0, 1), repeat=len(order))
    ]


def terms(n, r):
    """Pieri recurrence. Determinant powers are one on this flat."""
    zero = (0,) * n
    labels = sorted(
        [
            tuple(reversed(v)) + (0,)
            for v in combinations_with_replacement(range(r), n - 1)
        ],
        key=lambda a: (sum(a), a),
    )
    ans = []
    done = {zero}
    for v in labels[1:]:
        size = sum(k > 0 for k in v)
        u = tuple(a - int(i < size) for i, a in enumerate(v))
        assert u in done
        extra = []
        for rows in combinations(range(n), size):
            w = tuple(k + int(i in rows) for i, k in enumerate(u))
            if w == v or any(a < b for a, b in zip(w, w[1:])):
                continue
            w = tuple(a - w[-1] for a in w)
            assert w in done
            extra.append(w)
        ans.append((v, u, size, extra))
        done.add(v)
    return ans


def characters(x, deg, rec):
    """Derivatives in x_j for j<n compensated by -x_j at n."""
    n = len(x)
    ind = orders(n, deg)
    rules = {k: split(k) for k in ind}
    e = {}
    for size in range(1, n):
        e[size] = dict.fromkeys(ind, acb(0))
        for subset in combinations(range(n), size):
            z = acb(0, sum(x[i] for i in subset)).exp()
            for k in ind:
                a = prod(int(i in subset) - int(n - 1 in subset) for i in k)
                if a:
                    e[size][k] += z * acb(0, 1) ** len(k) * a
    out = {(0,) * n: {k: acb(int(not k)) for k in ind}}
    for v, u, size, extra in rec:
        a, b = out[u], e[size]
        out[v] = {
            k: sum(a[i] * b[j] for i, j in rules[k]) - sum(out[w][k] for w in extra)
            for k in ind
        }
    return out


def spectral_cut(n, t):
    r = 2
    while True:
        err = (
            arb(n * n)
            * (1 + r) ** (n * n + 4)
            * (-t * (arb(r * r) / 2 + (n - 1) * r)).exp()
        )
        if (n * n + 4) / arb(r) - t * (r + n - 1) < -1 and err < arb(2) ** -140:
            return r, arb(0, (2 * err).upper())
        r += 1


def casimir(v):
    n = len(v)
    return sum(a * (a + n - 1 - 2 * i) for i, a in enumerate(v)) - arb(sum(v) ** 2) / n


def heat_jets(n, t, xx, yy, r, tail):
    """Joint real derivatives in x, y and heat time of orbit heat."""
    z = (0,) * n
    assert abs(xx[z][()].real - 1).contains(0)
    fields = orders(n, 3)
    # Last slot d=0 is value, d=1..n-1 is a y derivative, d=n is time.
    A = {(d, o): tail for d in range(n + 1) for o in fields if d == 0 or len(o) <= 2}
    for v, X in xx.items():
        if v[0] >= r:
            continue
        lam = casimir(v)
        k = (-t * lam).exp()
        Y = yy[v]
        weights = [Y[()].conjugate() * k] + [
            Y[i,].conjugate() * k for i in range(n - 1)
        ]
        weights.append(-lam * weights[0])
        for d, o in A:
            A[d, o] += (X[o] * weights[d]).real
    assert A[0, ()] > 0
    return A


def matrix(n, f):
    return [[f(i, j) for j in range(n - 1)] for i in range(n - 1)]


def vertex(n, r):
    pi = arb.pi()
    return [2 * pi * (int(i < r) - arb(r) / n) for i in range(n)]


def positions(n):
    pi = arb.pi()

    def regular(a):
        v = [(n - j) ** a for j in range(n)]
        return [2 * pi * (n * y - sum(v)) / (n * (max(v) + 2)) for y in v]

    wall = [pi / 3] + [arb(0)] * (n - 2) + [-pi / 3]
    cut = [pi] + [arb(0)] * (n - 2) + [-pi]
    return [regular(1), regular(2), vertex(n, 0), vertex(n, 1), wall, cut]


def test_heat(n, t, x, y, A, interior, cnt):
    """P, P_v and S_v in the n-1 trace-zero basis."""

    @cache
    def m(d, *a):
        return A[d, tuple(sorted(a))] / A[0, ()]

    def metric(i, j):
        return 1 + int(i == j)

    def h(i, j):
        return m(0, i, j) - m(0, i) * m(0, j)

    def dh(d, i, j):
        return (
            m(d, i, j)
            - m(d) * m(0, i, j)
            - m(d, i) * m(0, j)
            - m(d, j) * m(0, i)
            + 2 * m(0, i) * m(0, j) * m(d)
        )

    def d3(i, j, k):
        return (
            m(0, i, j, k)
            - m(0, i) * m(0, j, k)
            - m(0, j) * m(0, i, k)
            - m(0, k) * m(0, i, j)
            + 2 * m(0, i) * m(0, j) * m(0, k)
        )

    P = matrix(n, lambda i, j: arb(metric(i, j)) / 2 - t * t * dh(n, i, j))
    pd(P)
    cnt["heat matrices"] += 1
    rg = range(n - 1)
    for r in range(n):
        v = vertex(n, r)
        Pv = matrix(
            n,
            lambda i, j: P[i][j] + t * sum((v[k] - y[k]) * dh(1 + k, i, j) for k in rg),
        )
        pd(Pv)
        cnt["moving source matrices"] += 1
        if not interior:
            continue
        S = matrix(
            n,
            lambda i, j: (
                sum((v[k] - x[k]) * d3(i, j, k) for k in rg)
                - 2 * h(i, j)
                + (P[i][j] - metric(i, j)) / t
            ),
        )
        for a, b in combinations(range(n), 2):
            # Hessian and third derivative of log sin(alpha).
            theta = (x[a] - x[b]) / 2
            D = (v[a] - v[b]) / 2 - theta
            c = 2 * (1 + D * theta.cot()) / theta.sin() ** 2
            u = [arb(int(a == i) - int(b == i) + int(b == n - 1)) / 2 for i in rg]
            for i in rg:
                for j in rg:
                    S[i][j] += u[i] * u[j] * c
        pd(S)
        cnt["scaled matrices"] += 1


def check_su(n, times, cnt):
    t0 = min(times)
    R, _ = spectral_cut(n, t0)
    rec = terms(n, R)
    nodes = positions(n)
    yy = [characters(y, 1, rec) for y in nodes[:4]]
    for i, x in enumerate(nodes):
        xx = characters(x, 3, rec)
        for t in times:
            r, err = spectral_cut(n, t)
            for y, Y in zip(nodes, yy):
                A = heat_jets(n, t, xx, Y, r, err)
                test_heat(n, t, x, y, A, i < 2, cnt)
    print(
        "degree",
        n,
        "first omitted label sums",
        [spectral_cut(n, t)[0] for t in times],
        "counts",
        dict(cnt),
        flush=True,
    )


def orbit_signs(counts):
    """Check the orbital inequalities directly by HCIZ determinants."""
    from flint import arb_mat

    for n in range(2, 9):
        rg = range(n)

        def diag(xs):
            return arb_mat([[xs[i] * int(i == j) for j in rg] for i in rg])

        for g in [1, 2, 3]:
            x = [arb(i) ** g / n ** (g - 1) for i in rg]
            y = [arb(i) * (i + n) / (3 * n) for i in rg]
            E = arb_mat([[(a * b).exp() for b in x] for a in y])
            R = E.inv()
            M = R * diag(y) * E
            for cut in range(1, n):
                d = [int(i >= cut) for i in rg]
                N = R * diag(d) * E
                B = N + M * N * diag(x) - N * diag(x) * M
                C = M * (M * diag(d)) - (M * diag(d)) * M
                for L, tag in [(B, "source"), (C, "spatial")]:
                    W = [[arb(0) for _ in rg] for _ in rg]
                    for i, j in combinations(rg, 2):
                        a = -M[i, j] * L[j, i] - M[j, i] * L[i, j]
                        W[i][j] = W[j][i] = a
                        W[i][i] -= a
                        W[j][j] -= a
                    pd([row[:-1] for row in W[:-1]])
                    counts["orbit " + tag] += 1


def main():
    counts = Counter()
    ctx.prec = 820
    check_roots(counts)
    sphere_checks(counts)
    orbit_signs(counts)
    print(dict(counts), flush=True)
    ctx.prec = 384
    H = Counter()
    for n in [3, 4, 5]:
        times = [arb(1) / d for d in {3: [4, 2, 1], 4: [2, 1], 5: [1]}[n]]
        check_su(n, times, H)
    print("PASS")


if __name__ == "__main__":
    main()
