"""Interval checks for threshold laws in su-thresholds.tex.

Run with Python 3.12 and python-flint 0.9.0. Inputs to the confluent
formulas are dyadic or integer throughout.
"""

from collections import Counter
from math import comb, factorial, prod

from flint import arb, arb_poly, arb_mat, ctx


def assert_same(x, y):
    assert (x - y).contains(0) and abs(x - y) < arb(2) ** -160, (x, y)


def delta(Y):
    return prod(arb(y - x) for j, y in enumerate(Y) for x in Y[:j] if x != y)


def row(d, ell, z, r):
    # Coefficient of h^r in the analytic row at z+h.
    z = arb(z)
    powers = [arb(1)]
    for _ in range(d):
        powers.append(powers[-1] * z)

    def entry(p, j):
        if j > p:
            return arb(0)
        return comb(p, j) * powers[p - j]

    return [entry(p, r) for p in range(d - ell)] + [
        (-z).exp()
        * sum(entry(q, j) * (-1) ** (r - j) / factorial(r - j) for j in range(r + 1))
        for q in range(ell)
    ]


def e(Y, ell):
    Y = sorted(Y)
    d = len(Y)
    mat = arb_mat([row(d, ell, z, Y[:i].count(z)) for i, z in enumerate(Y)])
    value = mat.det() * (-1) ** (ell * (d - ell)) / delta(Y)
    assert value > 0
    return value


def jet(Y, ell, s):
    # Remove all repeated factors at s before evaluating derivatives.
    d = len(Y) + 1
    fixed = [row(d, ell, z, Y[:i].count(z)) for i, z in enumerate(Y)]
    off = Y.count(s)
    num = [
        arb_mat(fixed + [row(d, ell, s, r + off)]).det()
        * (-1) ** (ell * (d - ell))
        / delta(Y)
        for r in range(4)
    ]
    den = prod([arb_poly([s - z, 1]) for z in Y if z != s], start=arb_poly([1]))
    out = []
    for r, value in enumerate(num):
        out.append((value - sum(out[i] * den[r - i] for i in range(r))) / den[0])
    return arb_poly(out)


def ratio(Y, D, a, s):
    h = jet(Y, a, s)
    f = jet(Y, a + 1, s) * (D[a - 1] / D[a])
    out = []
    for j in range(4):
        out.append((f[j] - sum(out[i] * h[j - i] for i in range(j))) / h[0])
    return [v * factorial(i) for i, v in enumerate(out)]


def cluster(Y, counts):
    k = len(Y)
    D = [e(Y, j) for j in range(k + 1)]
    q = [arb(0)] + [D[i - 1] * D[i + 1] / D[i] ** 2 for i in range(1, k)]
    pol = [arb_poly([1])]
    for a in range(1, k + 1):
        v = ratio(Y, D, a, 0)[0] - D[a] / D[a - 1] * e(Y + [0], a - 1) / e(Y + [0], a)
        p = pol[-1] * arb_poly([-v, 1])
        if a > 1:
            p += q[a - 1] * pol[-2]
        pol.append(p)
        for s in sorted(set([-5, 0, 4] + Y)):
            t, b, c, f = ratio(Y, D, a, s)
            h = e(Y + [s], a)
            put = D[a] / D[a - 1] * e(Y + [s], a - 1) / h
            assert_same(s + t - put, v)
            assert t > 0 and 0 < -b < 1 and c > 0 and 2 * b * f - 3 * c * c < 0
            assert_same(c, 2 * D[a - 1] * D[a] * e(Y + [s, s, s], a + 1) / h**3)
            assert_same(-b, D[a - 1] * e(Y + [s, s], a + 1) / h**2)
            counts["density jets"] += 1
        for size in (1, 2, 3, 4):
            x = list(range(-size, 0))
            y = list(range(0, size))
            vals = [e(Y + [t], a) for t in x + y]
            calls = [
                D[a - 1] / D[a] * e(Y + [t], a + 1) / f for t, f in zip(x + y, vals)
            ]
            m = arb_mat(
                [
                    [(calls[i] - calls[size + j]) / (v - u) for j, v in enumerate(y)]
                    for i, u in enumerate(x)
                ]
            )
            signed = m.det() * (-1) ** (size * (size - 1) // 2)
            target = (
                delta(x)
                * delta(y)
                * D[a - 1] ** size
                * D[a] ** (size - 1)
                * e(Y + x + y, a + size)
                / prod(vals)
            )
            assert signed > 0
            assert_same(signed, target)
            counts["divided-difference minors"] += 1
    exact = prod(arb_poly([-y, 1]) for y in Y)
    for i in range(k + 1):
        assert_same(exact[i], pol[-1][i])
    counts["spectra"] += 1


def algebra(counts):
    for k in range(1, 9):
        for Y in [[0] * k, [i - 2 for i in range(k)], [i // 2 - 1 for i in range(k)]]:
            cluster(Y, counts)
    cluster([-2, -2, -2, 0, 1, 1, 1, 1, 5], counts)


# Direct winding expansion, with polynomials indexed from -d to d.
# The common Gaussian row factor and the sine denominator cancel out.
# Taylor coefficients at repeated turns are taken BEFORE dividing.
def winding_matrix(X, U, s=None):
    d = len(U) + (s is not None)
    assert 2**16 <= X and d <= 7
    assert all(-8 <= u <= 7 * X // 8 for u in U)

    def entries(u, r):
        assert -8 <= u <= 7 * X // 8 and r <= 8
        matrix = []
        for h in (-1, 0, 1):
            t = u + X * h
            fac = arb(-X * h * (h - 1) // 2 - u * h).exp() * (-1) ** ((d - 1) * h)
            matrix.append(
                [
                    fac
                    * sum(
                        arb(comb(p, j) * t ** (p - j) * (-h) ** (r - j))
                        / factorial(r - j)
                        for j in range(min(p, r) + 1)
                    )
                    for p in range(d)
                ]
            )
        return [arb_poly(list(column)) for column in zip(*matrix)]

    def wedge(pol, columns):
        other = {}
        for mask, value in pol.items():
            for j, entry in enumerate(columns):
                flag = 1 << j
                if mask & flag:
                    continue
                term = value * entry
                if (mask >> j).bit_count() % 2:
                    term = -term
                ix = mask | flag
                other[ix] = other.get(ix, 0) + term
        return other

    pol = {0: arb_poly([1])}
    for i, u in enumerate(U):
        pol = wedge(pol, entries(u, U[:i].count(u)))
    if s is None:
        return [pol[(1 << d) - 1]]
    return [
        wedge(pol, entries(s, U.count(s) + j))[(1 << d) - 1]
        for j in range(4 if d == 2 else 3)
    ]


def error(X):
    # Sum of moduli of omitted terms with a (1+|label|) weight.
    return arb(0, arb(2) ** (-X // 4))


def tilted(X, mat, t, d):
    assert arb(X) ** -10 < t < arb(X) ** 10
    return {h: [p[h + d] * t**h for p in mat] for h in range(-d, d + 1)}


def zero(X, U, pol, a, counts):
    d = len(U)
    approx = pol[0][d + a - 1] / pol[0][d + a]
    left = (approx / 2).mid()
    right = (approx * 3 / 2).mid()
    eps = error(X)
    for t, h in [(left, a - 1), (right, a)]:
        values = tilted(X, pol, t, d)
        assert values[h][0] > sum(abs(c[0]) for j, c in values.items() if j != h) + eps

    def value(t):
        return (
            sum((-1) ** (a - 1 - j) * c[0] for j, c in tilted(X, pol, t, d).items())
            + eps
        )

    for _ in range(300):
        t = ((left + right) / 2).mid()
        v = value(t)
        if v > 0:
            left = t
        elif v < 0:
            right = t
        else:
            step = t * arb(2) ** -320
            left, right = t - step, t + step
            assert value(left) > 0 and value(right) < 0
            break
    counts["zero brackets"] += 1
    return left.union(right)


def pin(X, s, values):
    eps = error(X)
    return (sum(j * c[0] for j, c in values.items()) + eps) / (
        sum(c[0] for c in values.values()) + eps
    ) + arb(s) / X


def tail_jet(X, n, s, j, values, v, r=0):
    # Tilt at the original zero. For copies rescale before summing.
    eps = error(X)
    den = [value + eps for value in values[j]]
    num = []
    for i in range(3):
        top = arb(0)
        for h, coeff in values.items():
            if h <= j:
                continue
            z = (h + arb(s) / X - v + n * r) * coeff[i]
            if i:
                z += coeff[i - 1] / X
            top += z * arb(-X * r * (h - j - 1)).exp()
        num.append(top + eps * (2 + abs(v) + n * r))
    out = []
    for i in range(3):
        out.append(
            (num[i] - sum(out[i - h] * den[h] for h in range(1, i + 1))) / den[0]
        )
    return [u * (X * factorial(h)) / (1 + n * r) for h, u in enumerate(out)]


def close_to(x, target, tol):
    assert x.is_finite() and abs(x - target) < tol * (1 + abs(target)), (x, target, tol)


def finite(X, Y, outside, counts):
    U = Y + outside
    n = len(U) + 1
    k = len(Y)
    D = [e(Y, i) for i in range(k + 1)]
    C = prod((arb(X) - w) / w for w in outside)
    mat = winding_matrix(X, U)
    roots = [zero(X, U, mat, a, counts) for a in range(1, k + 1)]
    tol = arb(500) / X
    probes = sorted(set([-3, 0, 4] + Y))
    jets = {s: winding_matrix(X, U, s) for s in probes + [X // 4, X // 2]}
    for a, t in enumerate(roots, 1):
        close_to(t * C * arb(X) ** (k + 1 - 2 * a) * D[a] / D[a - 1], 1, tol)
        v = pin(X, 0, tilted(X, jets[0], t, n))
        nu = ratio(Y, D, a, 0)[0] - D[a] / D[a - 1] * e(Y + [0], a - 1) / e(Y + [0], a)
        close_to(X * (v - a), nu, tol)
        q = D[a - 1] * D[a + 1] / D[a] ** 2 if a < k else arb(0)
        if a < k:
            close_to(X**2 * t / roots[a], q, tol)
        for s in probes:
            values = tilted(X, jets[s], t, n)
            assert_same(v, pin(X, s, values))
            target = ratio(Y, D, a, s)
            for r in (0, 1, 9):
                vals = tail_jet(X, n, s, a, values, v, r)
                assert vals[0] > 0 and vals[1] < 0 and vals[2] > 0
                for w, limit in zip(vals, target):
                    close_to(w, limit, tol)
                counts["call jets and copies"] += 1
            if a < k:
                extra = tail_jet(X, n, s, a + 1, values, v)
                for w, limit in zip(extra, ratio(Y, D, a + 1, s)):
                    close_to(X**2 * w, 2 * q * limit, tol)
                counts["atom profiles"] += 1
        for s in (X // 4, X // 2):
            values = tilted(X, jets[s], t, n)
            assert_same(v, pin(X, s, values))
            z = arb(s) / X
            vals = tail_jet(X, n, s, a, values, v)
            for h, goal in enumerate([1 / z - z, -1 / z**2 - 1, 2 / z**3]):
                close_to(X ** (1 + h) * vals[h], q * goal, tol)
            counts["gap jets"] += 1


def isolated(counts):
    X = 2**32
    for d in (8, 12, 24, 48, 96):
        mat = winding_matrix(X, [0, d])
        u, w = [zero(X, [0, d], mat, a, counts) for a in (1, 2)]
        val = arb(X) ** 2 * u / w
        close_to(val * arb(d).exp() / d**2, 1, arb(1) / 500)
        counts["isolated examples"] += 1


def peaks(counts):
    for X in (2**16, 2**24):
        for s in (-2, -1, 1, 2):
            mat = winding_matrix(X, [0], s)
            eps = error(X)
            den = [p[3] + eps for p in mat]
            out = []
            for i, p in enumerate(mat):
                out.append(
                    (p[4] + eps - sum(out[i - h] * den[h] for h in range(1, i + 1)))
                    / den[0]
                )
            # e^(X/2) C_1(1+s/X)=H_2/H_1, with H stripped coefficients.
            assert s * out[3] < 0
            counts["third derivative signs"] += 1


def logistic(R):
    if R == 0:
        return [arb(1) / 6, arb(0), -arb(1) / 30]
    a = R.coth()
    b = a**2 - 1
    g = R * a - 1
    gp = a - R * b
    gpp = 2 * b * g
    bp = -2 * a * b
    bpp = 4 * a * a * b + 2 * b**2
    return [b * g / 2, (bp * g + b * gp) / 4, (bpp * g + 2 * bp * gp + b * gpp) / 8]


def long_time(counts):
    # SU(2), retained turn zero. In the scaled coordinate the
    # nonconstant heat harmonics contribute less than exp(-10/X).
    for M in (32, 64):
        alpha = arb(1) / M**2
        X = 4 * alpha
        eps = arb(0, (-10 / X).exp() + arb(-250).exp())
        for t in (0, 1, 2, 4, 8, 16, 20, 32):
            R = arb(t) / 4
            goal = logistic(R)
            terms = [arb(0) for _ in range(3)]
            for h in range(1, 28 * M + 1):
                w = 2 * h * (-alpha * h * h - 2 * R * h).exp()
                f = alpha * h * h + R * h - 1
                for j in range(3):
                    terms[j] += w * (f - arb(j) / 2) * (-h) ** j
            for j, target in enumerate(goal):
                close_to(terms[j] + eps, target, X)
            assert terms[0] + eps > 0
            if t:
                assert terms[1] + eps < 0
            else:
                assert (terms[1] + eps).contains(0)
                assert terms[2] + eps < 0
            counts["long-time jets"] += 1


def log_gradient(Y, s):
    # Companion matrices for H and H*(z-s). The upper right block
    # of an exponential gives the directional derivative.
    k = len(Y)
    points = Y + [s] if s is not None else Y
    d = len(points)
    H = prod(arb_poly([-t, 1]) for t in points)
    direction = arb_poly([-s, 1]) if s is not None else arb_poly([1])
    out = [[] for _ in range(d + 1)]
    for h in range(k):
        B = arb_mat(2 * d, 2 * d)
        for i in range(d):
            B[i, d - 1] = B[i + d, 2 * d - 1] = H[i]
            if i >= h:
                B[i, 2 * d - 1] = direction[i - h]
            if i:
                B[i, i - 1] = B[i + d, i + d - 1] = -1
        Q = B.exp()
        out[0].append(arb(0))
        for ell in range(1, d + 1):

            def block(j):
                return arb_mat(
                    [[Q[i, p + j] for p in range(ell)] for i in range(d - ell, d)]
                )

            A = block(0)
            assert_same(A.det() * (-1) ** (ell * (d - ell)), e(points, ell))
            var = A.inv() * block(d)
            out[ell].append(sum(var[j, j] for j in range(ell)))
    return out


def jacobians(counts):
    for k in range(1, 7):
        for Y in [[0] * k, [j // 2 - 1 for j in range(k)]]:
            G = log_gradient(Y, None)
            F = [log_gradient(Y, s) for s in range(-k // 2, -k // 2 + k)]
            for a in range(1, k + 1):
                B = arb_mat(
                    [
                        [
                            G[a - 1][h] - G[a][h] + f[a + 1][h] - f[a][h]
                            for h in range(k)
                        ]
                        for f in F
                    ]
                )
                assert abs(B.det()) > 0
                counts["call Jacobians"] += 1


def main():
    ctx.prec = 720
    counts = Counter()
    algebra(counts)
    jacobians(counts)
    for X in (2**16, 2**24):
        for Y, outside in [
            ([0], []),
            ([0, 0], []),
            ([-1, 0, 3], []),
            ([0, 0, 0, 0], []),
            ([-2, -2, 0, 3, 3], []),
            ([0, 0, 0, 0, 0, 0], []),
            ([0], [X // 8, 7 * X // 8]),
            ([-1, 0, 2], [3 * X // 8, 3 * X // 8]),
            ([-2, -2, 1, 2], [X // 8, 5 * X // 8]),
        ]:
            finite(X, Y, outside, counts)
    isolated(counts)
    peaks(counts)
    long_time(counts)
    for name, n in sorted(counts.items()):
        print(f"{name}: {n}")
    print("PASS")


if __name__ == "__main__":
    main()
