"""Independent checks for the winding transition, Python 3.12 and python-flint 0.9.0.

Fix s and a label first. Enclose the two moment equations by a contraction
and compare the predicted log zero with signs of the finite determinant.
All labels in a half period are required, so zero counting checks indexing.
"""

import re
from pathlib import Path

import sympy as sym
from flint import arb, arb_mat, ctx

from edge_fourier import cut


def symbolic():
    V, d, A, B, a = sym.symbols("V d A B a", nonzero=True)
    dd = -6 * V**2 + A * V + B
    ddd = (-12 * V + A) * d
    vdot = -(V**2) - dd / 2 + d**2 / (2 * V)
    ddot = -3 * V * d - ddd / 2 + d * dd / (2 * V)
    expr = sym.cancel((V * ddot - d * vdot) / (2 * V**2) + a * (-d / (4 * V**3)))
    assert (
        sym.expand(
            sym.cancel(4 * V**3 * expr / d).subs(
                d**2, -4 * V**3 + A * V**2 + 2 * B * V - a
            )
        )
        == 0
    )
    # Degree-one Taylor coefficient in the nome at fixed mean v/2
    v = sym.symbols("v")
    y = sym.symbols("y")
    u0 = sym.tanh(y / 2) / 2
    V0 = sym.diff(u0, y)
    y1 = sym.simplify(-2 * sym.sinh(y) / V0)
    assert sym.simplify(y1 + 8 * sym.sinh(y) * sym.cosh(y / 2) ** 2) == 0
    assert (
        sym.simplify(
            (-y1)
            .rewrite(sym.exp)
            .subs(sym.exp(y / 2), sym.sqrt((1 + v) / (1 - v)))
            .subs(sym.exp(y), (1 + v) / (1 - v))
            - 16 * v / (1 - v**2) ** 2
        )
        == 0
    )


def moments(g, y, order=5):
    # For omitted +/-m the successive ratio for each absolute moment
    # through 'order' is <= exp(order/m - g*(m+1/2) + |y|).
    assert g > 0
    m = arb(1) / 2
    a = [arb(0) for _ in range(order + 1)]
    while True:
        e = (-g * m * m / 2 + m * y).exp()
        d = (-g * m * m / 2 - m * y).exp()
        t = arb(1)
        for k in range(order + 1):
            a[k] += (e - d if k % 2 else e + d) * t
            t *= m
        m += 1
        if g * (m + arb(1) / 2) - abs(y) - order / m > 1:
            tail = 4 * m**order * (-g * m * m / 2 + m * abs(y)).exp()
            if tail < arb(2) ** -180:
                break
    a = [x + arb(0, tail.upper()) for x in a]
    return [x / a[0] for x in a]


def eq(g, y, p, s):
    a = moments(g, y)
    var = a[2] - a[1] ** 2
    cov = a[3] - a[1] * a[2]
    f = [var - 1 / (2 * s), cov - 2 * p * var]
    jac = []
    for k, c in ((2, -arb(1) / 2), (1, arb(1))):
        d = [c * (a[r + k] - a[r] * a[k]) for r in range(4)]
        dv = d[2] - 2 * a[1] * d[1]
        dc = d[3] - d[1] * a[2] - a[1] * d[2]
        jac.append([dv, dc - 2 * p * dv])
    return f, jac


def solve(p, s, *, return_tilt=False):
    if s < 2:
        g, y = 2 * s, 2 * s * p
    else:
        g, y = (4 * s * s / (p * (1 - p))).log(), (2 * s / (1 - p)).log()
    for _ in range(20):
        f, ((a, c), (b, d)) = eq(g, y, p, s)
        z = a * d - b * c
        dg, dy = (d * f[0] - b * f[1]) / z, (-c * f[0] + a * f[1]) / z
        if max(abs(dg), abs(dy)) < arb(2) ** -106:
            break
        g, y = (g - dg).mid(), (y - dy).mid()
    else:
        raise AssertionError((s, p))
    # For an inverse A of the point Jacobian, show x -> x-A F(x)
    # contracts a closed infinity-norm ball into itself.
    r = arb(0, arb(2) ** -85)
    g, y = g + r, y + r
    _, ((aa, cc), (bb, dd)) = eq(g, y, p, s)
    assert (abs(z - d * aa + b * cc) + abs(d * bb - b * dd)) / abs(z) < arb(1) / 2
    assert (abs(-c * aa + a * cc) + abs(z + c * bb - a * dd)) / abs(z) < arb(1) / 2
    assert 0 < y and 2 * y < g
    x = p * g + 2 * s * moments(g, y)[1] - y
    return (g, x, y) if return_tilt else (g, x)


def plot_check():
    # Verify the coordinates saved in Figure 1 against ball evaluations.
    ctx.prec = 240
    src = (Path(__file__).resolve().parents[1] / "paper/winding-limit.tex").read_text(
        encoding="utf8"
    )
    plots = re.findall(r"plot coordinates \{([^}]*)\}", src)
    assert len(plots) == 8
    count = 0
    tol = arb(51) / 10**7
    for j, series in enumerate(plots):
        s = arb((1, 2, 3, 6)[j % 4])
        if j >= 4:
            g, _ = solve(1 / arb.pi(), s)
        for u, w in re.findall(r"\(([0-9.]+),([0-9.]+)\)", series):
            X, Y = arb(u), arb(w)
            if j < 4:
                # Label is the exact parameter of each left-panel node.
                k = round(float(Y) * 100000)
                if k > 50000:
                    X, k = 1 - X, 100000 - k
                if not k:
                    if s <= 2 or X < tol:
                        exact = arb(0)
                    else:
                        delta = (1 - 2 / s).sqrt()
                        exact = (s * delta - ((1 + delta) / (1 - delta)).log()) / (
                            2 * s
                        )
                elif k == 50000:
                    exact = arb(1) / 2
                else:
                    exact = solve(arb(k) / 100000, s)[1] / (2 * s)
                assert abs(X - exact) < tol
            else:
                # For integer j, shift to the 1/2 lattice, tilt by g*(a+1/2).
                a = moments(g, g * (X + arb(1) / 2))
                assert abs(Y - a[2] + a[1] ** 2) < tol
            count += 1
    assert count == 316, count
    print("enclosed plot nodes", count)


def parity_check():
    ctx.prec = 256
    count = 0
    for d in range(1, 10):
        for z in (2, 3, 4, 6, 10):
            g = arb(z)
            total = arb(0)
            for k in range(d):
                # Translate from integers to the half-integer lattice.
                a = arb(k) / d
                m = moments(g, g * (a - arb(1) / 2))
                # At zero tilt the odd moment ball contains zero. Use a product
                # to avoid the generic real-power evaluation across zero.
                total += m[2] - m[1] * m[1]
            assert (-1) ** d * (total / d - 1 / g) > 0
            count += 1
    print("certified parity comparisons", count)


def determinant(n, t):
    # [y^r](ell+y)^k exp(-2T ell y), using a two-term recurrence in k.
    # The discarded lift estimate is from edge_fourier.cut since |x|<=T.
    last, tail = cut(n, t)
    pieces = []
    for ell in range(-last, last + 1):
        a = [arb(1)]
        for r in range(1, n):
            a.append(-2 * t * ell * a[-1] / r)
        rows = []
        for k in range(n):
            rows.append(a)
            a = [ell * a[0]] + [ell * a[r] + a[r - 1] for r in range(1, n)]
        pieces.append((ell, arb_mat(rows)))
    rem = arb_mat(n, n, [tail] * (n * n))

    def value(x):
        assert abs(x) < t
        mat = rem
        for ell, block in pieces:
            mat = mat + block * (
                (ell * x - ell * ell * t).exp() * ((-1) ** (n * ell % 2))
            )
        return mat.det()

    return value


def check(n, s1, s2):
    ctx.prec = 14 * n + 220
    s = arb(s1) / s2
    value = determinant(n, n * s)
    prev = arb(0)
    err = []
    for i in range(n // 2):
        p = arb(2 * i + 1) / (2 * n)
        g, x = solve(p, s)
        z = (n * x).mid()
        assert abs(z - n * x) < arb(2) ** -50
        eps = arb(1) / (8 * (i + 1)) - arb(2) ** -48
        assert z - eps > prev, (n, i, s, z)
        a = value(z - eps) * (-1) ** i
        b = value(z + eps) * (-1) ** i
        assert a > 0 and b < 0, (n, i, s, a, b)
        prev = z + eps
        err.append(i)
    print(n, s1, s2, "certified brackets", len(err), flush=True)
    return len(err)


if __name__ == "__main__":
    symbolic()
    plot_check()
    parity_check()
    count = 0
    for n in (8, 16, 32, 64, 96):
        for u, v in ((1, 1), (3, 2), (19, 10), (2, 1), (21, 10), (3, 1), (7, 1)):
            count += check(n, u, v)
    print("total positive half-period brackets", count)
