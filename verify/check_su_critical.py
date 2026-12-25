"""Critical motion on the central edges of SU(n), Python 3.12.

The boundary-value solver proposes values and derivatives only.
A continuous residual and comparison principle certify the values used.
Heat uses interval coefficient extraction at independent brackets.
"""

from pathlib import Path
import re

import numpy as np
import sympy as sy
from scipy.integrate import solve_bvp
from flint import arb, arb_poly, ctx

from check_su_bulk import at, locate
from edge_fourier import tables


def local():
    u, v, d = sy.symbols("u v d")
    x = u / 2 - d
    y = v / 2 - d

    def ratio(s):
        return (1 + 2 * s) / (1 - 2 * s)

    q = (sy.Rational(3, 2) - x) * ratio(y) + (sy.Rational(3, 2) + y) * ratio(-x)
    origin = {u: 0, v: 0, d: 0}
    assert q.diff(d).subs(origin) == 0
    assert q.diff(d, 2).subs(origin) == 32
    assert q.diff(d, u).subs(origin) == q.diff(d, v).subs(origin) == -8


def propose(i):
    alpha = i + 0.5
    left, right = -64, 64
    nodes = np.linspace(left, right, 513)

    def fun(t, y):
        return np.array([y[1], 2 * y[0] ** 3 - t * y[0] - alpha])

    def bc(a, b):
        return np.array(
            [a[0] + alpha / left, b[0] - (right / 2) ** 0.5 - alpha / (2 * right)]
        )

    y = np.maximum(nodes, 0) ** 0.5 / 2**0.5 + alpha ** (1 / 3)
    for _ in range(20):
        y -= (2 * y**3 - nodes * y - alpha) / (6 * y * y - nodes)
    yp = y / (6 * y * y - nodes)
    sol = solve_bvp(fun, bc, nodes, np.array([y, yp]), tol=2e-11, max_nodes=60000)
    assert sol.success, (i, sol.message)
    return sol.sol(nodes)


def piece(alpha, t, d, c0, c1, z0, z1):
    c0, c1, z0, z1 = map(arb, (c0, c1, z0, z1))
    c = [arb(c0), arb(c1)]
    p = arb_poly(c)
    for k in range(22):
        p2 = p * p
        r = (2 * (p2 * p)[k] - t * c[k] - (c[k - 1] if k else alpha)) / (
            (k + 1) * (k + 2)
        )
        c.append(r)
        p = arb_poly(c)
    y = z0 - p(d)
    v = d * (z1 - p.derivative()(d))
    p += arb_poly([0, 0, (3 * y - v) / d**2, (v - 2 * y) / d**3])
    R = (
        p.derivative().derivative()
        - 2 * p * p * p
        + arb_poly([t, 1]) * p
        + arb_poly([alpha])
    )

    def bound(poly):
        return sum(abs(a) * d**j for j, a in enumerate(poly))

    low = p[0] - bound(p - p[0])
    assert low > 0 and p[0] + bound(p - p[0]) < 10
    if t + d > -arb(1) / 4:
        assert low > arb("0.354")
    assert bound(R) < arb(10) ** -9


def certify(i):
    # At the knots fix both value and derivative. In each cell use a
    # Taylor polynomial with cubic correction meeting the right jets.
    # piece() evaluates enclosures of the exact real polynomial operations.
    vals = propose(i)
    assert np.isfinite(vals).all()
    for k in range(512):
        piece(
            arb(2 * i + 1) / 2,
            arb(k - 256) / 4,
            arb(1) / 4,
            *vals[:, k],
            *vals[:, k + 1],
        )
    # The coefficient in the difference equation is in [1/4,664].
    # The comparison bound is for |tau|<=4, the derivative bound for
    # |tau|<=3. See the endpoint estimate in the paper.
    err = arb(4) / 10**9 + 40 * arb(-30).exp()
    assert err < arb(10) ** -8
    der = 16 * err + (664 * err + arb(10) ** -9) / 32
    assert der < arb(2) / 10**7
    print("enclosed solution", i, "in 512 intervals", flush=True)
    return [(arb(float(x), err.upper()), arb(float(y), der.upper())) for x, y in vals.T]


def predicted(curves, j, tau):
    l0, r0 = curves[j - 1][256 + 4 * tau]
    l1, r1 = curves[j][256 + 4 * tau]
    return (l0 + l1) / 4, (r0 + r1) / 4


def plot_data(curves):
    source = (
        Path(__file__).resolve().parents[1] / "paper" / "su-critical.tex"
    ).read_text(encoding="utf8")
    data = []
    for block in re.findall(r"coordinates \{([^}]+)\}", source):
        data.append(
            [
                (arb(x), arb(y))
                for x, y in re.findall(r"\(([-0-9.]+),([0-9.]+)\)", block)
            ]
        )
    assert [len(x) for x in data] == [25, 25, 25, 3, 3, 3] * 2
    for panel in range(2):
        for j in (1, 2, 3):
            for k, (x, y) in enumerate(data[6 * panel + j - 1]):
                assert 4 * x == k - 12
                value = (curves[j - 1][244 + k][panel] + curves[j][244 + k][panel]) / 4
                assert abs(y - value) < arb(2) / 10**7
    print("150 critical curve coordinates", flush=True)
    return data


def finite(curves, M, tau, data):
    m = M**3
    n = m + 1
    ctx.prec = 29 * n + 300
    t = arb(2 * m + tau * M)
    tab = tables(n, t, tilt=arb(1))
    for j in range(1, 4):
        p = arb(j) / m

        def fun(x):
            return at(n, t, tab, j, x)

        a, b = predicted(curves, j, tau)
        assert a > 0 and b > 0
        ep, vp = a / M, b * M
        dp, up = 12 * p / arb.pi() ** 2, 6 * p / arb.pi() ** 2
        e, ve = locate(n, fun, min(arb("0.49"), ep), p, 0)
        d, vd = locate(n, fun, min((p + e) / 2, dp), p, 2)
        if M == 4:
            for panel, value in enumerate((M * e, ve / M)):
                x, y = data[6 * panel + 2 + j][1 + tau // 3]
                assert x == tau and abs(y - value) < arb(51) / 10**9
        assert p < d < e < arb(1) / 2
        assert abs(e / ep - 1) < arb(1) / 3
        assert abs(ve / vp - 1) < arb(2) / 5
        assert abs(d / dp - 1) < arb(1) / 5
        assert arb(1) / 4 < vd / up < arb(5) / 4
        print(
            n, tau, j, *[x.str(10) for x in (M * e, ve / M, d / p, vd / p)], flush=True
        )


def main():
    local()
    ctx.prec = 160
    curves = [certify(i) for i in range(4)]
    data = plot_data(curves)
    for tau in (-3, 0, 3):
        for j in range(1, 4):
            y, v = predicted(curves, j, tau)
            print("critical", tau, j, y.str(9), v.str(8), flush=True)
    for M in (3, 4):
        for tau in (0, -3, 3):
            finite(curves, M, tau, data)


if __name__ == "__main__":
    main()
