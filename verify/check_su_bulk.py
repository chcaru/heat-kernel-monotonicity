"""Checks for the first correction to heat on central edges, Python 3.12.

Run from the project root with python-flint 0.9.0 and SymPy.
Numerical bounds use ball arithmetic, except for printed timings.
Newton iteration only proposes centers. Tests use signs on the
two ends and derivative intervals on the entire bracket.
"""

from time import perf_counter

import sympy as sy
from flint import acb, arb, ctx
from check_winding_limit import eq, moments, solve
from edge_fourier import coefficient, euler, tables
from check_su_motion import signs


def identities():
    u, V, r, a, A, K, gp, vp, M, k = sy.symbols("u V r a A K gp vp M k")
    P = u + r
    S = 1 / (2 * V)
    yp = P * gp + S * vp
    V_y = 2 * V * r
    V_yy = -6 * V**2 + A * V + 12 * K
    cov3 = 3 * u**2 + 3 * u * V_y / V + 3 * V + V_yy / V
    L = (
        S * vp / 2
        + K * gp / V
        - P * (yp - gp / 2)
        + gp * (cov3 / 6 - sy.Rational(1, 24))
    )
    C = (a * S * S - P * P) / 2 + (A - 1) / 24
    expr = sy.expand(L - yp / 2 - C * gp + P * S * vp)
    assert sy.cancel(expr.subs(r**2, -V + A / 4 + 6 * K / V - a / (4 * V**2))) == 0
    co = k * L + yp * k * (k - 1) / 2 - gp * k * (k**2 - 1) / 6
    du = sy.expand(co.subs(k, M + sy.S.Half))
    assert (
        sy.cancel(
            du.coeff(M)
            + du.coeff(M, 2) * 2 * P
            + du.coeff(M, 3) * cov3
            - (vp / 4 + K * gp) / V
        )
        == 0
    )
    print("elliptic simplification and fixed mean OK")


def spectral_check():
    ctx.prec = 144
    # For g<=1/4 write V=(1-B)/g by Poisson summation, z=2*pi^2/g.
    # B=2*z*M2/M0 with signed or unsigned moments of exp(-z*k^2).
    # |Mj-1_{j=0}|<=3*exp(-z) for j=0,2,4. In g B'=-z B_z
    # use M2'=-M4. For z>=78 all z^j exp(-z), j<=2, decrease.
    a = 3 * arb(-78).exp()
    b = 156 * a / (1 - a)
    b1 = b + 2 * 78**2 * (a / (1 - a) + (a / (1 - a)) ** 2)
    eps = (b + b * b + b1) / (2 * (1 - b) ** 2)
    assert eps < arb(10) ** -27
    sg = arb(1) / 2 + arb(0, eps.upper())
    init = sg * sg / 4
    # Put x=exp(-g/2). In the integer law remove a power x from
    # each nonconstant moment sum, and x^2 for the half-integer law.
    # For |x|<=.93 the terms beginning at l=48 are bounded by
    # 2*(l+1)^4*.93^(l*l-2) with consecutive ratio below 1/2.
    r = arb(93) / 100
    assert (arb(50) / 49) ** 4 * r**97 < arb(1) / 2
    e = arb(0, (4 * 49**4 * r ** (48**2 - 2)).upper())
    tail = acb(e, e)

    def law(x, half):
        a = 1 + tail
        b = c = tail
        for index in range(1, 48):
            k = index * (index + half)
            z = (2 - half) * x ** (k - 1 - half)
            a += z * x ** (1 + half)
            b += k * z
            c += k * k * z
        den = b if not half else a / 4 + x * x * b
        return (a * c - x ** (1 + half) * b * b) / (4 * den * den)

    def f(x, analytic):
        if not abs(x) < r:
            return acb(arb("nan"))
        y = law(x, 1)
        return 2 * y * (law(x, 0) if mixed else x**3 * y)

    for mixed in (False, True):
        val = init + acb.integral(
            f, 0, (-arb(1) / 8).exp(), abs_tol=arb(2) ** -90, rel_tol=arb(2) ** -90
        )
        exact = arb.pi() ** 2 / 4 - 1 if mixed else arb.pi() ** 2 / 12
        assert abs(val - exact) < arb(10) ** -23, (mixed, val)
        print("spectral check", mixed, val.real.str(24), flush=True)


def theta(p, s):
    g, _, y = solve(p, s, return_tilt=True)
    _, ((a, c), (bb, d)) = eq(g, y, p, s)
    z = 2 * s * s * (a * d - bb * c)
    gs, ys = -d / z, c / z
    rate = (ys - p * gs) / (2 * s)
    w = moments(g, arb(0), 2)
    S = 1 / (2 * w[2])
    return moments(g, y)[1], rate, S


def at(n, t, tab, j, D):
    m = n - 1
    row = euler(coefficient(n, t, D, j, tab), t)
    h = (row[3] * row[1] - row[0] * row[4]) / (2 * t * row[0] ** 2)
    f, g = signs(row, 0)
    hd = -f / (2 * t * row[0] ** 3)
    hs = (m * g) / (2 * t * t * row[0] ** 3)
    val = -row[3] / (2 * m * row[0]) + arb.pi() * D.cot_pi() / 2
    Id = ((row[3] / row[0]) ** 2 - row[6] / row[0]) / (2 * m) - arb.pi() ** 2 / (
        2 * D.sin_pi() ** 2
    )
    assert hd < 0 and Id < 0, (n, t, j, D.str(9), hd.str(9), Id.str(9))
    return h, hd, val, Id, hs


def locate(n, fun, guess, p, r):
    x = guess.mid()
    top = arb(1) / 2
    for _ in range(32):
        a = fun(x)
        y = x - (a[r] / a[r + 1]).mid()
        if y <= p:
            y = (x + p) / 2
        if y >= top:
            y = (x + top) / 2
        if (
            abs(y - x) < arb(2) ** -(10 * n + 110)
            or abs(y - x) < arb(2) ** -(7 * n + 90)
            and x > arb("0.125")
        ):
            break
        x = y.mid()
    else:
        raise AssertionError((n, p, x))
    e = arb(2) ** -(10 * n + 96 if x <= arb("0.125") else 7 * n + 72)
    lo, hi = x - e, x + e
    assert fun(lo)[r] > 0 and fun(hi)[r] < 0
    root = lo.union(hi)
    z = fun(root)
    if r == 0:
        assert z[2] < 0 and z[4] > 0, (n, p, z)
        vel = -z[4] / z[1]
    else:
        assert z[0] > 0
        vel = -z[0] / z[3]
    assert p < root < top
    return root, vel


def check(n, s):
    m = n - 1
    ctx.prec = (48 if n >= 48 and s == 8 else 40 if n >= 48 else 36) * n + 320
    t = m * s
    tau = 2 / s if s > 4 else (arb(1) / 3 if s > 3 else arb(1) / 2)
    tab = tables(n, t, tilt=tau)
    last = arb(0)
    prev = arb(0)
    ratios = []
    for j in range(1, (m + 1) // 2):
        p = arb(j) / m
        ep, velocity, delay = theta(p, s)

        def fun(x):
            return at(n, t, tab, j, x)

        e, ve = locate(n, fun, ep, p, 0)
        d, vd = locate(n, fun, (p + e) / 2, p, 2)
        assert prev < d < e < ep < arb(1) / 2 and last < e
        assert ve > 0 and vd > 0
        prev, last = d, e
        q = m * (ep - e) / (velocity * delay)
        assert arb(2) / 5 < q < arb(3) / 2, (n, s, j, q.str(10))
        ratios.append(q)
    return ratios


def main():
    identities()
    spectral_check()
    # Entries in Table 1, in units of 1/10000.
    tab = {
        8: (4727, 8322, 10688, 11602),
        16: (6760, 9346, 10466, 10662),
        32: (8188, 9726, 10246, 10305),
    }
    cols = (3, 6, 8, 16)
    count = 0
    for n in (8, 9, 16, 17, 24, 32, 33, 48, 64):
        for s in map(arb, ("0.75", "1.5", "2", "2.5", "4", "8")):
            start = perf_counter()
            row = check(n, s)
            for ix, t in enumerate(cols):
                if n in tab and 4 * s == t:
                    assert abs(10000 * row[-1] - tab[n][ix]) < arb(1) / 2
            count += len(row)
            print(
                n,
                s.str(4),
                row[0].str(11),
                row[-1].str(11),
                len(row),
                "pairs, seconds",
                round(perf_counter() - start, 1),
                flush=True,
            )
    assert count == 690
    print(count, "pairs of root and velocity enclosures")


if __name__ == "__main__":
    main()
