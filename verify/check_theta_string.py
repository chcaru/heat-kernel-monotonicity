"""Rigorous comparisons for the theta spectral transform (python-flint 0.9.0).

The ODE is evaluated by power series with nonnegative coefficients, with
both tails controlled by the recurrences. The spectral value is evaluated
by digamma or by the classical sine and cosine integrals. These enclosures
are independent. For the regular solution we also enclose a periodic
trapezoidal rule on the theta ratio, and check the conical-function case.
"""

import re
from pathlib import Path

from flint import arb, acb, ctx


def angle(d):
    # The angle in radians is pi*d[0]/d[1], with an exact limiting version.
    return arb.pi() * d[0] / d[1]


def sinc(m, d):
    if not d[0]:
        return arb(m)
    return (arb(m * d[0]) / d[1]).sin_pi() / angle(d)


def density(d, N):
    a = [arb(0) for _ in range(N + 1)]
    for m in range(1, N + 1):
        c = sinc(m, d)
        for j in range(1, N // m + 1):
            a[m * j] += (4 * j**3) * (c * c)
    return a


def series(z, a):
    # U=R(g,-z^2), P=gU+D, U(infinity)=1 and P-g -> 0.
    U, D = [arb(1)], [arb(0)]
    z2 = z * z
    for m in range(1, len(a)):
        U.append(z2 * sum(a[j] * U[m - j] for j in range(1, m + 1)) / (m * m))
        D.append(
            (z2 * sum(a[j] * D[m - j] for j in range(1, m + 1)) + 2 * m * U[m])
            / (m * m)
        )
    return U, D


def evaluate(g, z, a, U, D):
    q = (-g).exp()
    N = len(a) - 1
    # a_m <= 4*m^4 by |sin(m*alpha)|<=m*alpha. Bound the
    # exact nonnegative tail by a decreasing geometric ratio.
    ratio = q * (arb(N + 2) / (N + 1)) ** 4
    assert ratio < 1
    rem = 4 * (N + 1) ** 4 * q ** (N + 1) / (1 - ratio)
    pw = [q**j for j in range(N + 1)]

    def at(co, power):
        return sum(c * t * (j**power) for j, (c, t) in enumerate(zip(co, pw)))

    A = at(a, 0) + arb(0, rem.upper())
    B = z * z * A
    den = (N + 1) ** 2 - B
    assert den > 0
    u, d = at(U, 0), at(D, 0)
    r = B * u - at(U, 2)
    tail = abs(r) / den
    first = (abs(r) + B * tail) / (N + 1)
    tailD = (abs(B * d + 2 * at(U, 1) - at(D, 2)) + 2 * first) / den
    return u + arb(0, tail.upper()), d + arb(0, tailD.upper())


def spectral(d, z):
    if d[0]:
        return (
            4
            * sum(
                (arb(m * d[0]) / d[1]).sin_pi() ** 2
                * (((m + z / angle(d)) / d[1]).digamma() - (arb(m) / d[1]).digamma())
                for m in range(1, d[1])
            )
            / d[1]
        )
    x = 2 * z
    return 2 * (
        arb.const_euler()
        + x.log()
        - x.cos() * x.ci()
        - x.sin() * (x.si() - arb.pi() / 2)
    )


def theta(d, g):
    # Truncated Fourier series for the horizontal coordinate, followed by
    # a periodic trapezoidal rule with a complex-strip error estimate.
    n, N = 320, 120
    r = (-g / 2).exp()
    s0 = (-g / 4).exp()
    coeff = [
        4 * (-1) ** m * sinc(m, d) * r**m / (m * (1 - r ** (2 * m)))
        for m in range(1, N + 1)
    ]
    tail = 4 * r ** (N + 1) / ((1 - r) * (1 - r * r))
    bound = 4 * s0 / ((1 - r * r) * (1 - s0))
    sine = [(arb(2 * j) / n).sin_pi() for j in range(n)]
    grid = [
        sum(a * sine[j * m % n] for m, a in enumerate(coeff, 1)) + arb(0, tail.upper())
        for j in range(n)
    ]

    def scalar(z, negative):
        error = 2 * (z * bound).exp() / ((n * g / 4).exp() - 1)
        use = arb.cosh if negative else arb.cos
        return sum(use(z * x) for x in grid) / n + arb(0, error.upper())

    return scalar, abs(grid[n // 4])


def conical(g, ev, L, z, half_pi):
    arg = acb((arb.pi() * L).cosh())
    for negative in (True, False):
        nu = -acb(1) / 2 + (z if negative else acb(0, z)) / arb.pi()
        if negative and half_pi:
            nu = acb(0)  # z=pi/2 gives exact degree zero
        mf = arg.legendre_p(nu) / arg.legendre_p(-acb(1) / 2)
        assert mf.imag.contains(0)
        value = ev(z, negative)
        assert value.overlaps(mf.real) and abs(value - mf.real) < arb(2) ** -78, (
            g,
            z,
            mf,
            value,
        )


def figure():
    path = Path(__file__).resolve().parents[1] / "paper/theta-string.tex"
    curves = re.findall(
        r"plot\[smooth\] coordinates \{([^}]+)\}", path.read_text(encoding="utf8")
    )
    assert len(curves) == 4
    alpha = arb.pi() / 3
    half = arb(1) / 2

    def pair(y):
        # g=4 and Re y in [0,2]. At omitted |m|>=10.5 bound
        # m^k exp(-2*m^2+2*|m|), k=0,1, on both tails by 2^-250.
        error = arb(0, arb(2) ** -250)
        F = acb(error, error)
        G = acb(error, error)
        for j in range(-10, 10):
            m = arb(j) + half
            t = (-2 * m * m + m * y).exp()
            F += t
            G += m * t
        return F, G

    def slit(x, t):
        num, dp = pair(acb(x, t + alpha))
        den, dm = pair(acb(x, t - alpha))
        return (num / den).log() / alpha, (dm / den - dp / num).imag / alpha

    nodes = 0
    for m, curve in zip((3, 6, 10, 14), curves):
        coords = re.findall(r"\(([-0-9.]+),([0-9.]+)\)", curve)
        assert len(coords) == 49
        for k, (u, v) in enumerate(coords):
            z, _ = slit(arb(m) / 10, arb.pi() * k / 48)
            assert abs(z.real - arb(u)) < arb(51) / 10**7
            assert abs(z.imag - arb(v)) < arb(51) / 10**7
            nodes += 1
    t = arb("1.70184514")
    e = arb(1) / 10**7
    assert slit(2, t - e)[1] < 0 and slit(2, t + e)[1] > 0
    value = slit(2, t + arb(0, e.upper()))[0]
    assert abs(value.real + arb("0.46009")) < arb(51) / 10**7
    print("enclosed slit map nodes", nodes, "and extremum", flush=True)


def heat():
    # Direct quadrature of 2*k*(1-exp(-2*k))*exp(-t*k^2).
    for t in (arb(1) / 5, arb(1), arb(10)):
        L = arb(40)

        def integrand(k, analytic):
            return 2 * k * (1 - (-2 * k).exp()) * (-t * k * k).exp()

        integral = acb.integral(integrand, 0, L)
        tail = (-t * L * L).exp() / t
        value = integral.real + arb(0, tail.upper())
        formula = (
            arb.pi().sqrt() * (1 / t).exp() * (1 / t.sqrt()).erfc() / (t * t.sqrt())
        )
        assert integral.imag.contains(0)
        assert value.overlaps(formula) and abs(value - formula) < arb(2) ** -100
    print("three heat maxima", flush=True)


def run():
    ctx.prec = 234
    figure()
    heat()
    for d in ((0, 1), (1, 8), (1, 5), (2, 7), (1, 3), (1, 2)):
        a = density(d, 1500)
        checks = [(g, *theta(d, g)) for g in (arb(3) / 2, arb(3))]
        for i, z in enumerate((arb(3) / 4, arb(1), arb.pi() / 2, arb(3))):
            U, D = series(z, a)
            g = z / (8 if d == (1, 2) else 6)
            u, v = evaluate(g, z, a, U, D)
            assert u > 1
            upper = g + v / u
            c = upper.union(upper - g / (u * u))
            ref = spectral(d, z)
            print(d, float(z), ref.str(14), float(c.rad()), c.overlaps(ref), flush=True)
            assert abs(c - ref) < arb(2) ** -46 and c.overlaps(ref)
            for g, ev, L in checks:
                u, _ = evaluate(g, z, a, U, D)
                test = ev(z, True)
                assert u.overlaps(test) and abs(test - u) < arb(2) ** -78, (
                    z,
                    d,
                    g,
                    u,
                    test,
                )
                if d == (1, 2):
                    conical(g, ev, L, z, i == 2)
    print("24 boundary values, 48 regular solutions, 16 Legendre function comparisons")


if __name__ == "__main__":
    run()
