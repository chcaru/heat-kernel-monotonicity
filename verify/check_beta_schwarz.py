"""Exact algebra audit of beta-schwarz.tex, using SymPy 1.14.0.

Reconstruct the polynomial in the negative half-line argument and compare
it to the table read from TeX. Check the signs by the two integer sums.
"""

from math import comb
from pathlib import Path
import re

import sympy as sy

checks = 0


def equal(left, right):
    global checks
    residue = sy.cancel(left - right)
    assert residue == 0, residue
    checks += 1


def rate(expr, field):
    return sum(sy.diff(expr, var) * speed for var, speed in field.items())


def scalar():
    x, m, a, b, d, f, p, h = sy.symbols("x m a b d f p h")
    n = a + b
    # Values at zero from beta moments, with normalization M(0)=1.
    mom = [sy.rf(a, k) / sy.rf(n, k) for k in range(4)]
    mu, v, u = mom[1:]
    p1 = -2 * (v - mu**2)
    p2 = 3 * (u - 3 * mu * v + 2 * mu**3)
    equal(p1, -2 * a * b / (n**2 * (n + 1)))
    equal(p2, 6 * (b - a) * a * b / (n**3 * (n + 1) * (n + 2)))
    equal(
        3 * p1**2 / (2 * mu**2) - p2 / mu,
        6 * b * (a + 1) / (n * (n + 1) ** 2 * (n + 2)),
    )
    # Check the asymptotic coefficients using the scalar Riccati equation.
    y = sy.Symbol("y")
    r = a - d + 1
    ell = a * d * y * (1 + r * y + (r * (r + 1) - a * d) * y**2)
    f0 = a - ell
    p0 = sy.diff(ell, y) * y**2
    residual = (p0 - ell) + y * f0 * (a + d - f0)
    equal(sy.series(residual, y, 0, 4).removeO(), 0)
    relative = p0.expand().coeff(y, 2)
    expansion = sy.series(
        sy.cancel(p0 / (relative * y**2)) ** (-sy.Rational(1, 2)), y, 0, 3
    )
    equal(expansion.removeO(), 1 - r * y + 3 * (a + 1) * (d - 1) * y**2 / 2)

    B = x + m - 2 * f
    rhs = (a - f - (B + 1) * p) / x
    equal(x * rate(rhs, {x: 1, f: p, p: rhs}), -(B + 2) * rhs + 2 * p * (p - 1))
    hp = h**2 - (B + 2) * h / x + 2 * (1 - p) / x
    field = {x: 1, f: p, p: -h * p, h: hp}
    Q = hp + h**2 / 2
    D = x * h**2 - 2 * h - 4 * p
    equal(x * rate(Q, field), (5 * x * h / 2 - B - 3) * Q - 3 * h * D / 4)
    equal(rate(D, field), (2 * x * h - 2) * Q - h * D)
    equal((m - f) * (B - (m - f)) - x * (m - a + p), x * (a - f - p) - f * (m - f))

    q = sy.Symbol("q")
    x0 = (2 * h + 4 * p) / h**2
    B0 = (h + 4 * p + 2 - q) / h
    ell = p * (B0 + 1 - x0 * h)
    equal(ell * h, p * (2 - q))
    poly = -(d - 1) * (d * h**2 + 4 * p) + q * (
        ((2 * d - 1) * p - d) * h - 4 * p + p * (1 - p) * q
    )
    equal(h**2 * ((d + ell) * (B0 - d - ell) - x0 * (d + p)), poly)
    equal(poly.subs(d, -ell), 2 * p * (h + 2 * p) * (2 - q - h) / h)


def comparison():
    x, m, f, g, p, r, h, k = sy.symbols("x m f g p r h k")
    B = x + m - 2 * f
    C = x + m - 2 * g
    a = h**2 - (B + 2) * h / x + 2 * (1 - p) / x
    b = k**2 - (C + 2) * k / x + 2 * (1 - r) / x
    fld = {x: 1, f: p, g: r, p: -p * h, r: -r * k, h: a, k: b}
    Z = r - p - h * (g - f)
    equal(x * (a - b), (x * (h + k) - C - 2) * (h - k) + 2 * Z)
    equal(rate(Z, fld), r * (h - k) - 2 * h * Z - (a + 2 * h**2) * (g - f))

    # The secant for equal h, and the return test at x-x*h=m.
    Y = x * h
    E = x + m - Y

    def v(y):
        return y * (m - y) / (E - 2 * y)

    equal(
        (v(g) - v(f)) / (g - f), (1 + E * (2 * m - E) / ((E - 2 * g) * (E - 2 * f))) / 2
    )
    reentry = x * (1 - h - x * a)
    M = x - x * h
    equal(reentry.subs({p: f / (2 * x), m: M}), (2 * Y - 1) * (M - f))

    # Reflected difference in logarithmic derivatives.
    H = h * p / (1 - p)
    H2 = k * r / (1 - r)
    equal(x * rate(H, fld), -x * H**2 - (B + 2) * H + 2 * p)
    equal(
        x * rate(H2 - H, fld),
        -(x * (H2 + H) + C + 2) * (H2 - H) + 2 * ((g - f) * H + r - p),
    )
    V = (p - r) / (g - f)
    # Differentiate x*(g'-f')=x*delta-(x+m-f-g)*(g-f).
    diff2 = (
        (x * (r - p) + (x + m - f - g) * (g - f)) / x
        - (x + m + 1 - f - g) * (r - p)
        - (1 - p - r) * (g - f)
    )
    Vp = x * V**2 - diff2 / (g - f)
    equal(Vp, x * V**2 - (x + m - f - g) * V + (f + g - m) / x - p - r)
    w = x * H
    forced = 2 * w**2 + 2 * w + x - B - 4 * x * p + (1 + 2 * w) * (g - f)
    equal(x * (Vp - x * rate(H, fld)).subs(r, p - H * (g - f)), forced)

    # Derive the auxiliary differential system from F=(1-p)/h.
    F = (1 - p) / h
    z = F - 1
    u = x / F
    theta = u / (1 + 2 * w)
    J = rate(F, fld) + p
    U = u * J
    N = z * (theta - 2) + w
    equal(x * rate(F, fld), (B + 2) * F - 2 * F**2 - x * (1 - 2 * p))
    equal(B, U + 2 * z + u - 3 * w)
    equal(forced, (1 + 2 * w) * (N + g - f) - U)
    equal(x * rate(w, fld), w * (1 - U + 2 * w - u))
    equal(x * rate(z, fld), (1 + z) * (U - w))
    equal(x * rate(theta, fld), theta * (1 - w + 2 * w * theta - theta * J))
    equal(
        x * rate(J, fld), (U - (2 * z + 3) - 4 * w + u) * J + z + 3 * w / theta - 4 * w
    )


def table():
    src = (
        Path(__file__).resolve().parents[1] / "paper" / "beta-schwarz.tex"
    ).read_text(encoding="utf8")
    w, z, T, J, t, r = sy.symbols("w z T J t r")
    u = T * (1 + 2 * w)
    U = u * J
    B0 = 2 * z + 3
    field = {
        w: w * (1 - U + 2 * w - u),
        z: (1 + z) * (U - w),
        T: T * (1 - w + 2 * w * T - T * J),
        J: (U - B0 - 4 * w + u) * J + z + 3 * w / T - 4 * w,
    }
    N = z * (T - 2) + w
    Phi = 2 * B0 * J + N
    dN = rate(N, field)
    equal(sy.diff(dN, J), (T - 2) * (1 + z) * u - z * T**2 - w * u)
    equal(
        dN.subs({z: w / (2 - T), J: 0}).subs(T, 2 * t / (1 + t)),
        w * (w * (3 * t**2 - 2 * t + 3) + t**2 + 3) / (1 + t),
    )

    # Use J=-N/(2 B0) before substituting z and theta.
    L = sy.Poly(
        sy.cancel((rate(Phi, field).subs(J, -N / (2 * B0))) * T * B0**2 / 2), z, w, T
    )
    poly = sy.Poly(
        sum(
            c * ((w + r) / 2) ** i * w**j * (2 * t) ** k * (1 + t) ** (4 + i - k)
            for (i, j, k), c in L.terms()
        ),
        w,
        r,
        t,
    )
    printed = 0
    seen = set()
    counts = [0, 0, 0]
    for a, b, k, lst in re.findall(r"(\d+)&(\d+)&(\d+)&\$\(([-\d,]+)\)\$", src):
        i, j = int(a), int(b)
        assert (i, j) not in seen
        seen.add((i, j))
        vals = list(map(int, lst.split(",")))
        printed += (
            w**i
            * r**j
            * (1 + t) ** int(k)
            * sum(c * t**ell for ell, c in enumerate(vals))
        )
        d = len(vals) - 1
        low = [
            sum(
                vals[ell] * 3**ell * 2 ** (d - ell) * comb(d - ell, h - ell)
                for ell in range(h + 1)
            )
            for h in range(d + 1)
        ]
        high = [
            sum(
                vals[ell] * 3 ** (ell - h) * 2 ** (d - ell + h) * comb(ell, h)
                for ell in range(h, d + 1)
            )
            for h in range(d + 1)
        ]
        assert min(low) >= 0 and max(low) > 0 and min(high) >= 0 and high[0] > 0
        counts[0] += len(low + high)
        counts[1] += sum(c > 0 for c in low + high)
        counts[2] += sum(c == 0 for c in low + high)
    assert seen == {(i, j) for i in range(5) for j in range(5 - i) if i + j > 0}
    equal(poly.as_expr(), printed)
    print("rows", len(seen), "polynomial terms", len(poly.terms()))
    print("coefficients, positive, zero", *counts)


def escape():
    A, C, e, y = sy.symbols("A C eps y")
    m = A + C - e

    def tail(t):
        d = m - t
        r = t - d + 1
        return t * d * (1 + 2 * r * y + 3 * (r * (r + 1) - t * d) * y**2)

    gap = sy.cancel((tail(C) - tail(A)) / (C - A))
    P = A * C
    equal(gap.subs(y, 0), -e)
    equal(gap.coeff(y), 4 * P - 2 * e * (1 + A + C + e))
    equal(gap.coeff(y, 2).subs(e, 0), 18 * P)

    def two(lead, linear, quad, root, shift):
        # Inserting x=root/e+shift into lead*e+linear/x+quad/x^2.
        equal(lead + linear.subs(e, 0) / root, 0)
        equal(
            sy.diff(linear, e).subs(e, 0) / root
            + (quad - linear.subs(e, 0) * shift) / root**2,
            0,
        )

    a1 = gap.coeff(y)
    two(-1, a1, 18 * P, 4 * P, sy.Rational(5, 2) - 2 * (A + C))
    two(2, -3 * a1, -72 * P, 6 * P, 3 - 3 * (A + C))
    equal((1 - 4 * P / (6 * P)) / (6 * P) ** 2, 1 / (108 * P**2))
    rho = sy.symbols("rho")
    equal(
        3 * (rho / (1 + rho)) ** 2 / 2 - rho / (1 + rho),
        rho * (rho - 2) / (2 * (rho + 1) ** 2),
    )


if __name__ == "__main__":
    scalar()
    comparison()
    table()
    escape()
    print("identities", checks)
