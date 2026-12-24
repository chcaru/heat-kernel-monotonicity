"""Diagnostics for Heat peaks on a positive fraction of the center.

The first test sums over finite lattices. Neighboring determinants use
exactly the same lattice. The other tests use independent truncated
Fourier series and the wrapped Gaussian transformation from the earlier
paper. No tail bound or explicit threshold is claimed in this script.
"""

from itertools import combinations
from math import prod
from flint import acb, arb, ctx
from audit_su_peaks import transformed


def check(cond, *extra):
    if not cond:
        raise ArithmeticError(extra)


def fixed(points, j, t):
    rows = []
    for x in combinations(points, j):
        s = sum(x)
        q = sum(r * r for r in x)
        c = q - s * s / j - arb(j * (j * j - 1)) / 12
        v = prod(u - w for u, w in combinations(x, 2))
        rows.append((v * v * (-t * q).exp(), s, c))
    z = sum(row[0] for row in rows)
    m = sum(w * s for w, s, c in rows) / z
    r = sum(w * (s - m) ** 2 for w, s, c in rows) / z
    J = sum(w * c for w, s, c in rows) / z
    derivative = sum(w * c * (s - m) for w, s, c in rows) / z * acb(0, t / arb.pi())
    return z, m, r, J, derivative


def identities():
    ctx.prec = 500
    count = 0
    worst = arb(0)
    for parity in (0, 1):
        for den in (3, 12):
            t = arb(5) / den
            for y in (arb(0), arb(3) / 5, arb(7) / 3):
                pts = [
                    acb(arb(i) + arb(parity) / 2, -y / (2 * arb.pi()))
                    for i in range(-5, 6 - parity)
                ]
                data = {j: fixed(pts, j, t) for j in range(1, 9)}
                for j in range(2, 7):
                    z, m, r, J, derivative = data[j]
                    zl, ml = data[j - 1][:2]
                    zr, mr, rr = data[j + 1][:3]
                    _, m2, r2, J2, _ = data[j + 2]
                    # d log Z / dy = i t E S / pi, y the real tilt.
                    coeff = acb(0, t / arb.pi())
                    differentiated = r * coeff * ((j - 1) * mr - (j + 1) * ml) / j
                    cost = arb((j + 2) * ((j + 2) ** 2 - 1) - j * (j * j - 1)) / 12
                    change = (
                        (1 + arb(1) / j) * r
                        + (1 - arb(1) / (j + 2)) * r2
                        + arb(j) / (2 * (j + 2)) * (m2 - (1 + arb(2) / j) * m) ** 2
                        + 2 * (rr + (mr - (m + m2) / 2) ** 2)
                        - cost
                    )
                    for diff in (
                        r - zl * zr / z**2,
                        derivative - differentiated,
                        J2 - J - change,
                    ):
                        check(abs(diff) < arb("1e-60"), j, t, y, diff)
                        worst = worst.max(abs(diff))
                        count += 1
    print("Finite lattice identities", count, "maximum residual", worst.str(6))


def real_test(n, b):
    t = arb(b) / n
    a = arb.pi() ** 2 / b
    vals = list(transformed(n, arb.pi() ** 2 / t, 5))
    # Reconstruct both Fourier series directly from central values.
    rows = []
    for h in range(-3 * n, 3 * n + 1):
        k = min(h % n, (-h) % n)
        v, dv = vals[k]
        rows.append((h, (-a * h * h).exp() * v, (-a * h * h).exp() * (-dv)))

    def evaluate(y):
        tilted = [(h, (h * y).exp() * v, (h * y).exp() * d) for h, v, d in rows]
        z = sum(w for h, w, wc in tilted)
        mean = sum(h * w for h, w, wc in tilted) / z
        J = sum(wc for h, w, wc in tilted) / z
        parity = sum((-1 if h % 2 else 1) * w for h, w, wc in tilted) / z
        V = sum((h - mean) * (h - mean) * w for h, w, wc in tilted) / z
        p1 = sum((-1 if h % 2 else 1) * (h - mean) * w for h, w, wc in tilted) / z
        p2 = (
            sum(
                (-1 if h % 2 else 1) * ((h - mean) * (h - mean) - V) * w
                for h, w, wc in tilted
            )
            / z
        )
        T = (1 - 2 * a * V) * parity * parity + 2 * a * (p1 * p1 - parity * p2)
        return mean, J, parity, T, V

    perr = terr = ratio = arb(0)
    for r in (arb(0), arb(1) / 7, arb(1) / 2, arb(4) / 3, arb(n) / 9):
        u, J, p, T, V = evaluate(2 * a * r)
        check(J > 0, n, b, r, J)
        perr = perr.max(abs(p * (arb(b) / 4).exp() - 2 * u.cos_pi()))
        terr = terr.max(abs(T * (arb(b) / 2).exp() / (2 * b) - 1))
    for k in sorted({1, n // 8}):
        y = 2 * a * k
        for _ in range(5):
            u, J, p, T, V = evaluate(y)
            y = (y - (u - k) / V).mid()
        u, J, p, T, V = evaluate(y)
        check(abs(u - k) < arb("1e-18"))
        v, dv = vals[k]
        check(v > 0 and dv < 0, n, b, k, v, dv)
        ratio = ratio.max(abs(-dv / (v * J) - 1))
    print(
        "n, b, errors in scaled parity, determinant ratio, energy",
        n,
        b,
        *(x.str(6) for x in (perr, terr, ratio)),
    )
    return perr, terr


def slope_test():
    # b increases, so inverse time decreases. The normalized slope
    # in Theorem 2.2 should be positive and nondecreasing in b.
    count = 0
    for n in range(4, 11):
        last = [arb(0)] * (n // 2 + 1)
        N = n * n - 1
        c = arb(n * N) / 12
        for b in (2, 3, 4, 5, 6):
            t = arb(b) / n
            for k, (v, dv) in enumerate(transformed(n, arb.pi() ** 2 / t, 5)):
                d = k * (n - k)
                A = arb(N) / 2 + d
                L = arb.pi() ** 2 * d / n
                slope = t * t * (c - dv / v) - A * t + L
                check(v > 0 and slope > last[k], n, b, k, slope, last[k])
                last[k] = slope
                count += 1
    print("Normalized inverse-time slope samples", count)


def profile(n, b):
    t = arb(b) / n
    gap = n - arb(1) / n
    scale = n * n * (-gap * t).exp()
    value_error = slope_error = arb(0)
    for k, (v, dv) in enumerate(transformed(n, arb.pi() ** 2 / t, 5)):
        check(v > 0, n, b, k, v)
        target = 2 * (arb(2 * k) / n).cos_pi()
        value_error = value_error.max(abs(v.log() / scale - target))
        slope_error = slope_error.max(abs(-dv / (v * gap * scale) - target))
        check((dv < 0 if 4 * k < n else dv > 0), n, b, k, dv)
    print(
        "n, b, scaled log and derivative errors",
        n,
        b,
        value_error.str(5),
        slope_error.str(5),
    )
    return value_error, slope_error


def profile_checks():
    for n in (8, 12, 20, 32):
        before = None
        for b in (8, 10, 12, 18, 24):
            residuals = profile(n, b)
            if before:
                check(all(x < y for x, y in zip(residuals, before, strict=True)))
            before = residuals


def main():
    identities()
    ctx.prec = 1280
    slope_test()
    for n in (12, 20):
        before = None
        for b in (12, 18, 24):
            residuals = real_test(n, b)
            if before:
                check(all(x < y for x, y in zip(residuals, before, strict=True)))
            before = residuals
    ctx.prec = 1536
    profile_checks()


if __name__ == "__main__":
    main()
