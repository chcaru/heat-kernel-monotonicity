"""Uniform endpoint laws on the central edges of SU(n).

Run from the repository root with Python 3.12, python-flint 0.9.0 and
SymPy. Floating point is used for display only. All proposals of roots
are checked by strict signs. Speeds use intervals on the full brackets.
"""

from time import perf_counter

import sympy as sy
from flint import arb, ctx

from check_su_bulk import at
from edge_fourier import tables


def algebra():
    # First correction to the inverse spacing map, before taking a log.
    z, w = sy.symbols("z w")
    v = sy.S.Half + (2 * z - 1) * w / (1 + w)
    m2 = sy.S(1) / 4 + 2 * z * w / (1 + w)
    m3 = v / 4 + 3 * z * w / (1 + w)
    var = m2 - v**2
    p = (m3 - v * m2) / (2 * var)
    quotient = z * (1 - z) * w**2 / (p * (1 - p) * var**2)
    assert sy.cancel(sy.cancel(quotient - (1 + 2 * var)).series(w, 0, 2).removeO()) == 0
    # Linear response of the adjacent ratio to q_{i+1}.
    x, q, b = sy.symbols("x q b")
    j = x / (1 - x)
    mean = -(x - q) + (1 - x + q) * (j + b * q) + (2 - x) * q * j**2
    c = sy.solve(mean.expand().coeff(q), b)[0]
    tails = (2 - x) * (j + c * q) + (1 + x - q) / j + (2 + x) * q / j
    H = tails.diff(x)
    assert sy.cancel(H.subs(q, 0) - (2 * x - 1) / (x * (1 - x)) ** 2) == 0
    assert H.diff(q).subs(x, sy.S.Half) == -64
    assert H.diff(x).subs({x: sy.S.Half, q: 0}) == 32
    print("spacing, two-site formula and neighboring derivative OK", flush=True)


def curve(p, s):
    def aa(x):
        return arb.pi() * x.cot_pi() - (1 - p) / x + p / (1 - x)

    def bb(x):
        return (arb.pi() / x.sin_pi()) ** 2 - (1 - p) / x**2 - p / (1 - x) ** 2

    x = arb("0.4")
    for _ in range(18):
        x = (x + aa(x) / bb(x)).mid()
    eps = arb(2) ** -140
    lo, hi = x - eps, x + eps
    assert p < lo < hi < arb(1) / 2 and aa(lo) > 0 and aa(hi) < 0
    x = lo.union(hi)
    c = p * (1 - p) * (1 - 2 * x) / (2 * x**2 * (1 - x) ** 2 * bb(x))
    d = x * x / ((x * x + (c / s) ** 2).sqrt() + c / s)
    assert c > 0 and 0 < d < x
    return x, d, d * c / s**2 / (d + c / s)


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
        if abs(y - x) < arb(2) ** -(15 * n + 214):
            break
        x = y.mid()
    else:
        raise AssertionError((n, p, x))
    e = arb(2) ** -(15 * n + 200)
    lo, hi = x - e, x + e
    assert fun(lo)[r] > 0 and fun(hi)[r] < 0
    root = lo.union(hi)
    z = fun(root)
    if r == 0:
        assert z[2] < 0 and z[4] > 0, (n, p.str(9), str([a.str(8) for a in z]))
        vel = -z[4] / z[1]
    else:
        assert z[0] > 0
        vel = -z[0] / z[3]
    assert p < root < top
    return root, vel


def check(n, s):
    ctx.prec = 70 * n + 700
    m = n - 1
    t = m * s
    tab = tables(n, t, tilt=min(arb(1), 2 / s))
    results = []
    for j in range(1, (m + 1) // 2):
        p = arb(j) / m

        def fun(x):
            return at(n, t, tab, j, x)

        if s > 1:
            x, b, dv = curve(p, s)
            g = arb(1) / 2 - (1 - 2 * p) / (2 * s) * (1 + (1 + arb(4) / m) / (2 * s))
            e, ve = locate(n, fun, g, p, 0)
            d, vd = locate(n, fun, b, p, 2)
            assert d < x
            ratios = [
                s * ((1 - 2 * e) * s / (1 - 2 * p) - 1) / (arb("0.5") + arb(2) / m),
                s * (2 * ve * s**2 / (1 - 2 * p) - 1) / (arb(1) + arb(4) / m),
                d / b,
                vd / dv,
                (x - d) / (x - b),
            ]
        else:
            k = arb.pi() ** 2 * (n + 1) / n
            ww = 2 * arb.pi() * n / m * (2 * p).sin_pi() * (-k / s).exp()
            e, ve = locate(n, fun, p + k * ww / s**2, p, 0)
            d, vd = locate(n, fun, p + ww / s, p, 2)
            ratios = [
                (e - p) / (k * ww / s**2),
                ve / (k * (k - 2 * s) * ww / s**4),
                (d - p) / (ww / s),
                vd / ((k - s) * ww / s**3),
            ]
        assert p < d < e < arb(1) / 2 and ve > 0 and vd > 0
        assert all(
            abs(a - 1) < (arb("0.2") if s > 1 else arb("0.002")) for a in ratios
        ), (n, j, s, [a.str(9) for a in ratios])
        results.append(ratios)
    return results


def transition():
    """Strict side of the limiting minimum at s=2 for each tested left edge."""
    total = 0
    negative = 0
    for n in range(4, 49):
        m = n - 1
        ctx.prec = 35 * n + 260
        t = arb(2 * m)
        tab = tables(n, t, tilt=arb(1) / 2)
        for j in range(1, (m + 1) // 2):
            p = arb(j) / m
            x, _, _ = curve(p, arb(2))
            deficit = at(n, t, tab, j, x)[0]
            expect_negative = n <= 11 or n == 12 and j <= 2 or 13 <= n <= 16 and j == 1
            sign = -1 if expect_negative else 1
            assert sign * deficit > arb(1) / 100000, (n, j, deficit.str(12))
            total += 1
            negative += expect_negative
        if n % 8 == 0:
            print("transition through degree", n, total, "signs", flush=True)
    assert total == 529 and negative == 26
    print(total, "transition brackets,", negative, "negative", flush=True)


def main():
    algebra()
    transition()
    total = 0
    # Least strict upper bounds in units of 10^-6 and 10^-4.
    ceilings = {
        "0.375": (70, 94, 52, 70),
        "0.5": (1072, 1461, 804, 1084),
        "16": (1041, 1629, 53, 1628, 792),
        "32": (489, 748, 14, 784, 386),
    }
    for time, limits in ceilings.items():
        s = arb(time)
        rows = []
        for n in (4, 5, 7, 8, 12, 16, 24, 32, 48):
            start = perf_counter()
            subset = check(n, s)
            rows.extend(subset)
            print(
                n,
                time,
                len(subset),
                "edge pairs",
                round(perf_counter() - start, 2),
                flush=True,
            )
        total += len(rows)
        assert len(rows) == 68 and all(len(row) == len(limits) for row in rows)
        maxima = []
        scale = 10000 if s > 1 else 1000000
        for col, bound in zip(zip(*rows), limits):
            errors = [abs(a - 1) for a in col]
            assert all(x * scale < bound for x in errors), (time, bound)
            assert any(x * scale > bound - 1 for x in errors), (time, bound)
            maxima.append(max(x.upper() for x in errors))
        print("row", time, len(rows), *[x.str(10) for x in maxima], flush=True)
    assert total == 272
    print(total, "pairs of roots and speeds enclosed")


if __name__ == "__main__":
    main()
