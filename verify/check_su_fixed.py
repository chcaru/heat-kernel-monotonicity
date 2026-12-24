"""Arithmetic for one fixed edge. Python 3.12 and python-flint 0.9.0.

This checks explicit inequalities with candidate vectors proposed in
binary64. Only the Arb comparisons enter the proof. For the separate
low-degree input see check_su_edge.py and the cited revision.
"""

import math
from flint import arb, ctx
from check_su_edge import demand


def bridge():
    for m in range(48, 77):
        b0 = 484 if m < 76 else 505
        s = 1 - arb("1.65") / m
        for u in [2 * arb.pi() ** 2 * 100 / b0, arb(12)]:
            h = u / m
            gm = (-h).exp() / ((1 - h) ** 2 * s) - 1
            # Taylor through degree six in exp(-h*y) gives an upper bound.
            if m < 76:
                tot = arb(0)
                for r in range(7):
                    for j in range(m):
                        i = j + r
                        tot += (
                            (-h) ** r
                            / math.factorial(r)
                            * math.comb(m - 1, j)
                            * (-arb(1) / (m + 1)) ** j
                            * arb(3) ** (i + 2)
                            / ((i + 1) * (i + 2))
                        )
                cap = h.exp() * tot * m / (m + 1)
            else:
                cap = h.exp() * (
                    3 / (1 + h) - (1 - (-3 * (1 + h)).exp()) / (1 + h) ** 2
                )
            gp = cap / s - 2
            demand(
                u * (1 - gp) > arb("3.292") and u * (1 - gm) > arb("3.292"),
                m,
                b0,
                u,
                gp,
                gm,
            )


def vfun(a):
    return 2 * (a - 1) + 2 * (9 * a - 1) * (-4 * a).exp() + 52 * a * (-11 * a).exp()


def site(a, A):
    demand(a > arb(".54"))
    q = (-a).exp()
    return (
        (32 * a - 2) * q**8 + 80 * a * q**18,
        8 * A - 2,
        vfun(a).max(vfun(A)),
        1 + arb("2.1") * q**8,
    )


def profile(rows):
    # Floating point proposes a list only. Every accepted comparison uses Arb.
    raw = [[float(x) for x in r] for r in rows]
    g = [0.0] + [0.5] * len(rows) + [0.0]
    for rep in range(210):
        for j, (u, m, v, p) in enumerate(raw, 1):
            x = (g[j - 1] + g[j + 1]) / (p + 2 * g[j - 1] * g[j + 1])
            g[j] = 2 * (1 - u) * x / (v + math.sqrt(v * v + 4 * m * (1 - u) * x * x))
    return [arb(round(10**10 * x * 0.99)) / 10**10 for x in g]


def check(lo, hi, L, H):
    low = hi <= 555
    b, B = arb(lo) / 100, arb(hi) / 100
    if L == 400:
        demand((b - arb("4.5")).exp() > L)
    a, A = arb.pi() ** 2 / B, arb.pi() ** 2 / b
    q = (-a).exp()
    Q = (-a / (1 + arb(1) / L)).exp()
    left, right = (5, 14) if low else (6, 6)
    rows = []
    for i in range(-left - 1, right + 2):
        lower = 1 + arb(i) / L if i < 0 else 1 + arb(i) / H if H else arb(1)
        upper = 1 + arb(i) / L if i > 0 else 1 + arb(i) / H if H else arb(1)
        demand((-a / upper).exp() < arb(".63"))
        if -left <= i <= right:
            rows.append(site(a / upper, A / lower))
    g = profile(rows)
    for i, (u, m, v, p) in enumerate(rows, 1):
        demand(0 < g[i] < arb(".63"))
        diff = (1 - u - m * g[i] ** 2) * (g[i - 1] + g[i + 1]) - v * g[i] * (
            p + 2 * g[i - 1] * g[i + 1]
        )
        demand(diff > 0, lo, hi, L, H, i, diff)
    y, x, z = g[left : left + 3]
    if low:
        V, P = rows[left][2:]
        S = (L + 1) * (1 - B / 6) * (1 - 2 * q)
        d0 = 4 * a * x / (1 + 2 * x) * (1 - V * P / S)
    else:
        R = (
            (1 - (8 * a - 2) * x * x)
            * (1 - 2 * y + arb("2.1") * q**4)
            * (1 - 2 * z + arb("2.1") * Q**4)
            / (1 + 2 * x) ** 2
        )
        W = arb(".9") * (L * (-B).exp()).max(arb("-4.5").exp()) - R / (2 * b * L)
        v = (4 * a * (y - arb("4.1") * q**4) / (1 - 2 * y + arb("2.1") * q**4)).max(
            arb(0)
        )
        D = arb(".266") - arb(".499") * (1 + v) / B
        demand(W > 0 and D > 0)
        d0 = 1 - R * (1 + D / W)
    demand(0 < d0 < 1 and q < arb(".56"))
    d = ((1 + 2 * q**4) * d0 - 4 * A * (4 * q**4 + 10 * q**9)) / ((4 * A - 2 * d0) * q)
    err2 = (
        (2 * arb.pi() / (L - 1)) ** 2
        * (3 + arb("9.13") * (arb(".055") if lo < 505 else arb(".046")) * L)
        / 6
    )
    if low:
        err1 = (
            2
            * arb.pi()
            / (L - 1)
            * arb(".26")
            / ((L + 2) * (1 / (2 * B) - arb(1) / 12) * (1 - arb(1) / L**2))
        )
    else:
        err1 = (arb("1.5") * err2).sqrt()
    return d - err1 - err2


def arithmetic():
    ctx.prec = 192
    bridge()
    for lo, hi, L, H, step, floor in [
        (484, 505, 49, 52, 2, 41),
        (484, 505, 53, 60, 2, 74),
        (484, 505, 61, 76, 2, 106),
        (505, 555, 49, 98, 5, 150),
        (505, 555, 98, 0, 5, 1270),
        (555, 600, 49, 0, 5, 314),
        (600, 900, 49, 0, 10, 1993),
        (900, 1400, 49, 0, 10, 4274),
        (1400, 1700, 400, 0, 10, 5831),
    ]:
        best = arb(2)
        target = arb(floor) / 10000
        for i in range(lo, hi, step):
            margin = check(i, min(i + step, hi), L, H)
            demand(margin > target, lo, hi, L, H, i, target, margin)
            best = best.min(margin)
        print(lo, hi, L, H, best.str(8), flush=True)


if __name__ == "__main__":
    arithmetic()
