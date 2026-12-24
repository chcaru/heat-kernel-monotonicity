"""Optional check of the nine polynomial comparisons and the spectral endpoints.

Requires Python 3.12 and python-flint 0.9.0. Arb encloses the transcendental
values. The polynomials use only rational arithmetic on the printed data.
"""

from itertools import accumulate
from math import comb

from flint import arb, ctx, fmpq, fmpq_poly as Poly

ctx.prec = 192

# Entries of the upper table, in order V, V1, V2, U, P, q^2, Q+.
upper = {
    (12, 186): (17385, 20685, 24691, 1, 10001, 243, 1797),
    (12, 197): (19527, 23050, 27312, 1, 10001, 195, 1623),
    (10, 197): (19527, 23837, 29273, 1, 10001, 195, 1669),
    (10, 209): (21884, 26482, 32264, 1, 10001, 153, 1496),
    (9, 209): (21884, 27059, 33753, 1, 10001, 153, 1525),
    (9, 250): (30020, 36257, 44288, 1, 10001, 68, 1054),
    (9, 290): (38005, 45252, 54572, 1, 10001, 31, 736),
    (24, 116): (5026, 5772, 6626, 33, 10002, 983, 3284),
    (24, 132): (7509, 8471, 9554, 11, 10001, 714, 2817),
    (14, 132): (7509, 9232, 11344, 11, 10001, 714, 2918),
    (14, 140): (8859, 10759, 13066, 6, 10001, 609, 2708),
    (14, 160): (12446, 14757, 17515, 2, 10001, 408, 2247),
    (14, 180): (16227, 18911, 22081, 1, 10001, 274, 1864),
    (14, 210): (22081, 25277, 29024, 1, 10001, 150, 1409),
}

# L, 100 l, 100 u, pairs g,h*,c and f or H, then five lower bounds.
rows = [
    (
        24,
        116,
        132,
        9240,
        8370,
        7530,
        5860,
        3000,
        2580,
        1530,
        4000,
        44,
        35,
        10780,
        97,
        18,
    ),
    (
        14,
        132,
        140,
        8330,
        7960,
        5600,
        5000,
        2537,
        2300,
        4142,
        5987,
        33,
        35,
        8325,
        69,
        18,
    ),
    (
        14,
        140,
        160,
        7940,
        6750,
        4970,
        3350,
        2307,
        1710,
        5693,
        12240,
        112,
        111,
        4174,
        223,
        20,
    ),
    (
        14,
        160,
        180,
        6690,
        5660,
        3340,
        2440,
        1720,
        1260,
        12271,
        21462,
        115,
        115,
        962,
        254,
        65,
    ),
    (
        14,
        180,
        210,
        5520,
        3730,
        2290,
        860,
        1280,
        760,
        86501,
        245438,
        331,
        338,
        3460,
        664,
        172,
    ),
    (
        12,
        186,
        197,
        5000,
        4440,
        1840,
        1440,
        1160,
        940,
        103515,
        154680,
        379,
        380,
        2963,
        778,
        186,
    ),
    (
        10,
        197,
        209,
        4310,
        3830,
        1340,
        1040,
        970,
        770,
        130883,
        176298,
        353,
        359,
        2178,
        737,
        176,
    ),
    (
        9,
        209,
        250,
        3770,
        2000,
        1000,
        100,
        800,
        350,
        160271,
        285875,
        363,
        382,
        1680,
        737,
        25,
    ),
    (
        9,
        250,
        290,
        2400,
        1700,
        280,
        100,
        550,
        350,
        285875,
        385155,
        1490,
        969,
        3364,
        3012,
        687,
    ),
]


def demand(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def chord(L, endpoint):
    a = arb(endpoint) / 100
    q = (-a).exp()

    def V(y):
        return 2 * (y - 1) + 2 * (9 * y - 1) * (-4 * y).exp() + 52 * y * (-11 * y).exp()

    exact = [V(a * L / (L - i)) for i in range(3)]
    exact.extend(
        [
            (32 * a - 2) * q**8 + 80 * a * q**18,
            1 + 21 * q**8 / 10,
            q**2,
            (-a * L / (L + 1)).exp(),
        ]
    )
    for x, bound in zip(exact, upper[L, endpoint], strict=True):
        demand(x * 10000 < bound, L, endpoint, x, bound)


def check(row):
    L, lo, hi, g0, g1, h0, h1, c0, c1, e0, e1, *bounds = row
    bridge = lo >= 180
    scale = 10**5 if bridge else 10**6
    mid = arb(lo + hi) / 200
    b = arb.pi() ** 2 / mid
    w = b * (-b).exp()
    for k, e in ((lo, e0), (hi, e1)):
        t = arb(k) / 100
        if bridge:
            value = (L + 1) * (1 - arb.pi() ** 2 / (6 * t)) * (1 - 2 * (-t).exp())
        else:
            value = w * (1 - 2 * w) + (1 - 4 * w) * w * (b - 1) / mid * (t - mid)
        demand(value * scale > e, lo, t, value, e)
    s = Poly([1, -1]) if lo == 160 else Poly([0, 1])

    def linear(x, y, d=10000):
        return (x + (y - x) * s) / d

    a = linear(lo, hi, 100)
    g, h, c = linear(g0, g1), linear(h0, h1), linear(c0, c1)
    e = linear(e0, e1, scale)
    V, V1, V2, U, P, Q, Z = [
        linear(x, y) for x, y in zip(upper[L, lo], upper[L, hi], strict=True)
    ]
    m, m1, m2 = [8 * a * L / (L - i) - 2 for i in range(3)]
    low = fmpq(8 * lo, 100) - 2
    beta = fmpq(3, 100) if L == 14 and not bridge else fmpq(0)
    demand((fmpq(8 * hi, 100) - 2) * fmpq(max(c0, c1), 10000) ** 2 < 1)

    def A(x):
        return (
            e
            if bridge
            else (2 * L**2 * e * (1 + 2 * x) - 1 + (4 * a - 2) * x) / (L - 1)
        )

    def T(x):
        return (
            A(x)
            - V * P
            + (2 + beta) * g * (1 - U - m * x * x)
            - 2 * V * g * Z * x
            - 4 * g * g * x / low
        )

    tests = [
        (1 - U - m1 * g * g * Q) * (1 + h) - V1 * g * (P + 2 * h * Q),
        (1 - U - m2 * h * h * Q) * g - V2 * h * P,
        T(0),
        T(c),
        c * A(c) - (1 - m * c * c) * (Z - (1 + beta) * g * c + 4 * g * g * c * c / low),
    ]
    minima = []
    for poly, bound in zip(tests, bounds, strict=True):
        minimum = min(accumulate(poly.coeffs()))
        demand(poly.degree() <= 7 and minimum * 10000 > bound > 10, lo, minimum, bound)
        minima.append(int(minimum * 10000))
    print("a times 100", lo, hi, "minima times 10000 (down)", minima)


def spectral(L, J, B, S, H, targets):
    b, s, h = arb(B) / 100, arb(S) / 100, arb(H) / 1000
    for y in [arb(2), arb(J) / 4]:
        rate = (
            s
            + 2 * (y * y.log() - (y - 1) * (y - 1).log())
            - b * (1 - 1 / y) * (1 + 1 / arb(J))
        )
        demand(rate < -h, y, rate, h)
    w = arb(33) / 400 * (-4 * h).exp()
    for n, target in zip([L, J], targets, strict=True):
        p1 = (s - b * (1 - 1 / arb(L) ** 2)).exp()
        Z = -2 * n * n * (1 - p1).log() + 2 * w / ((1 - w) * (1 - (-h).exp()))
        for i in (2, 3):
            p = (
                comb(n, i) ** 2
                * (i * (s - b * (1 - arb(i) / L) * (1 + 1 / arb(L)))).exp()
            )
            demand(0 < p < 1)
            Z -= 2 * (1 - p).log()
        price = (
            arb(176)
            / (1000 * n)
            * (b - s * n / 4 + Z).exp()
            * 2
            * arb.pi()
            / (arb(1).exp() * (n * s - arb(48) / 10))
        )
        demand(100 * price < target, n, price)
        print("spectral upper bound", n, price.str(8))


if __name__ == "__main__":
    spectral(14, 23, 745, 94, 168, (86, 67))
    spectral(24, 48, 850, 80, 269, (12, 1))
    for key in upper:
        chord(*key)
    for row in rows:
        check(row)
