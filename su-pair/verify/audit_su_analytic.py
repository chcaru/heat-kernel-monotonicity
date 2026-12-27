"""Optional exact arithmetic for the printed bounds in the SU(n) comparison.

Run with Python 3.12. All bounds use rational operations. Table entries
are outward bounds, with g,W rounded down and R,D,F rounded up.
"""

from fractions import Fraction as Q
from math import factorial

ROWS = """
5.55   5.9   49   .092 .0041 .4490 .1275 .1199 .0332
5.9    6.6   49   .137 .0108 .2859 .1210 .0594 .0602
6.6    7.4   49   .192 .0226 .1550 .1127 .0267 .1023
7.4    8.2   49   .243 .0215 .0824 .1074 .0119 .1547
8.2    9.1   49   .283 .0303 .0503 .1141 .0099 .2233
9.1   10.6   95   .323 .0287 .0341 .1428 .0099 .3511
10.6  12.5  400   .380 .0201 .0188 .1694 .0099 .5188
12.5  14.5 2000   .435 .0210 .0114 .1953 .0099 .6851
14.5  16   2000   .485 .0184 .0066 .2083 .0099 .7975
16    17   2000   .520 .0111 .0043 .2158 .0099 .8660
"""


def require(condition, *args):
    if not condition:
        raise ArithmeticError(args)


def atan(inv, d):
    return sum(Q((-1) ** k, (2 * k + 1) * inv ** (2 * k + 1)) for k in range(d + 1))


PI_LO, PI_HI = Q("9.8696043"), Q("9.8696045")
require(PI_LO < (16 * atan(5, 9) - 4 * atan(239, 4)) ** 2)
require(PI_HI > (16 * atan(5, 8) - 4 * atan(239, 3)) ** 2)


def decay(x, upper):
    """Enclose exp(-x) with the degree-ten series for exp(x/16)."""
    require(0 < x <= 17)
    y = x / 16
    s = sum(y**i / factorial(i) for i in range(11))
    if not upper:
        s += y**11 / (factorial(11) * (1 - y / 12))
    digits = 10**12
    return Q((s ** (-16) * digits) // 1 + int(upper), digits)


def V(a, q):
    return 2 * (a - 1) + 2 * (9 * a - 1) * q**4 + 52 * a * q**11


def check(row):
    lo, u, L, x, g, R, D, W, F = row
    require(L == 49 or L * decay(lo - Q("4.5"), True) < 1)
    a = PI_LO / u
    h = a / (1 + 3 / L)
    z = decay(h, True)
    require(h > Q(".54") and a > Q(".58"))
    U = (32 * h - 2) * z**8 + 80 * h * z**18
    P = 1 + Q("2.1") * z**8
    w = [1, Q(".92"), Q(".70"), Q(".37"), 0, Q(".92")]
    for k in range(4):
        A = PI_HI / (lo * (1 - k / L))
        v = max(V(h, z), V(A, decay(A, True)))
        p, r = w[k - 1], w[k + 1]
        gap = 1 - U - (8 * A - 2) * (x * w[k]) ** 2
        gap -= v * w[k] * (P + 2 * x**2 * p * r) / (p + r)
        require(gap > g > 0, lo, k, "comparison")
    y = x * w[1]
    r = (1 - (8 * a - 2) * x**2) * ((1 - 2 * y + Q("2.1") * z**4) / (1 + 2 * x)) ** 2
    require(0 < r < R, lo, "variance")
    E = max(49 * decay(u, False), decay(Q("4.5"), False))
    require(Q(".9") * E - R / (2 * lo * L) > W > 0, lo, "energy")
    q = decay(a, True)
    require(q < Q(".56"))
    v = max(0, 4 * a * (y - Q("4.1") * q**4) / (1 - 2 * y + Q("2.1") * q**4))
    require(Q(".266") - Q(".499") * (1 + v) / u < D, lo, "covariance")
    require(4 * a * (4 * q**4 + 10 * q**9) / (1 + 2 * q**4) < F, lo, "first mode")
    margin = 1 - R * (1 + D / W) - F
    require(margin > Q(".019"), lo, "margin")
    return margin


if __name__ == "__main__":
    rows = [list(map(Q, s.split())) for s in ROWS.strip().splitlines()]
    require(rows[0][0] == Q("5.55") and rows[-1][1] == 17)
    require(all(a[1] == b[0] for a, b in zip(rows, rows[1:])))
    require(all(lo < u and L >= 49 and 0 < x < Q(".63") for lo, u, L, x, *_ in rows))
    margins = [check(row) for row in rows]
    print(len(margins), "ranges. Least margin from printed bounds", min(margins))
