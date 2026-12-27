"""Check the constants in the short-time comparison on adjoint C3.

Run python verify/check_c3_bounds.py with Python 3.12 and requirements-papers.txt.
The checks cover exact identities, the worst scalar losses in the proof, and
outward enclosures for all three values used to force the derivative sign.
The argument with the radial equation and Hamilton's inequality is in the paper.
"""

from fractions import Fraction as Q
from itertools import combinations
from math import factorial, prod
from flint import arb, ctx
import sympy as sy

# Entries of the three-value table. The last three columns are decimal
# strings for exact outward comparison and for the print audit.
TABLE = (
    (1, 1, "7.96", "11.6", "354"),
    (2, 1, "22.7", "34.5", "1230"),
    (2, 2, "18.8", "98", "266"),
    (4, 1, "185", "304", "14870"),
    (4, 3, "248", "2872", "8210"),
    (8, 1, "12350", "23540", "2180000"),
)
T = Q(1, 64)
P = Q("9.8696")  # lower bound on pi^2


def require(ok, *args):
    if not ok:
        raise ArithmeticError(args)


def identities():
    x, y, z, k, c, p = sy.symbols("x y z k c p", positive=True)
    # Pair and triple terms in the square of the gradient of the polar density.
    # cos(r_i)=x, cos(r_j)=y. Sum and difference of the half angles.
    pair = (2 - x**2 - y**2) / (x - y) ** 2
    mean = 2 * (1 - x * y) / ((1 - x * y) ** 2 - (1 - x**2) * (1 - y**2))
    triple = sum((1 - i**2) / ((i - j) * (i - h)) for i, j, h in ((x, y, z), (y, z, x), (z, x, y)))
    require(sy.cancel(pair - mean + 1) == 0 and sy.cancel(triple + 1) == 0)
    require(
        sy.expand((2 * p + k) ** 2 + (p + k) ** 2 + k * k - 5 * p**2 - 6 * k * p - 3 * k**2) == 0
    )
    # The scalar cap equation, including the removable wall singularity.
    H = k * c / (y * (y + c))
    residual = (-sy.diff(H, y) - H**2 - H + k * (k - 1) / y**2) / H
    require(sy.cancel(residual + (c - 2 * k + (c - k + 1) * y / c) / (c + y)) == 0)
    require(
        sy.cancel((H.subs(y, x) - H) / (y - x) / H.subs(y, x) - (x + y + c) / (y * (y + c))) == 0
    )
    # Two upper caps. The logarithm and its first derivative agree at each join.
    Y = sy.symbols("Y", positive=True)
    low = (Y + 1 - y) / 2 + sy.log(y / 2) / 2
    middle = Y / 2 - y / 4
    high = Y**2 / (4 * y)
    for left, right, where in ((low, middle, 2), (middle, high, Y)):
        for order in (0, 1):
            require(sy.simplify(sy.diff(left - right, y, order).subs(y, where)) == 0)
    h = sy.diff(low, y)
    require(sy.cancel(-sy.diff(h, y) - h * h - h - 1 / (4 * y * y)) == Q(1, 4))
    require(sy.cancel((2 - y) * h - 1 / (4 * y) - 3 / (4 * y) - y / 2 + Q(3, 2)) == 0)
    # The change of variables in the product. x here stands for pi^2.
    t, r, ell = sy.symbols("t r ell", positive=True)
    u = (x - r * r) / (2 * t)
    w = sy.Function("w")
    f = w(u)
    one = t * t * (f.diff(t) - f.diff(r, 2) + (r / t - ell / r) * f.diff(r))
    expected = -r * r * sy.diff(w(y), y, 2) + ((ell + 1) * t - (x + r * r) / 2) * sy.diff(w(y), y)
    require(sy.simplify(one - expected.subs(y, u)) == 0)
    # The local exponential used for matching the two upper estimates.
    d = sy.symbols("d")
    B = sy.exp(25 + (x - 15) / (5 * t))
    lag = B.diff(t) - 4 * x * B.diff(x, 2) + (2 * x / t - 2 * d) * B.diff(x)
    require(sy.simplify(lag * 5 * t * t / B - (15 + x / 5 - 2 * d * t)) == 0)
    print("Radial conjugation, cap identities and joins checked")


def costs():
    pi2 = arb.pi() ** 2
    require(pi2 > arb(P.numerator) / P.denominator and pi2 < 10)
    sine = sum(Q((-6) ** i, factorial(2 * i + 1)) for i in range(6))
    require(sine == Q(1003, 3850) and 6 * sine**2 > Q(2, 5))
    # Pair entries in the lower bound, including the change of cost at r_i^2=7.5.
    require(2 + 24 / (P - 6) < Q("8.23") and 2 + 18 / (P - Q("4.5")) < Q("5.36"))
    require(T * (Q("4.5") + 8 * Q("8.23")) < Q("1.11") < P / 3)
    require(T * (2 + 16 * Q("8.23")) < Q("2.10") < Q("2.43") < P / 2 - Q("7.5") / 3)
    require(T * (2 + 16 * Q("5.36")) < Q("1.38") < P / 6)
    require(54 * Q(4, 3) <= 72 and 2 * 54 * T < 12)
    for m, ell, *_ in TABLE:
        k = Q(ell, 2)
        c = Q("1.2") if ell == 1 else Q("4.5")
        require(Q(m * (m - 2), 8) <= 6 and 3 + 6 * m + 3 * ell <= 54)
        require(1 - 2 * k / c <= 1 - (k - 1) / c)
        if ell >= 2:
            require(min(1 - 2 * k / c, (1 - max(k - 1, 0) / c) / 2) >= Q(1, 3))
    # Upper cost charged to a single M_i for small, middle and tail y_i.
    require(Q(1, 4) * (P - 4 * T) - Q("0.3") * T > Q("0.95") * P / 4)
    require(Q("1.2") ** 2 < Q(3, 2))  # 3/(4y)+y/2 >= sqrt(3/2)
    eps = Q(1, 150)
    require(4 * T / P < eps and Q(1, 2) - eps > Q(".49"))
    require(Q(3, 4) - Q(1, 36) - Q(2, 6) - eps > Q(".38"))
    require(Q(3, 4) - Q(1, 1600) - Q(2, 40) - eps > Q(".68"))
    require(16 * (Q(1, 60) + eps) < Q(".374") < Q(".38"))
    require(16 * (Q(1, 40) + eps) < Q(".507") < Q(".68"))
    require(16 * (Q(1, 40) + 2 * T / (P - 40 * T)) < Q(".46") < Q(".49"))
    # Attractive short roots. The worst fractions are at the smallest allowed P.
    require(2 * (Q(1, 40) + eps) < Q(".064"))
    require(P - 4 * T > P / 4)
    require((3 * P / 32) / ((P - 2 * T) / 4) < Q(".38"))
    require((P / 32) / ((P - 40 * T) / 4) < Q(".14") and Q(1, 36) < Q(".14"))
    require(Q(".38") - Q(".064") - 2 * Q(".14") > Q(".03"))
    require(Q(".95") - Q(".064") - 2 * Q(".38") > Q(".03"))
    require(Q(".03") * 3 * 18 > Q(3, 2))
    # The local upper cap and the exponential matching factor.
    require((P - Q("7.5")) / (2 * T) > 75 and (P - 5) / (2 * T) > 155)
    require(17 + Q(400, 75) + Q(400, 155) < 25 and 15 - 12 - 108 * T > 0)
    print("Lower and upper residual margins checked by rational bounds")


def amplitude(turns, m, ell, cut=False):
    """Regular part of the inverse Jacobian. Inputs are in units of pi."""
    factors = [(u, ell) for u in turns[1 if cut else 0 :]]
    for u, v in combinations(turns, 2):
        factors.extend((((u + v) / 2, m), ((u - v) / 2, m)))
    return prod(x.sinc_pi() ** (-n) for x, n in factors).sqrt()


def table():
    pi = arb.pi()
    top = pi**2
    a = pi / 4
    step = arb(2) / 5
    right = a + step
    s0 = top + 2 * a**2
    s1 = top + 2 * right**2
    t = arb(1) / 64
    require(s0 < 12 and s1 < 15 and pi - 3 * t / pi > right)

    def y(x):
        return (top - x**2) / (2 * t)

    def bump(s):
        return 1 + (25 + (s - 15) / (5 * t)).exp()

    require(min(y(0), y(3 * a), y(right)) > 6)
    for m, ell, lower, upper, other in TABLE:
        u = amplitude([arb(1), arb(1) / 4, arb(1) / 4], m, ell, True)
        v = amplitude([arb(0), arb(3) / 4, arb(3) / 4], m, ell)
        w = amplitude([arb(1), right / pi, right / pi], m, ell, True)
        c = arb(6) / 5 if ell == 1 else arb(9) / 2
        bottom = u * (pi / c.sqrt()) ** ell * (y(a) / (y(a) + c)) ** ell
        bottom *= (-(2 * s0 / 3 + arb(1) / 4) * t - 36 * t**2).exp() * (
            1 - ((s0 - 12) / (4 * t)).exp()
        )
        if ell == 1:
            v *= (9 / y(0) + 18 / y(3 * a)).exp() * bump(s0)
            w *= (top / 2).sqrt() * (arb(7) / 2 + 18 / y(right)).exp() * bump(s1)
        else:
            w *= (pi / arb(ell).sqrt()) ** ell * (arb(ell) / 2).exp()
        lo, hi, up = map(arb, (lower, upper, other))
        require(bottom > lo and v < hi and w < up, m, ell, bottom, v, w)
        ratio = hi / lo / 8**ell
        margin = a - t / step * (up / lo).log() - 3 * a * ratio
        require(ratio < arb(1) / 4 and margin > arb(1) / 50, m, ell, ratio, margin)
        print("Bounds", m, ell, lower, upper, other, "margin", margin.str(14))


if __name__ == "__main__":
    ctx.prec = 192
    identities()
    costs()
    table()
