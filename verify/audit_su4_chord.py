"""Independent all-time check of the SU(4) endpoint test.

Use a shifted winding condition and confluent column derivatives, then
bound the exponential sum by local Taylor polynomials. For late times use
Jacobi-Trudi and for the root bracket require overlap of both methods.
"""

from collections import defaultdict
from itertools import permutations, product
from math import comb, factorial, prod

from flint import arb, ctx, fmpq as Q

import audit_su4_interval as jt
from check_heat_normalization import gamma


W = [Q(x, 16) for x in (5, 5, 1, -11)]
R = Q(143, 144)
START = Q(9, 8)
L = Q(35, 4)
N = 4
ORDER = 18
WIDTH = 10


def polynomial(x, a, k):
    """exp(T*x^2) times derivative k of x^a exp(-T*x^2), in T."""
    if k == 0:
        return [x**a]
    if k == 1:
        return [a * x ** max(a - 1, 0), -2 * x ** (a + 1)]
    assert k == 2
    return [a * (a - 1) * x ** max(a - 2, 0), -(4 * a + 2) * x**a, 4 * x ** (a + 2)]


def product_poly(a, b):
    c = [Q(0)] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i + j] += u * v
    return c


def table(r):
    # Use shifts of total -1 after adding one to the last turn.
    y = [a * r + int(i == 3) for i, a in enumerate(W)]
    assert all(abs(a) < Q(1, 3) for a in y) and sum(y) == 1
    orders = [sum(x == z for z in y[i + 1 :]) for i, x in enumerate(y)]
    assert orders == ([2, 1, 0, 0] if r == 1 else [1, 0, 0, 0])
    denominator = -arb(prod(factorial(k) for k in orders))
    for i, a in enumerate(y):
        for b in y[i + 1 :]:
            denominator *= arb.pi() if a == b else arb(a - b).sin_pi()
    assert denominator > Q(1, 3000)
    cols = {
        (i, h, a): polynomial(x + h, a, orders[i])
        for i, x in enumerate(y)
        for h in range(-N, N + 1)
        for a in range(4)
    }
    ref = sum((R * x) ** 2 for x in W)
    assert ref < 1
    result = defaultdict(lambda: [Q(0)] * 4)
    for k in product(range(-N, N + 1), repeat=4):
        if sum(k) != -1:
            continue
        d = sum((x + h) ** 2 for x, h in zip(y, k, strict=True)) - ref
        assert d >= 0
        row = result[d]
        for p in permutations(range(4)):
            # Row i has exponent 3-i.
            sgn = (-1) ** sum(x < z for i, x in enumerate(p) for z in p[i + 1 :])
            c = [Q(sgn)]
            for i, h in enumerate(k):
                c = product_poly(c, cols[i, h, p[i]])
            for j, v in enumerate(c):
                row[j] += v
    return {d: [v / denominator for v in row] for d, row in result.items() if any(row)}


def outside(t):
    # m=max|k|>=5. The cost above the common reference is at least
    # (m-1/3)^2-1 >= m(m-1). A column of order j is bounded by
    # (m+1)^3 * (5*T*(m+1))^j, and the sum of the orders is <= 3.
    # There are 24 permutations and at most (2m+1)^3 configurations.
    m = N + 1
    first = (
        3000
        * 24
        * (2 * m + 1) ** 3
        * (m + 1) ** 15
        * (5 * t) ** 3
        * (-t * m * (m - 1)).exp()
    )
    ratio = (
        (arb(m + 2) / (m + 1)) ** 15
        * (arb(2 * m + 3) / (2 * m + 1)) ** 3
        * (-2 * m * t).exp()
    )
    assert ratio < arb(1) / 2
    return 2 * first


def evaluate(table, t):
    tail = outside(t)
    return arb(0, tail.upper()) + sum(
        (a + t * (b + t * (c + t * d))) * (-h * t).exp()
        for h, (a, b, c, d) in table.items()
    )


def panel(rows, lo, r):
    # Taylor at lo, with a separate bound on the exponential remainder.
    co = [arb(0)] * (ORDER + 4)
    rem = arb(0)
    delta = r - lo
    for x, (a, b, c, d) in rows:
        f = (-x * lo).exp()
        g = [
            a + lo * (b + lo * (c + lo * d)),
            b + lo * (2 * c + 3 * lo * d),
            c + 3 * lo * d,
            d,
        ]
        bound = sum(abs(val) * delta**i for i, val in enumerate(g))
        err = f * bound
        if err < arb("1e-28"):
            rem += err
            continue
        exp_term = f
        for i in range(ORDER + 1):
            for j, z in enumerate(g):
                co[i + j] += exp_term * z
            exp_term *= -x / (i + 1)
        rem += abs(exp_term) * delta ** (ORDER + 1) * bound
    # Power basis on [0,delta] converted to Bernstein coefficients.
    deg = len(co) - 1
    scaled = [c * delta**i / comb(deg, i) for i, c in enumerate(co)]
    for i in range(deg + 1):
        if not (sum(scaled[k] * comb(i, k) for k in range(i + 1)) > rem + arb("1e-7")):
            return False
    return True


def early(inner, full):
    rows = [(arb(d), a) for d, a in inner.items()]
    rows += [(arb(d), [-v for v in a]) for d, a in full.items()]
    assert arb.pi() ** 2 / START > L
    assert 2 * outside(arb(L)) < arb("1e-45")
    stop = 2048
    pending = [(arb(L), arb(stop))]
    count = 0
    while pending:
        lo, r = pending.pop()
        if panel(rows, lo, r):
            count += 1
        else:
            assert r - lo > arb(1) / 128, (lo, r)
            m = (lo + r) / 2
            pending.extend([(m, r), (lo, m)])
    print(count, "Taylor panels on [35/4, 2048].")
    # Beyond the last panel each monomial with d>0 decreases absolutely.
    assert inner[0][0] > 1 and all(v == 0 for v in inner[0][1:])
    mass = arb(0)
    for x, row in rows:
        if x == 0:
            continue
        assert x * stop > 3
        mass += sum(abs(v) * stop**i for i, v in enumerate(row)) * (-x * stop).exp()
    assert mass < arb(1) / 10
    print("Constant term dominates the tail beyond 2048.")


def spectral(inner, full):
    rows = jt.rows(WIDTH)
    a = arb(START)
    levels = {}
    for p, row in rows.items():
        levels[p] = sum(
            m * ((arb(k) / 8).cos_pi() - (R * arb(k) / 8).cos_pi())
            for k, m in row.items()
        )

    def shell(n):
        return 8 * n * (n + 4) * (n + 1) ** 14 * (-a * n * (n + 6) / 2).exp()

    # The shell ratio decreases. Bound both signed levels together.
    assert shell(WIDTH + 1) / shell(WIDTH) < arb(1) / 2
    err = 2 * shell(WIDTH)
    assert err < arb("1e-21")
    for i in range(16):
        z = (arb(i) / 16).union(arb(i + 1) / 16)
        derivative = sum(
            (p - 15) * c * (-a * p / 4).exp() * (z ** (p - 20) if p > 20 else 1)
            for p, c in levels.items()
            if p > 15
        )
        assert derivative + err < -arb("5e-5")
    print("16 intervals certify the normalized derivative for t >= 9/8.")
    for left, sign in [(1211212990849, -1), (1211212990850, 1)]:
        t = arb(left) / 10**12
        spectral_sum = sum(c * (-t * p / 4).exp() for p, c in levels.items()) + arb(
            0, err.upper()
        )
        T = arb.pi() ** 2 / t
        factor = (-T * sum((R * x) ** 2 for x in W)).exp() / gamma(4, T)
        image_sum = factor * (evaluate(full, T) - evaluate(inner, T))
        assert sign * image_sum > arb("1e-17")
        assert sign * spectral_sum > arb("1e-17")
        assert (spectral_sum - image_sum).contains(0) and abs(
            spectral_sum - image_sum
        ) < arb("1e-21")
        print(left, "/ 1e12", spectral_sum.str(10), image_sum.str(10))


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    ctx.prec = 480
    inner, full = table(R), table(Q(1))
    early(inner, full)
    spectral(inner, full)


if __name__ == "__main__":
    main()
