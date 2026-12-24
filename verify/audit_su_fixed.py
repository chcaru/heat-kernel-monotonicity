"""Exact diagnostics for the two moment calculations in su-fixed.tex.

Run with the Python standard library. This does not check the interval proof.
"""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod


def demand(ok, *why):
    if not ok:
        raise ArithmeticError(why)


def vand(x):
    return prod(i - j for i, j in combinations(x, 2))


def dim(p):
    value, res = divmod(
        vand([x - i for i, x in enumerate(p)]),
        prod(factorial(i) for i in range(len(p))),
    )
    demand(res == 0)
    return value


def characters():
    count = 0
    for n in range(3, 14):
        rho = [F(n - 1 - 2 * i, 2) for i in range(n)]
        c = sum(x * x for x in rho)
        for height in combinations_with_replacement(range(1, n), 3):
            p = [sum(j > i for j in height) for i in range(n)]
            d = dim(p)
            M = [F(0)] * 5
            for s in product(*(range(y, x + 1) for x, y in zip(p, p[1:]))):
                frequency = F(sum(p), n) - (sum(p) - sum(s))
                weight = F(dim(s), d)
                for i in range(5):
                    M[i] += weight * frequency**i
            mu = [x + y - F(sum(p), n) for x, y in zip(p, rho, strict=True)]
            C = sum(x * x for x in mu) - c
            p3 = sum(x**3 for x in mu)
            p4 = sum(x**4 - y**4 for x, y in zip(mu, rho, strict=True))
            den = n * (n + 1)
            demand(M[:3] == [1, 0, C / den])
            demand(M[3] == -2 * p3 / (den * (n + 2)))
            demand(
                M[4]
                == (3 * C**2 + 6 * c * C + 6 * p4) / (den * (n + 2) * (n + 3))
                - (n - 1) * M[2] / 2
            )
            demand(p4 <= n**2 * C / 2 + F(n, n - 1) * C**2)
            count += 1
    return count


def ensemble(n, r, kind):
    # The polynomial norm identities hold for any symmetric finite support
    # supplied with positive even weights. No truncation claim for a Gaussian.
    def w(i):
        return [1, 1 + i * i, 2 ** (r * r - i * i)][kind]

    def moments(j):
        den = ss = qq = cc = 0
        for x in combinations(range(-r, r + 1), j):
            weight = vand(x) ** 2 * prod(w(i) for i in x)
            den += weight
            S = sum(x)
            ss += weight * S**2
            qq += weight * sum(i * i for i in x)
            cc += weight * sum((j * i - S) ** 3 for i in x) ** 2
        return F(ss, den), F(qq, den), F(cc, j**6 * den)

    (a, _, _), (b, _, _), (v, q, moment), (d, _, _), (e, _, _) = map(
        moments, range(n - 2, n + 3)
    )
    h = F(1, n)
    A = (1 + 2 * h * h) * (b + v + d) - 3 * h * (q + d - b)
    value = v * (
        A * A
        + (1 - 3 * h + 2 * h * h) ** 2 * d * e
        + (-1 + 4 * h * h) ** 2 * b * d
        + (1 + 3 * h + 2 * h * h) ** 2 * b * a
    )
    demand(value == moment, n, r, kind)


if __name__ == "__main__":
    print("Character moment checks", characters())
    tests = 0
    for n in range(3, 10):
        for r in (6, 7):
            for kind in range(3):
                ensemble(n, r, kind)
                tests += 1
    print("Symmetric ensemble checks", tests)
