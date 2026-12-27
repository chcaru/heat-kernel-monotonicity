"""A short exact certificate of an interior minimum and a final rise in SU(4).

See the degree-four example in paper/su-projections.tex. No numerical or
special-function libraries are needed. Laurent coefficients are integers.
The enclosures below use only integer operations and fractions.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import factorial, prod

TURN = (-1, 11, -5, -5)


def check(cond, message):
    if not cond:
        raise ArithmeticError(message)


def multiply(a, b):
    result = Counter()
    for k, u in a.items():
        for j, v in b.items():
            result[k + j] += u * v
    return result


def dual(a):
    return Counter({-k: v for k, v in a.items()})


def expansion():
    """Pairing each nonreal character with its dual implements 2 Re."""
    one = Counter({0: 1})
    x = Counter(TURN)
    y = Counter(TURN[i] + TURN[j] for i in range(4) for j in range(i))
    bx = dual(x)
    xx = multiply(x, bx)
    sym = multiply(x, x)
    sym.subtract(y)
    hook = multiply(x, y)
    hook.subtract(bx)
    last = multiply(y, y)
    last.subtract(xx)
    adj = xx.copy()
    adj.subtract(one)
    rows = {0: one, 15: x + bx, 20: y, 32: adj, 36: sym + dual(sym),
            39: hook + dual(hook), 48: last}
    factor = {0: 1, 15: 4, 20: 6, 32: 15, 36: 10, 39: 20, 48: 20}
    return {p: Counter({k: v * factor[p] for k, v in row.items()}) for p, row in rows.items()}


@cache
def branching(lam):
    """Branch GL(n) to GL(n-1) through all interlacing integer rows."""
    if len(lam) == 1:
        return Counter({TURN[0] * lam[0]: 1})
    result = Counter()
    for mu in product(*(range(b, a + 1) for a, b in zip(lam, lam[1:]))):
        shift = TURN[len(lam) - 1] * (sum(lam) - sum(mu))
        for k, mult in branching(mu).items():
            result[k + shift] += mult
    return result


def shell(width):
    rows = {}
    for i in range(width + 1):
        for j in range(i + 1):
            lam = (width, i, j, 0)
            diffs = [lam[a] - lam[b] for a in range(4) for b in range(a + 1, 4)]
            p = 4 * (sum(x*x for x in lam) + sum(diffs)) - sum(lam)**2
            dim = prod(Q(lam[a] - lam[b] + b - a, b - a)
                       for a in range(4) for b in range(a + 1, 4))
            counts = branching(lam)
            check(dim.denominator == 1 and dim == sum(counts.values()), "dimension")
            for k, v in counts.items():
                check(abs(k) <= 11 * width, "frequency")
                rows.setdefault(p, Counter())[k] += v * int(dim)
    return rows


def adjacent(value, digits):
    return Q(value, 10**digits), Q(value + 1, 10**digits)


def atan_sum(m, n):
    return sum(Q((-1)**j, (2*j + 1) * m**(2*j + 1)) for j in range(n + 1))


def constants():
    # The alternating sums through odd and even indices are lower and
    # upper bounds. Machin's identity is pi = 16 atan(1/5) - 4 atan(1/239).
    pi = adjacent(31415926, 7)
    check(pi[0] < 16*atan_sum(5, 7) - 4*atan_sum(239, 6)
          < 16*atan_sum(5, 6) - 4*atan_sum(239, 7) < pi[1], "pi")
    q = adjacent(6872892787, 10)
    lower = sum(Q(-3, 8)**j / factorial(j) for j in range(10))
    check(q[0] < lower < lower + Q(3, 8)**10 / factorial(10) < q[1], "exp(-3/8)")
    c1 = adjacent(92387953, 8)
    c2 = adjacent(70710678, 8)
    c3 = adjacent(38268343, 8)
    check(0 < c3[0] < c3[1] < c2[0] < c2[1] < c1[0] < c1[1] < 1, "order")
    check(2*c2[0]**2 < 1 < 2*c2[1]**2, "cos(pi/4)")
    check(0 < 2*(2*c1[0]**2 - 1)**2 < 1 < 2*(2*c1[1]**2 - 1)**2, "cos(pi/8)")
    check(0 < 2*(1 - 2*c3[1]**2)**2 < 1 < 2*(1 - 2*c3[0]**2)**2, "cos(3pi/8)")
    check(11*pi[1]/8 < Q(22, 5), "frequency scale")
    return pi, q, ((Q(1), Q(1)), c1, c2, c3, (Q(0), Q(0)))


def cosine(k, c):
    k = min(k % 16, -k % 16)
    if k <= 4:
        return c[k]
    a, b = c[8-k]
    return -b, -a


def endpoint(rows, r, pi, q, c):
    """Differentiate z^k by shifting the cosine index by 4r."""
    lo = hi = Q(0)
    for p, row in rows.items():
        coef = [u**p * (v/8)**r for u, v in zip(q, pi)]
        for k, mult in row.items():
            terms = [mult * k**r * a * b for a in coef for b in cosine(k + 4*r, c)]
            lo += min(terms)
            hi += max(terms)
    return lo, hi


# Entries: lower integer parts of 10^6 G'_p(1), 10^6 G''_p(1),
# then a strict upper bound on 10^3 times the absolute third moment.
TABLE = {
    15: (6131, 287054, 2765),
    20: (-3686, 124481, 576),
    32: (289, -14554, 113),
    36: (-61, 3061, 26),
    39: (-16, -1087, 36),
    48: (1, -49, 1),
}


def table_bounds(low, pi, q, c):
    check(set(low) == {0, *TABLE}, "low exponents")
    for p, (a, b, d) in TABLE.items():
        for r, k in [(1, a), (2, b)]:
            lo, hi = endpoint({p: low[p]}, r, pi, q, c)
            check(k < lo*10**6 < hi*10**6 < k + 1, f"jet {p}, {r}")
        moment = sum(abs(k)**3 * v for k, v in low[p].items()) * q[1]**p * (pi[1]/8)**3
        check(1000 * moment < d, f"third moment {p}")
        print(f"{p:2}  {a:5}  {b:6}  {d:4}")

    # All subsequent small-parameter bounds use only the printed integers.
    first = sum(a for a, b, d in TABLE.values())
    second = sum(b for a, b, d in TABLE.values())
    check(2650 < first < first + len(TABLE) < 2670, "first derivative")
    check(398000 < second < second + len(TABLE) < 400000, "second derivative")
    check(sum(d for a, b, d in TABLE.values()) < 3600, "uniform third derivative")
    check(TABLE[15][0] + 1 < 6140 and TABLE[15][1] > 287000 and TABLE[15][2] < 2800,
          "leading character")
    check(TABLE[20][0] + 1 < -3680 and TABLE[20][1] > 124000 and TABLE[20][2] < 580,
          "next character")
    check(TABLE[15][1] + sum(min(0, b) for a, b, d in TABLE.values()) > 270000,
          "uniform second derivative at the endpoint")
    for j, limit in enumerate((6700, 340000, 3400)):
        val = sum((p - 15) * max(abs(t[j]), abs(t[j] + (j < 2)))
                  for p, t in TABLE.items() if p > 20)
        check(val < limit, f"weighted row {j}")


def tails(q, third):
    mass = {p: sum(row.values()) for p, row in third.items()}
    check(mass == {55: 2592, 60: 4096, 63: 800, 64: 4050, 71: 7200, 84: 2500},
          "width 3")
    check(sum(v*q[1]**p for p, v in mass.items()) < Q(".000004"), "third shell mass")
    # L >= 4. Shell ratios decrease, including the extra factor
    # 4L(L+4) in the normalized mixed derivative. Here q^(2L(L+6))
    # bounds the exponential, with first ratio q^30.
    b4 = Q(25 * 7**12, 324**2) * q[1]**80
    ratio = Q(5, 4)**3 * Q(6, 5)**2 * Q(8, 7)**12 * q[1]**30
    check(ratio < Q(".001"), "majorant ratio")
    a = Q(22, 5)
    for r, w3, w4, limit in [(1, 1, 1, ".00006"), (2, 1, 1, ".0008"), (1, 84, 128, ".006")]:
        bound = (3*a)**r * w3 * Q(".000004") + (4*a)**r * w4 * b4 / Q(".999")
        check(bound < Q(limit), f"tail {r}, {w3}")
    print("Derivative tails below 0.00006, 0.0008 and 0.006.")


def conclusions():
    h = Q(1, 40)
    check(Q(".270") - Q("3.6")*h - Q(".0008") > Q(1, 6), "convexity")
    # Upper quadratic in 1-s for the normalized mixed derivative.
    # Its slope is largest at h=1/40.
    check(-5*Q(".00368") + Q(".0067") + Q(".006") < -Q(1, 200)
          and -5*Q(".124") + Q(".34") + (5*Q(".58") + Q("3.4"))*h < 0,
          "mixed derivative")
    check(Q(".00614") - Q(".287")*h + Q("1.4")*h**2 < -Q(1, 10000), "left endpoint")
    check(Q(".00267") - Q(".398")/100 + Q("1.8")/100**2 + Q(".00006") < -Q(1, 1000),
          "negative derivative at the first time")
    check(Q(".00265") - Q(".4")/200 - Q("1.8")/200**2 - Q(".00006") > Q(1, 2000),
          "uniform positive derivative")
    print("F_ss > 1/6 and F_sv/v^4 < -1/200 for 39/40 <= s <= 1, 0 < v <= 1.")
    print("One critical point on this interval. It moves strictly toward the pole.")
    print("At t=3/2 the critical point lies in (99/100,199/200).")
    print("For t >= 3/2 and 199/200 <= s <= 1, k_t'(s) > exp(-15(t-3/2)/4)/2000.")


def main():
    pi, q, c = constants()
    low = expansion()
    shells = [shell(w) for w in range(4)]
    check(low == {p: row for group in shells[:3] for p, row in group.items()},
          "low character expansion")
    check(all(row == dual(row) for row in low.values()), "dual pairs")
    print("Matched the Laurent expansion with all 10 characters of widths 0, 1, 2.")
    table_bounds(low, pi, q, c)
    tails(q, shells[3])
    conclusions()


if __name__ == "__main__":
    main()
