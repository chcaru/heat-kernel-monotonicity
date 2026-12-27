"""Second check of all six C3 sign certificates (Python 3.12, python-flint 0.9).

Use the divergence-form calculation in audit_c3, without the primary
root-string implementation. Time signs use Z[sqrt(2)] on a rationally
enlarged interval. Spatial signs use integer matrix products at points,
Taylor bounds for the radial Hessian and the subdivision in audit_isolated.
No hardware floating point or Arb in the sign tests.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from math import comb, factorial, lcm, prod
from sys import argv

from flint import fmpq as Q, fmpz_mat

from audit_c3 import recover
from audit_isolated import (
    A,
    B,
    C,
    D,
    E,
    F,
    GRID,
    ONE,
    PI,
    S,
    SECOND,
    Z,
    cosine,
    demand,
    divide,
    exponential,
    integer_cover,
    mul,
    plus,
    root,
    scalar,
    scale,
)
from audit_psp3 import diff, positive, qs

# m, ell, C_0, number of weights, 10^14 L, sign change on [0, .882497].
CASES = [
    (1, 1, 420, 380, 34312699828628, 331),
    (2, 1, 500, 432, 28483637843474, 416),
    (2, 2, 520, 422, 37203870245436, 397),
    (4, 1, 580, 430, 21277627172794, 516),
    (4, 3, 600, 390, 30951317063628, 483),
    (8, 1, 800, 489, 14050464852273, 760),
]
U, DEN = 882497, 10**6
UNIT = 10**14
BIG = 1 << 512


def ceildiv(a, b):
    return -((-a) // b)


def powers(n, d, maximum, upper):
    """Bounds in units of BIG. Guard digits keep far-tail sums small."""
    divide_int = ceildiv if upper else int.__floordiv__
    seq = [BIG]
    for _ in range(maximum):
        seq.append(divide_int(seq[-1] * n, d))
    return seq


def dimensions(m, ell):
    """Precompute the factors in the dimension product on shells a <= 74."""
    rho = 2 * m + ell, m + ell, ell
    factors = []
    for i, ri in enumerate(rho):
        factors.append((i, i, 0, ell, ri))
        for j in range(i):
            for s in (-1, 1):
                factors.append((j, i, s, m, rho[j] + s * ri))
    tables = []
    divisor = 1
    for i, j, sign, multiplicity, r in factors:
        offsets = [r] + [r + 2 * k - multiplicity for k in range(1, multiplicity)]
        demand(min(offsets) >= 1)
        table = [prod(v + 2 * h for v in offsets) for h in range(149)]
        tables.append((i, j, sign, table))
        divisor *= table[0]

    def data(p):
        numerator = prod(tt[p[i] + s * p[j]] for i, j, s, tt in tables)
        d, rem = divmod(numerator, divisor)
        demand(rem == 0)
        return sum(v * (v + r) for v, r in zip(p, rho)), d

    return data


def tails(data, c0, d0, cut, lo, hi):
    # The bound for a >= 75 in Section 9, with q <= .883 < exp(-.12).
    def bound(a):
        return 64 * a**5 * (4 * a + 1) ** 51

    demand(exponential(scalar(1, 8))[1] * DEN < U * S)
    demand(hi * DEN < U * S and lo >= 0)
    demand(2 * 76**56 * 883**151 < 75**56 * 1000**151)
    demand(bound(75) * 883**5597 * 10**140 < 1000**5597)
    large = ceildiv(BIG, 10**140)
    cost = data((74, 74, 74))[0]
    u = powers(U, DEN, cost, True)
    q = powers(hi, S, cost, True)
    time = bracket = space = 0
    retained = set()
    for a in range(1, 75):
        for b in range(a + 1):
            for h in range(b + 1):
                if (a + b + h) % 2:
                    continue
                p = a, b, h
                c, d = data(p)
                k = c - c0
                demand(0 <= k <= cost)
                if c <= cut:
                    retained.add(p)
                    continue
                time += 2 * a * d * k * u[k]
                bracket += 2 * a * d * q[k]
                space += a**3 * d * q[k]
    t, z, e = [ceildiv(v, d0) + large for v in (time, bracket, space)]
    demand(t * 10**10 < BIG and z * 10**20 < BIG, "time tails")
    return retained, e


def recover_signs(m, ell, cut, count, left):
    data = dimensions(m, ell)
    c0, d0 = data((1, 1, 0))
    demand(c0 == 2 + 3 * m + 2 * ell and c0 <= 28)
    t0, t1 = [exponential(scalar(x, UNIT)) for x in (left, left + 1)]
    remaining, tail = tails(data, c0, d0, cut, t1[0], t0[1])
    demand(len(remaining) == count)
    n = cut - c0
    lower = powers(t1[0], S, n, False)
    upper = powers(t0[1], S, n, True)
    # 2 sin(k pi/4) in the basis 1, sqrt(2).
    trig = [Z, (0, 1), (2, 0), (0, 1), Z, (0, -1), (-2, 0), (0, -1)]
    poly = [(Q(0), Q(0)) for _ in range(n + 1)]
    waves = defaultdict(lambda: Z)
    for p, cost, ref in recover(m, ell, cut):
        remaining.remove(p)
        demand(data(p) == (cost, sum(ref.values())), p, "cost or mass")
        k = cost - c0
        for orbit, w in ref.items():
            demand(w > 0 and orbit[0] <= p[0])
            if not orbit[0]:
                continue
            # One copy for each permutation, repetitions included.
            f = w / (6 * d0)
            up = int((f * upper[k]).ceil())
            low = int((f * lower[k]).floor())
            x = y = 0
            for i, j, h in permutations(orbit):
                waves[i, j, h] = plus(waves[i, j, h], (low, up))
                # Product to sum BEFORE differentiating in the common angle.
                for v in (j + h, j - h):
                    a, b = trig[v % 8]
                    u = (-1) ** (i + 1) * v
                    x += u * a
                    y += u * b
            poly[k] = plus(poly[k], (f * x / 4, f * y / 4))
    demand(not remaining)
    return poly, waves, tail, (t0, t1)


def check_time(poly, endpoints, change):
    n = len(poly) - 1
    common = lcm(*(int(x.denominator) for pair in poly for x in pair))
    # Integer coefficients of common * (DEN*(1+v))^n * T_N(U*v/(DEN*(1+v))).
    x, y = [0] * (n + 1), [0] * (n + 1)
    unit = DEN**n
    factor = unit
    for j, (c, d) in enumerate(poly):
        for i in range(j, 0, -1):
            x[i] += x[i - 1]
            y[i] += y[i - 1]
        x[j] += int(common * c) * factor
        y[j] += int(common * d) * factor
        if j < n:
            factor = (factor // DEN) * U
    for j, pair in enumerate(zip(x, y)):
        margin = (common * unit * comb(n, j), 0)
        demand(
            positive(diff(qs(pair, (1 if j < change else -1) * 10**6), margin)),
            "sign change or margin",
            j,
        )
    sqrt2 = root(scalar(2))

    def enclose(c):
        return scalar(int(c.numerator), int(c.denominator))

    for sign, q in zip((-1, 1), endpoints):
        v = Z
        for a, b in reversed(poly):
            v = plus(mul(v, q), plus(enclose(a), mul(enclose(b), sqrt2)))
        demand(scale(v, sign)[0] * 10**16 > S, "endpoint", sign, v)
    print(
        "Algebraic signs", n + 1, "switch", change, "and two endpoints OK", flush=True
    )


# The degree-two Taylor approximation of each radial Hessian entry needs
# centered kernel derivatives through order 5 and global bounds through 6.
def indices(k):
    return [
        tuple(t.count(i) for i in range(3))
        for t in combinations_with_replacement(range(3), k)
    ]


def add(x, y):
    return x[0] + y[0], x[1] + y[1], x[2] + y[2]


def monomial(x, j):
    return x[0] ** j[0] * x[1] ** j[1] * x[2] ** j[2]


ORDERS = [a for k in range(7) for a in indices(k)]
UNIT_VECTORS = indices(1)
ZERO = (0, 0, 0)
TRIG_ERR = 1 << 34


@lru_cache(None)
def trig(j):
    """Lower fixed-point approximation to cos(pi j/(2 GRID))."""
    j %= 4 * GRID
    j = min(j, 4 * GRID - j)
    s = 1
    if j > GRID:
        s = -1
        j = 2 * GRID - j
    c = root(divide(plus(ONE, cosine(j)), 2)) if j % 2 else cosine(j // 2)
    a, b = scale(c, s)
    a, b = max(a, -S), min(b, S)
    demand(0 <= b - a <= TRIG_ERR, j, a, b)
    return a


def tensor(waves, tail):
    # All retained weights are scaled by S. Approximate each by its lower
    # bound. Positive masses bound the error of replacing three cosines
    # by their lower approximations via a telescoping product.
    coeff = {}
    for nu, (low, high) in waves.items():
        demand(0 <= low <= high and max(nu) > 0)
        if high * max(nu) ** 3 * 10**14 < BIG:
            tail += high * max(nu) ** 3
        else:
            coeff[nu] = low * S // BIG, ceildiv(high * S, BIG)
    demand(10**11 * tail < BIG, "discarded tail")
    err = ceildiv(S * tail, BIG)
    print("Retained", len(coeff), "angular tail < 1e-11", flush=True)
    size = 1 + max(max(nu) for nu in coeff)
    W = fmpz_mat(size * size, size)
    for (a, b, c), (w, _) in coeff.items():
        W[size * a + b, c] = w
    moment, error = {}, {}
    for j in ORDERS:
        low = high = 0
        for nu, (a, b) in coeff.items():
            v = monomial(nu, j)
            low += a * v
            high += b * v
        moment[j] = high
        error[j] = (high - low) + ceildiv(3 * TRIG_ERR * low, S) + 1

    @lru_cache(8192)
    def axis(x):
        return fmpz_mat(
            size,
            6,
            [i**h * trig(i * x + h * GRID) for i in range(size) for h in range(6)],
        )

    @lru_cache(2048)
    def third(z):
        # (x,y,z derivative) -> (z derivative,x,y).
        M = (W * axis(z)).transpose()
        return fmpz_mat(6 * size, size, M.entries())

    @lru_cache(2048)
    def both(y, z):
        # (z derivative,x,y derivative) -> (y derivative,z derivative,x).
        M = (third(z) * axis(y)).transpose()
        return fmpz_mat(36, size, M.entries())

    def partials(point, degree):
        x, y, z = point
        M = both(y, z) * axis(x)
        vals = {}
        for i, j, k in ORDERS:
            if i + j + k > degree:
                break
            u = int(M[j * 6 + k, i]) // (S**3)
            e = error[i, j, k]
            vals[i, j, k] = (u - e, u + e)
        return vals

    return partials, moment, err


def tester(partials, moment, err):
    # At x in radians write R = pi V = -x.grad(P). Its partial of
    # multiorder j equals -x.grad(P_j) - |j| P_j. Only apply the Taylor
    # expansion to the retained polynomial, adding the tail separately.
    Rbound = {}
    for j in indices(5):
        Rbound[j] = 5 * moment[j] + ceildiv(
            PI[1] * sum(moment[add(j, e)] for e in UNIT_VECTORS), S
        )
    correction = {k: ceildiv((k * S + 3 * PI[1]) * err, S) for k in range(3)}

    def calc(box, orders):
        pt = tuple(a + b for a, b in box)
        center = [divide(scale(PI, u), 2 * GRID) for u in pt]
        width = tuple(ceildiv(PI[1] * (b - a), 2 * GRID) for a, b in box)
        degree = max(map(sum, orders))
        demand(degree <= 2)
        val = partials(pt, 5 if max(width) else degree + 1)

        @lru_cache(None)
        def radial(j):
            v = scale(val[j], sum(j))
            for x, e in zip(center, UNIT_VECTORS):
                v = plus(v, mul(x, val[add(j, e)]))
            return scale(v, -1)

        weights = []
        if max(width):
            demand(degree == 2 and min(map(sum, orders)) == 2)
            for k in range(1, 4):
                for g in indices(k):
                    w = ceildiv(
                        monomial(width, g), S ** (k - 1) * prod(factorial(e) for e in g)
                    )
                    if w:
                        weights.append((g, k, w))
        result = []
        for j in orders:
            radius = correction[sum(j)]
            for g, k, w in weights:
                u = add(j, g)
                if k == 3:
                    bound = Rbound[u]
                else:
                    a, b = radial(u)
                    bound = max(-a, b)
                radius += ceildiv(bound * w, S)
            result.append(plus(radial(j), (-radius, radius)))
        return result

    return calc


def critical(partials, calc, err):
    def vertex(y):
        v = partials(tuple(2 * i for i in y), 2)
        return {j: plus(x, (-err, err)) for j, x in v.items()}

    p = {y: vertex(y) for y in [A, B, C, E, F]}
    order = [C, E, B, F, A]
    for x, y in zip(order, order[1:]):
        demand(p[x][ZERO][1] < p[y][ZERO][0], "level", x, y)
    xx, yy, zz, yz = (2, 0, 0), (0, 2, 0), (0, 0, 2), (0, 1, 1)
    demand(p[A][xx][1] < 0 and p[B][xx][0] > 0 > p[B][yy][1])
    demand(all(p[C][j][0] > 0 for j in (xx, yy, zz)))
    demand(p[F][xx][0] + 2 * p[F][yz][0] > 0 and p[F][xx][1] < p[F][yz][0])
    h = plus(p[E][yy], p[E][yz])
    d = p[E][xx]
    demand(h[0] > 0 and 4 * d[0] > h[1] and p[E][yy][1] < p[E][yz][0])
    demand(1139 * h[1] < 800 * d[0] and 800 * d[1] < 1170 * h[0])
    for x, j in ((D, 0), (E, 3)):
        H = calc([(i, i) for i in x], SECOND)
        demand(1000 * (H[j][0] - H[j + 1][1]) > 15 * PI[1], "split", x)
    print("Levels, normal Hessians, ratio and splitting inequalities OK", flush=True)


def spatial(label, waves, tail):
    partials, moment, err = tensor(waves, tail)
    calc = tester(partials, moment, err)
    critical(partials, calc, err)
    integer_cover(label, calc)


if __name__ == "__main__":
    for index, (m, ell, cut, count, left, change) in enumerate(CASES):
        if len(argv) > 1 and str(index) not in argv and "all" not in argv:
            continue
        print("C3", m, ell, "terms", count, flush=True)
        poly, waves, tail, endpoints = recover_signs(m, ell, cut, count, left)
        check_time(poly, endpoints, change)
        if "time" not in argv:
            spatial((m, ell), waves, tail)
