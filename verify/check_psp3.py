"""Proof of the isolated time on PSp(3), using python-flint 0.9.0.

The time check uses the Weyl quotient on a singular edge. The space
check constructs the characters by reflection strings. It imports
the geometric subdivision from check_isolated.py. The short-time
argument is analytic and also checked in audit_psp3.py.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, combinations
from math import prod
from functools import lru_cache
from flint import arb, ctx
from check_isolated import DEN, PI, PAIRS, D, E, cover_tetrahedra, symmetric

ctx.prec = 144


def demand(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)


RHO = (3, 2, 1)


def size(v):
    return sum(x * x for x in v)


def dim(n):
    d = prod(n) * prod(i * i - j * j for i, j in combinations(n, 2))
    demand(d % 720 == 0)
    return d // 720


def cas(a):
    return size(a) + 2 * sum(i * j for i, j in zip(a, RHO))


ROOTS = (
    (2, 0, 0),
    (0, 2, 0),
    (0, 0, 2),
    (1, 1, 0),
    (1, -1, 0),
    (1, 0, 1),
    (1, 0, -1),
    (0, 1, 1),
    (0, 1, -1),
)


@lru_cache(None)
def down(a):
    out = Counter()
    for root in ROOTS:
        inner = sum(i * j for i, j in zip(a, root))
        demand(inner >= 0)
        for h in range(1, 2 * inner // size(root)):
            out[
                tuple(sorted((abs(i - h * j) for i, j in zip(a, root)), reverse=True))
            ] += inner
    return out


def character(a):
    # Orbit averages.
    v = cas(a)
    weights = {a: Fraction(2 ** sum(x != 0 for x in a) * len(set(permutations(a))))}
    todo = {a}
    while todo:
        node = max(todo, key=size)
        todo.remove(node)
        for m, c in down(node).items():
            todo.add(m)
            weights[m] = weights.get(m, 0) + weights[node] * c / (v - cas(m))
    n = tuple(i + j for i, j in zip(a, RHO))
    d = dim(n)
    demand(sum(weights.values()) == d, ("sum", a, d, weights))
    return weights


T_LEFT = 3720387024543639
T_DEN = 10**16


def bracket():
    return arb(T_LEFT) / T_DEN, arb(T_LEFT + 1) / T_DEN


def space_data(t):
    q = (-t).exp()
    demand(q < arb(7) / 10)
    # Work with the heat kernel multiplied by exp(12t)/56.
    coeff = defaultdict(lambda: arb(0))
    tail = arb(0)
    for n in combinations(range(30, 0, -1), 3):
        if sum(n) % 2 or n == RHO:
            continue
        a = tuple(i - j for i, j in zip(n, RHO))
        w = cas(a)
        factor = dim(n) * q ** (w - 12) / 56
        if w > 120:
            tail += factor * dim(n) * a[0] ** 3
            continue
        for m, b in character(a).items():
            if m == (0, 0, 0):
                continue
            demand(b.denominator == 1)
            for index in permutations(m):
                coeff[index] += factor * b.numerator / 6
    tail += 2 * arb(31) ** 23 * (arb(7) / 10) ** (31**2 - 26)
    return list(coeff.items()), symmetric(tail)


def evaluator(t):
    weights, tail = space_data(t)
    modes = max(max(f) for f, c in weights)
    demand(tail.abs_upper() < arb(41) / 10**10, "spatial remainder")
    print("Cosine products", len(weights), "derivative tail", tail, flush=True)

    @lru_cache(None)
    def axes(a, b):
        x = arb(a).union(arb(b)) / DEN
        jets = []
        for k in range(modes + 1):
            s, c = (k * x).sin_cos_pi()
            jets.append((c, -k * s, -k * k * c, k**3 * s))
        return x, jets

    def evaluate(bounds, order):
        (x, A), (y, B), (z, C) = [axes(*b) for b in bounds]

        @lru_cache(None)
        def partial(i, j, k):
            return sum(
                (d * A[a][i] * B[b][j] * C[c][k] for (a, b, c), d in weights), tail
            )

        def deriv(key):
            i, j, k = [key.count(a) for a in (0, 1, 2)]
            u = (
                x * partial(i + 1, j, k)
                + y * partial(i, j + 1, k)
                + z * partial(i, j, k + 1)
            )
            if key:
                u += len(key) * partial(i, j, k) / PI
            return -u

        if order == 2:
            return [deriv(v) for v in PAIRS]
        return deriv(()), [deriv((j,)) for j in range(3)]

    return evaluate


def spatial():
    low, high = bracket()
    f = evaluator(low.union(high))

    cover_tetrahedra("PSp(3)", f)
    for v, i, ref in ((E, 3, 144), (D, 0, 262)):
        h = f([(a, a) for a in v], 2)
        demand(abs(1000 * (h[i] - h[i + 1]) - ref) < 1, "splitting", v)
    print("Strict curvature for splitting the two equal angles verified")
    critical_data(low.union(high))


def critical_data(t):
    # Value after deleting the spatial constant, then the three
    # diagonal and three mixed second derivatives (order PAIRS).
    terms, err = space_data(t)
    reference = {
        (0, 0, 0): (6287, -5799, 0, 0, -5799, 0, -5799),
        (4, 0, 0): (-1038, 1882, 0, 0, -410, 0, -410),
        (4, 2, 0): (-1243, 588, 0, 0, 408, 0, 588),
        (4, 1, 1): (-1161, 1081, 0, 0, 241, 514, 241),
        (2, 2, 2): (-622, 726, 1380, 1380, 726, 1380, 726),
    }
    for v, target in reference.items():
        for key, expected in zip([()] + PAIRS, target):
            value = err
            for abc, weight in terms:
                term = weight
                for j, (a, r) in enumerate(zip(abc, v)):
                    h = key.count(j)
                    term *= a**h * (arb(a * r + 2 * h) / 4).cos_pi()
                value += term
            demand(abs(1000 * value - expected) < 1, "Hessian or level", v, key, value)
    print("Five critical values and angular Hessians verified")


def tripledet(a, b, c):
    i, j, k = a
    x, y, z = b
    u, v, w = c
    return i * (y * w - z * v) + j * (z * u - x * w) + k * (x * v - y * u)


def gaussian_endpoint(t):
    # Check the normalization at the two bracket endpoints via theta moments.
    pi = arb.pi()
    z = pi**2 / (4 * t)
    demand(6 < z < 7, "Gaussian endpoint range")
    tail = symmetric(1600 * 6**7 * (-arb(150)).exp())

    def col(x, parity, order):
        terms = [x + 2 * k + parity for k in range(-4, 5)]

        def moment(p):
            value = tail
            for v in terms:
                if abs(v) >= 5:
                    continue
                g = v**p
                if order == 1:
                    g = p * v ** (p - 1) - 2 * z * v ** (p + 1)
                elif order == 2:
                    g = 4 * z * z * v ** (p + 2) - 2 * z * (2 * p + 1) * v**p
                    if p > 1:
                        g += p * (p - 1) * v ** (p - 2)
                value += g * (-z * v * v).exp()
            return value

        return tuple(moment(p) for p in (5, 3, 1))

    c = arb(2).sqrt() / 2
    a = arb(1) / 4
    log_deriv = (5 - 4 * c) * pi
    top = arb(0)
    for parity in (0, 1):
        col1 = col(arb(1), parity, 1)
        col3 = col(a, parity, 0)
        top += tripledet(col1, col(a, parity, 2), col3)
        top -= log_deriv * tripledet(col1, col(a, parity, 1), col3)
    w12 = -(pi**2) * c**3 * (1 + c) ** 2
    factor = (26 * t).exp() * (pi / t).sqrt() ** 3 * (pi / (2 * t)) ** 9 / 92160
    return factor * top / (pi * w12)


def cut_pair(n):
    root = arb(2).sqrt() / 2
    sin = [0, root, 1, root, 0, -root, -1, -root]
    a = [(-1) ** (k + 1) * k for k in n]
    b = [sin[k % 8] for k in n]
    c = [k * sin[(k + 2) % 8] for k in n]
    d = [-k * k * sin[k % 8] for k in n]
    return tripledet(a, b, c), tripledet(a, b, d)


def cut_poly():
    # Polynomial in u=exp(-2t), after removal of exp(-12t).
    den, dend = cut_pair(RHO)
    top = (3600 - 26) // 2
    cf = [arb(0)] * (top + 1)
    points = 0
    for n in combinations(range(59, 0, -1), 3):
        if n == RHO or sum(n) % 2 or size(n) > 3600:
            continue
        a, b = cut_pair(n)
        j = (size(n) - 26) // 2
        cf[j] += dim(n) * (b * den - a * dend)
        points += 1
    demand(points == 8597, "level count", points)
    print("Spectral weights", points)
    return [entry / (den * den) for entry in cf]


def bernstein(cf, ratio):
    # Binomial transform on [0,ratio].
    n = len(cf) - 1
    coeff = [a * ratio**i for i, a in enumerate(cf)]
    out = []
    for j in range(n + 1):
        b = coeff[0]
        v = arb(1)
        for i in range(1, j + 1):
            v = v * (j - i + 1) / (n - i + 1)
            b += coeff[i] * v
        out.append(b)
    return out


def time_axis():
    a, b = bracket()
    cf = cut_poly()
    u = arb(9) / 10
    demand((-arb(12) / 100).exp() < u, "overlap")
    err = 16 * arb(61) ** 24 * u**1786
    demand(err < arb(1) / 10**37, "time remainder")
    print("Series error including first derivative", err)
    for t, sign in ((a, -1), (b, 1)):
        z = arb(0)
        x = (-2 * t).exp()
        demand(x < u, "time bracket", x)
        for y in reversed(cf):
            z = z * x + y
        demand(sign * z > err, "time sign", t, z)
        theta = gaussian_endpoint(t)
        demand(
            sign * theta > 0 and abs(theta - z) < arb(1) / 10**30,
            "Gaussian comparison",
            theta,
            z,
        )
        print("Time", t, "cut derivative after normalization", z)
        print("Normalized Gaussian derivative", theta)
    bc = bernstein(cf, u)
    demand(len(bc) == 1788)
    margin = arb(1) / 10**11
    for j, v in enumerate(bc):
        demand((v if j < 943 else -v) > margin, "Bernstein", j, v)
    print("Bernstein coefficients", len(bc), "one sign change at 942/943")
    print("Smallest absolute value", min(abs(v) for v in bc))


if __name__ == "__main__":
    time_axis()
    spatial()
