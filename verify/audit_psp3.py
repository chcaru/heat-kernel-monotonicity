"""Independent integer checks for PSp(3). Python 3.10+, standard library.

Time signs use a confluent Chebyshev determinant over Z[sqrt(2)].
Space signs use exact Laurent division, the fixed-point intervals
and the second geometric cover of audit_isolated.py.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import comb

from audit_isolated import (
    GRID,
    HALF,
    PI,
    S,
    Z,
    cosine,
    demand,
    divide,
    exponential,
    integer_cover,
    mul,
    plus,
    power,
    root,
    scalar,
    scale,
    SECOND,
)

LEFT = 3720387024543639
UNIT = 10**16
RHO = (3, 2, 1)


def degree(n):
    i, j, k = n
    return i * i + j * j + k * k - 26


def dimension(n):
    i, j, k = n
    num = i * j * k * (i - j) * (i + j) * (j - k) * (j + k) * (i - k) * (i + k)
    demand(num % 720 == 0)
    return num // 720


def triples(limit):
    for i in range(3, limit + 1):
        for j in range(2, i):
            for k in range(1 + (1 - (i + j) % 2), j, 2):
                if (i, j, k) != RHO:
                    yield i, j, k


def alternant(n):
    terms = {}
    for x, y, z in permutations(n):
        sign = 1 if (x - y) * (x - z) * (y - z) > 0 else -1
        for a, b, c in product((-1, 1), repeat=3):
            terms[a * x, b * y, c * z] = a * b * c * sign
    return terms


def quotient(n):
    # Highest monomial of the denominator has exponent (3,2,1).
    numerator = alternant(n)
    den = alternant(RHO)
    result = Counter()
    while numerator:
        i, j, k = max(numerator)
        weight = numerator[i, j, k]
        demand(weight > 0, "multiplicity", n)
        x, y, z = i - 3, j - 2, k - 1
        demand(max(abs(x), abs(y), abs(z)) <= n[0] - 3, "support", n)
        result[abs(x), abs(y), abs(z)] += weight
        for (u, v, w), sign in den.items():
            f = x + u, y + v, z + w
            numerator[f] = numerator.get(f, 0) - weight * sign
            if not numerator[f]:
                del numerator[f]
    demand(sum(result.values()) == dimension(n), "character at 1", n)
    return result


def coefficients():
    t = (scalar(LEFT, UNIT)[0], scalar(LEFT + 1, UNIT)[1])
    q = exponential(t)
    demand(q[1] * 100 < 69 * S)
    poly = defaultdict(lambda: Z)
    err = F(2 * 21**23) * F(7, 10) ** (21**2 - 26)
    for n in triples(20):
        j = degree(n)
        d = dimension(n)
        if j + 12 > 90:
            err += F(d**2 * (n[0] - 3) ** 3, 56) * F(69, 100) ** j
            continue
        c = scale(power(q, j), d)
        for f, w in quotient(n).items():
            if f != (0, 0, 0):
                poly[f] = plus(poly[f], divide(scale(c, w), 56))
    tail = scalar(err.numerator, err.denominator)[1]
    print(
        "Angular products",
        len(poly),
        "tail below",
        (tail * 10**10) // S + 1,
        "x 10^-10",
        flush=True,
    )
    return list(poly.items()), (-tail, tail)


def point_cos(x):
    x %= 2 * GRID
    return cosine(min(x, 2 * GRID - x))


def cos_interval(a, b):
    ends = (point_cos(a), point_cos(b))
    low = min(c[0] for c in ends)
    high = max(c[1] for c in ends)
    for j in range(-((-a) // GRID), b // GRID + 1):
        if j % 2:
            low = -S
        else:
            high = S
    return low, high


def spatial():
    coeff, err = coefficients()
    top = max(max(f) for f, v in coeff)

    @lru_cache(None)
    def jets(lo, hi):
        data = []
        for i in range(top + 1):
            a, b = i * lo, i * hi
            c = cos_interval(a, b)
            s = cos_interval(a - HALF, b - HALF)
            data.append((c, scale(s, -i), scale(c, -(i**2)), scale(s, i**3)))
        return data, mul(PI, (lo * (S // GRID), hi * (S // GRID)))

    def calc(box, orders):
        (A, x), (B, y), (C, z) = [jets(a, b) for a, b in box]

        @lru_cache(None)
        def p(i, j, k):
            value = err
            for (a, b, c), v in coeff:
                if (i and a == 0) or (j and b == 0) or (k and c == 0):
                    continue
                value = plus(value, mul(mul(v, A[a][i]), mul(B[b][j], C[c][k])))
            return value

        def radial(i, j, k):
            v = plus(
                plus(mul(x, p(i + 1, j, k)), mul(y, p(i, j + 1, k))),
                mul(z, p(i, j, k + 1)),
            )
            if i + j + k:
                v = plus(v, scale(p(i, j, k), i + j + k))
            return scale(v, -1)

        return [radial(*key) for key in orders]

    integer_cover("PSp(3)", calc)
    verify_vertices(coeff, err, calc)


def verify_vertices(coeff, err, calc):
    # Columns are heat level, diagonal, and off-diagonal (12,13,23).
    rows = {
        (0, 0, 0): (6287, -5799, -5799, -5799, 0, 0, 0),
        (4, 0, 0): (-1038, 1882, -410, -410, 0, 0, 0),
        (4, 2, 0): (-1243, 588, 408, 588, 0, 0, 0),
        (4, 1, 1): (-1161, 1081, 241, 241, 0, 0, 514),
        (2, 2, 2): (-622, 726, 726, 726, 1380, 1380, 1380),
    }

    def verify(v, target):
        demand(
            v[0] * 1000 > (target - 1) * S and v[1] * 1000 < (target + 1) * S, v, target
        )

    for r, target in rows.items():
        orders = [
            (0, 0, 0),
            (2, 0, 0),
            (0, 2, 0),
            (0, 0, 2),
            (1, 1, 0),
            (1, 0, 1),
            (0, 1, 1),
        ]
        for order, ref in zip(orders, target, strict=True):
            value = err
            for freq, weight in coeff:
                term = weight
                for k, x, h in zip(freq, r, order):
                    term = mul(
                        term, scale(point_cos((k * x + 2 * h) * (GRID // 4)), k**h)
                    )
                value = plus(value, term)
            verify(value, ref)
    for r, i, ref in (((4, 1, 1), 3, 144), ((3, 3, 0), 0, 262)):
        H = calc([(x * (GRID // 4),) * 2 for x in r], SECOND)
        diff_h = plus(H[i], scale(H[i + 1], -1))
        # calc differentiates -r.grad(P) = pi V with respect to radians.
        demand(
            1000 * diff_h[0] > (ref - 1) * PI[1]
            and 1000 * diff_h[1] < (ref + 1) * PI[0]
        )
    print("Levels, normal Hessians and splitting signs verified")


# Ring elements a+b*sqrt(2) are represented by integer pairs.
def qs(x, n):
    return x[0] * n, x[1] * n


def qm(x, y):
    a, b = x
    c, d = y
    return a * c + 2 * b * d, a * d + b * c


def diff(x, y):
    return x[0] - y[0], x[1] - y[1]


def positive(p):
    x, y = p
    if x >= 0 and y >= 0:
        return x + y > 0
    if x <= 0 and y <= 0:
        return False
    return x * x > 2 * y * y if x > 0 else x * x < 2 * y * y


def chebyshev():
    # Rows are U_{n-1}(-1), U_{n-1}(c), and its first two
    # z-derivatives evaluated at c=1/sqrt(2).
    f = [(Z, Z, Z, Z), ((1, 0), (1, 0), Z, Z)]
    for n in range(2, 61):
        _, a, b, c = f[-1]
        _, d, e, g = f[-2]
        f.append(
            (
                ((-1) ** (n - 1) * n, 0),
                diff(qm((0, 1), a), d),
                diff(plus(qm((0, 1), b), qs(a, 2)), e),
                diff(plus(qm((0, 1), c), qs(b, 4)), g),
            )
        )
    return f


def det(n, table, col):
    total = Z
    for i, j, k in permutations(n):
        s = 1 if (i - j) * (i - k) * (j - k) > 0 else -1
        total = plus(total, qs(qm(table[i][0], qm(table[j][1], table[k][col])), s))
    return total


def transformed():
    # Return the coefficients before division by 2*den^2.
    f = chebyshev()
    den, der = det(RHO, f, 2), det(RHO, f, 3)
    norm = qs(qm(den, den), 2)
    demand(positive(norm))
    a = [Z] * 1788
    count = 0
    for n in triples(60):
        j = degree(n) // 2
        if j >= len(a):
            continue
        r = diff(qm(det(n, f, 2), der), qm(det(n, f, 3), den))
        a[j] = plus(a[j], qs(qm((0, 1), r), dimension(n)))
        count += 1
    demand(count == 8597, "weights")
    return a, norm


def time_axis():
    a, norm = transformed()
    n = len(a) - 1
    # Transform (1+v)^n 10^n p(9v/(10(1+v))) with integer additions.
    x, y = [0] * (n + 1), [0] * (n + 1)
    t = 10**n
    for i, (c, d) in enumerate(a):
        for j in range(i, 0, -1):
            x[j] += x[j - 1]
            y[j] += y[j - 1]
        x[i] += t * c
        y[i] += t * d
        t = (t // 10) * 9
    for j, r in enumerate(zip(x, y)):
        margin = qs(norm, comb(n, j) * 10 ** (n - 11))
        demand(positive(diff(qs(r, 1 if j <= 942 else -1), margin)), "integer signs", j)
    demand(16 * 61**24 * 9**1786 * 10**37 < 10**1786, "series tail")
    print("Exact Bernstein signs agree through degree", n, flush=True)
    # Independent evaluation of cut signs by fixed-point Horner.
    sq = root(scalar(2))
    for t, sign in ((LEFT, -1), (LEFT + 1, 1)):
        u = exponential(scalar(2 * t, UNIT))
        value = Z
        for c, d in reversed(a):
            value = plus(mul(value, u), plus(scalar(c), scale(sq, d)))
        demand(scale(value, sign)[0] * 10**19 > S, "bracket sign", t, value)
    demand(positive(diff((10**9, 0), norm)), "normalizing constant")
    print("Endpoint signs verified", flush=True)


def short_time():
    # Differentiate D(X) exp(-z |X|^2) with the Gaussian factored out.
    # Key: monomial powers of the three coordinates, z, and H.
    def derivative(poly, i):
        out = Counter()
        for key, w in poly.items():
            if key[i]:
                v = list(key)
                v[i] -= 1
                out[tuple(v)] += key[i] * w
            v = list(key)
            v[i] += 1
            v[3] += 1
            out[tuple(v)] -= 2 * w
        return out

    base = {k + (0, 0): s for k, s in alternant((5, 3, 1)).items() if min(k) > 0}
    mixed = derivative(derivative(base, 0), 1)
    poly = derivative(mixed, 1)
    poly.update(derivative(mixed, 2))
    for key, w in mixed.items():
        poly[key[:4] + (1,)] -= w
    totals = Counter()
    for point in ((4, 1, 1), (-4, 1, 1), (0, -3, -3)):
        a, b, c = (F(x, 4) for x in point)
        for (i, j, k, p, h), v in poly.items():
            totals[p, h] += 8192 * v * a**i * b**j * c**k
    demand(
        {i: int(v) for i, v in totals.items() if v}
        == {(2, 0): 900, (1, 1): 900, (1, 0): -18771, (0, 1): -183, (0, 0): 47348}
        and all(v.denominator == 1 for v in totals.values()),
        "nearest terms",
    )
    # Use exp(1)>27/10 in the two tail bounds of Section 3.
    first = 432 * 40**3 * 2**12 * 5**3 * F(10, 27) ** 40
    second = 432 * 40**3 * 3**12 * 7**3 * F(10, 27) ** 115
    demand(first + 2 * second < F(1, 1000), "Gaussian tail")
    print("Nearest polynomial and short-time margins verified", flush=True)


if __name__ == "__main__":
    short_time()
    time_axis()
    spatial()
