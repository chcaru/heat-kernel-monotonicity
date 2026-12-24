"""Independent rational check of the long-time arithmetic in the small degrees.

Python standard library only. Enumerate by Dynkin labels and use the confluent
alternant from check_extended. All comparisons are exact, with outward bounds
on elementary functions. Run from the repository root.
"""

from fractions import Fraction as Q
from math import factorial, prod, isqrt
from check_extended import B, V, labels, spectrum, corners, pi_bounds, trig, require

# 100 b0, levels, 100 P lower, 100 S lower, 100 E upper, 10000 trace lower and free upper.
TABLE = [
    (390, 9, 7, 33, 9, 47957, 48370),
    (405, 14, 11, 56, 33, 70602, 72911),
    (430, 14, 25, 93, 57, 81700, 86192),
    (445, 17, 99, 147, 123, 102169, 113650),
    (472, 15, 99, 184, 140, 92828, 105721),
    (500, 18, 99, 223, 116, 78986, 89082),
    (500, 18, 99, 329, 265, 108882, 137198),
    (530, 18, 99, 329, 182, 81091, 98402),
    (530, 17, 99, 430, 339, 104519, 142575),
]
GRID = 10**28


def exponential(x, upper=False):
    require(abs(x) <= 80, "series domain")
    y = x / 64
    p = sum(y**k / factorial(k) for k in range(21))
    r = 2 * abs(y) ** 21 / factorial(21)
    # Round before raising to a power to control denominator size.
    t = Q((p + (r if upper else -r)) * GRID // 1 + int(upper), GRID)
    require(t > 0, "exponential base")
    return Q(t**64 * GRID // 1 + int(upper), GRID)


def root_upper(q):
    return Q(isqrt(q * GRID**2 // 1) + 1, GRID)


def test(n, params):
    split, count, small, net, tail, zlo, zhi = params
    m = n - 1
    b = Q(split, 100)
    v = b - Q(1, 4)
    j0 = n * n - 1
    end = 4 * n * n - 1
    # Independent enumeration using the quadratic Casimir form.
    sizes = {}
    for x, _, j in labels(n, end):
        if j:
            dim, r = divmod(V(x), B(n))
            require(r == 0, "dimension")
            sizes[j] = sizes.get(j, 0) + dim**2
    require(len(sizes) == count, "levels")
    coefs, _ = spectrum(n, end)
    base = trig(Q(2, m))
    require(base[0] > 0, "sine denominator")
    sines = [corners(trig(Q(2 * k, m)), base) for k in range(m)]
    partial = Q(0)
    trace = Q(1)
    for j in sorted(sizes):
        c = sum(
            w * (lo if w >= 0 else hi)
            for w, (lo, hi) in zip(coefs[j], sines, strict=True)
        )
        partial += c * exponential(-b * (j - j0) / n**2, c < 0) / (2 * n * m)
        require(100 * partial > small, "partial sums")
        trace += sizes[j] * exponential(-v * j / n**2)
    require(100 * partial > net, "total sum")
    lo, hi = pi_bounds()
    free = root_upper(n * (hi * n / v) ** j0) * exponential(v * j0 / 12, True)
    free /= (2 * lo) ** (n * m // 2) * prod(factorial(i) for i in range(n))
    require(trace * 10000 > zlo and free * 10000 < zhi, "heat traces")
    price = (
        2 * (2 * hi / m) / trig(Q(2, m))[0] / j0 * exponential(b * j0 / n**2 - 1, True)
    )
    require(0 < price * (free - trace) < Q(tail, 100) < Q(net, 100), "tail")
    print(
        n,
        count,
        "levels. Net lower and tail upper, in thousandths:",
        int(1000 * partial),
        int(1000 * price * (free - trace)) + 1,
    )


if __name__ == "__main__":
    for n, row in enumerate(TABLE, 5):
        test(n, row)
