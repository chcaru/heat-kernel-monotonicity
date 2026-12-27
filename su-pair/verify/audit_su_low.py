"""Arithmetic checks for the analytic SU(n) argument in degrees five to thirteen.

Python 3.12 with python-flint 0.9.0. The polynomials are exact, and Arb balls
enclose elementary functions at fixed arguments. No time interpolation.
"""

from itertools import combinations_with_replacement, permutations, product
from math import comb, factorial, prod

from flint import arb, ctx, fmpz_poly

ctx.prec = 192


def require(test, *why):
    if not test:
        raise ArithmeticError(why)


def dim(p):
    d, r = divmod(
        prod(p[i] - p[j] + j - i for j in range(1, len(p)) for i in range(j)),
        prod(factorial(i) for i in range(len(p))),
    )
    require(not r)
    return d


def character(m, columns):
    # Dual Jacobi-Trudi, evaluated with m equal variables.
    def elementary(j):
        return fmpz_poly([comb(m, i) if 0 <= i <= m else 0 for i in (j, j - 1)])

    value = fmpz_poly([])
    for perm in permutations(range(len(columns))):
        inversions = sum(v > u for i, u in enumerate(perm) for v in perm[:i])
        value += (-1) ** inversions * prod(
            elementary(c - i + perm[i]) for i, c in enumerate(columns)
        )
    return value


def branching(shape):
    d = [0] * (shape[0] + 1)
    for sub in product(*(range(y, x + 1) for x, y in zip(shape, shape[1:]))):
        d[sum(shape) - sum(sub)] += dim(sub)
    return fmpz_poly(d)


def data(n):
    m = n - 1
    for length in range(1, 4):
        for tup in combinations_with_replacement(range(1, n), length):
            c = tup[::-1]
            j = n * sum(i * (n - i) for i in c) + sum(
                min(i, k) * (n - max(i, k)) for i in c for k in c
            )
            if j >= 4 * n * n:
                continue
            shape = [sum(i > k for i in c) for k in range(n)]
            amount = sum(c)
            require(
                j
                == n * sum(x * (x + n - 1 - 2 * i) for i, x in enumerate(shape))
                - amount**2
            )
            poly = character(m, c)
            require(poly == branching(shape) and poly(1) == dim(shape), n, c)
            yield j, c, poly


def late(n, B):
    b = arb(B) / 100
    v = b - arb(1) / 4
    m = n - 1
    theta = 2 * arb.pi() / m
    e = 1 - 1 / arb(n) ** 2
    A = arb(0)
    trace = arb(1)
    sums = []
    all_terms = sorted(data(n))
    codes = []
    for i, (j, c, p) in enumerate(all_terms):
        lam = arb(j) / n**2
        derivative = arb(0)
        for h, num in enumerate(p.coeffs()):
            k = sum(c) - n * h
            derivative += num * k * (k * theta).sin() / theta.sin()
        D = int(p(1))
        A += D * derivative * (-b * (lam - e)).exp() / (2 * n * m)
        trace += D**2 * (-v * lam).exp()
        if i + 1 == len(all_terms) or all_terms[i + 1][0] != j:
            sums.append(A)
        if c <= tuple(n - r for r in c[::-1]):
            codes.append("".join("0123456789ABC"[t] for t in c[::-1]))
    t = v / n
    free = (
        arb(n).sqrt()
        * (v * (n * n - 1) / 12).exp()
        * (arb.pi() / t) ** (arb(n * n - 1) / 2)
    )
    free /= (2 * arb.pi()) ** (n * m // 2) * prod(factorial(i) for i in range(n))
    tail = theta / theta.sin() * 2 * (b * e - 1).exp() * (free - trace) / (m * (n + 1))
    require(min(sums) > 0 and A > tail > 0, n)
    print(
        n,
        len(codes),
        len(sums),
        min(sums).str(7),
        A.str(7),
        tail.str(7),
        trace.str(8),
        free.str(8),
    )
    print(" ".join(codes))
    nc, ns, low, net, high = LAST[n - 5]
    require((len(codes), len(sums)) == (nc, ns))
    require(min(sums) * 100 > low and A * 100 > net > high and tail * 100 < high)
    return len(codes), len(sums)


# Each row contains z0 times 100, A and rho times 1000,
# H, lower bound times 1000 and principal error times 1000.
START = [
    (632, 27, 496, 110, 30, 11),
    (584, 29, 531, 58, 76, 12),
    (535, 41, 576, 35, 96, 29),
    (506, 49, 610, 26, 113, 52),
    (625, 4, 500, 40, 350, 1),
]
LAST = [
    (11, 9, 7, 33, 9),
    (14, 14, 11, 56, 33),
    (16, 14, 25, 93, 57),
    (17, 17, 99, 147, 123),
    (17, 15, 99, 184, 140),
    (19, 18, 99, 223, 116),
    (18, 18, 99, 329, 265),
    (19, 18, 99, 329, 182),
    (17, 17, 99, 430, 339),
]


def early(m):
    zz, AA, rr, H, low, high = START[min(m - 4, 4)]
    z = arb(zz) / 100
    X = m * z
    r = arb(rr) / 1000
    t = (1 - (1 - 4 / z).sqrt()) / 2
    require(X > 25 and z * (1 - 1 / arb(m)) > 4 and t < arb(28) / 100)
    if m < 8:
        require(2 * arb.pi() ** 2 * (m + 1) / m * 100 / SPLIT[m - 4] > z)
    else:
        require(2 * arb(29) / 10 * (m + 1) / m > z)
    gamma = m * m - m * arb.pi() / (arb.pi() / m).tan()
    R = z - arb(m) / (m + 1)
    K = m + 1 + R * (1 - 2 / (m + 2 + R))
    beta = 1 - 1 / (m + 1 + arb(65) / 100 * z * m / (m + 2))
    bracket = m * z / K - gamma + gamma * beta * z / (m * (z - 1))
    bound = m / (m + z) * (1 - t) * bracket
    require(1000 * bound > low and 0 < gamma < arb(345) / 100)
    require(m * (m - 2) * (z - 1) ** 2 > gamma / m * (m + 1 + z) ** 2)
    A = (-X / 2).exp() * sum(
        (-1) ** (m + i) * comb(m, i) * X**i / factorial(i) for i in range(m + 1)
    )
    require(0 < 1000 * A < AA and (m >= 8 or z.sqrt() * t < r))
    if m >= 8:
        require(zz == 625 and rr == 500)

    def term(i):
        return (arb(345) / 100 + m * i) * z**i * factorial(m) / factorial(m + i)

    require(sum(term(i) for i in range(32)) + 2 * term(32) < H)
    second = (
        arb(3).sqrt()
        * 3
        * (arb(AA) / 1000) ** 2
        * r**6
        / ((1 - r * r) * (1 - r**4))
        * (H + 2 * (arb(345) / 100 + z))
    )
    require(1000 * second < high and high + 15 < low)
    print("short", m + 1, bound.str(6), second.str(6))


def minor_bound():
    r = arb(61) / 100
    a = arb(5) / 100
    total = arb(0)
    for p in range(3, 13):
        e = r ** (p * (p + 1)) / prod(1 - r ** (2 * i) for i in range(1, p + 1))
        t = e * (arb(201) / 100 * a) ** p
        total += t * (
            121 * arb(p + 1).sqrt() ** (p + 1) + arb(345) / 100 * arb(p).sqrt() ** p / a
        )
    require(total < arb(14) / 1000)
    print("large minors", total.str(7))


SPLIT = [390, 405, 430, 445, 472, 500, 500, 530, 530]
if __name__ == "__main__":
    minor_bound()
    for m in range(4, 13):
        early(m)
    records = [late(n, b) for n, b in enumerate(SPLIT, 5)]
    print("dual orbits and levels", tuple(map(sum, zip(*records))))
