"""Exact rational certificate for the uniform SU(n) center test.

Usage: python verify/check_su_uniform.py
Optional --generate prints proposed integer rows, without changing any file.
The proof reads the stored rows only. No floats enter its comparisons.
"""

from fractions import Fraction as Q
from pathlib import Path
import sys

TABLE = Path(__file__).resolve().parents[1] / "results" / "su-uniform.txt"
PI2_LOW = Q(98696043, 10**7)
PI2_HIGH = Q(98696045, 10**7)
HEIGHT = 10**6
WIDTH = 5
SITES = range(-WIDTH, WIDTH + 1)


def require(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def exp_minus_upper(x):
    # Reciprocal of a lower bound on exp(x), rounded upward.
    require(0 < x < 6, "exp argument")
    y = Q(1)
    for k in range(24, 0, -1):
        y = 1 + x * y / k
    return Q(1 + 10**9 // y, 10**9)


def constants(i):
    lo = Q(i, 20)
    hi = Q(i + 1, 20)
    A = {}
    q = {}
    for j in range(-WIDTH - 1, WIDTH + 2):
        left = lo * (1 + Q(min(j, 0), 49))
        right = hi * (1 + Q(max(j, 0), 49))
        A[j] = PI2_HIGH / left
        q[j] = exp_minus_upper(PI2_LOW / right)
        require(PI2_LOW / right > Q(2, 5) and q[j] < Q(63, 100), i, j, "range")
    bounds = {}
    for j in SITES:
        a, u = A[j], q[j]
        U = (32 * a - 2) * u**8 + 80 * a * u**18
        V = 2 * (a - 1) + 2 * (9 * a - 1) * u**4 + 52 * a * u**11
        L = Q(21, 10) * (q[j - 1] * q[j + 1]) ** 4
        require(V > 0, i, j, "first mode bound")
        bounds[j] = (1 - U, 8 * a - 2, V, 1 + L)
    return bounds, q


def propose(i):
    # Approximate Jacobi iterations are only a search for test vectors.
    from math import sqrt

    bounds, q = constants(i)
    data = {j: tuple(map(float, bounds[j])) for j in SITES}
    x = {j: float(q[j]) for j in SITES}
    for _ in range(200):
        out = {}
        for j in SITES:
            a, b, c, d = data[j]
            y, z = x.get(j - 1, 0), x.get(j + 1, 0)
            s = (y + z) / (d + y * z * 2)
            out[j] = 2 * s * a / (c + sqrt(c * c + 4 * a * b * s * s))
        x = out
    return [i] + [round(997000 * x[j]) for j in SITES]


def verify(i, row):
    bounds, q = constants(i)
    require(len(row) == len(SITES) + 1 and row[0] == i, "row", i)
    x = dict(zip(SITES, [Q(k, HEIGHT) for k in row[1:]]))
    for j in SITES:
        u = x[j]
        require(0 < u < Q(63, 100), i, j, "range")
        a, b, c, d = bounds[j]
        y, z = x.get(j - 1, 0), x.get(j + 1, 0)
        require((a - b * u * u) * (y + z) > c * u * (d + 2 * y * z), i, j, "comparison")

    hi = Q(i + 1, 20)
    R = (1 - (8 * PI2_LOW / hi - 2) * x[0] ** 2) / (1 + 2 * x[0]) ** 2
    for j in (-1, 1):
        top = 1 - 2 * x[j] + Q(21, 10) * q[j] ** 4
        require(top > 0, i, j, "half shift")
        R *= top

    # Lower bounds on n exp(-b) using n>=49 and b<=log(n)+11/2.
    def exp_minus_lower(x):
        # Alternating series at x/4. After degree 31 the terms decrease.
        y = Q(1)
        for k in range(31, 0, -1):
            y = 1 - (x / 4) * y / k
        require(y > 0 and 0 < x <= 19, "Taylor range")
        return y**4

    E = max(49 * exp_minus_lower(hi), exp_minus_lower(Q(11, 2)))
    require(0 < R < Q(1, 2) and (1 - R) * E > Q(3, 10) * R, i, "center", R, E)
    # The first 230 rows also force the sign at the specified element z_1.
    gap = None
    if i < 340:
        lo = Q(i, 20)
        energy = Q(9, 10) * E - R / (2 * lo * 49)
        require(energy > 0, i, "energy")
        lower = 1 - R * (1 + (Q(266, 1000) - Q(499, 1000) / hi) / energy)
        u = q[0]
        tail = (4 * u**4 + 10 * u**9) / (1 + 2 * u**4)
        gap = lower - 4 * (PI2_HIGH / lo) * tail
        require(0 < 2 * tail < 1 and gap > Q(54, 1000), i, "first central element")
    return (1 - R) * E / (Q(3, 10) * R), gap


def check_pi():
    def atan(d, n):
        return sum(Q((-1) ** k, (2 * k + 1) * d ** (2 * k + 1)) for k in range(n))

    low = 16 * atan(5, 10) - 4 * atan(239, 11)
    high = 16 * atan(5, 11) - 4 * atan(239, 10)
    require(PI2_LOW < low**2 < high**2 < PI2_HIGH, "Machin")


if __name__ == "__main__":
    check_pi()
    indices = range(110, 380)
    if sys.argv[1:] == ["--generate"]:
        for i in indices:
            row = propose(i)
            verify(i, row)
            print(*row)
    else:
        require(len(sys.argv) == 1, "usage")
        rows = [
            list(map(int, r.split()))
            for r in TABLE.read_text(encoding="ascii").splitlines()
        ]
        require(len(rows) == len(indices), "row count")
        results = [verify(i, r) for i, r in zip(indices, rows)]
        margin, i = min((v, j) for j, (v, _) in zip(indices, results))
        gaps = [(g, j) for j, (_, g) in zip(indices, results) if g is not None]
        require(len(gaps) == 230, "first center intervals")
        gap, j = min(gaps)
        print(
            len(rows),
            "closed intervals,",
            len(rows) * len(SITES),
            "strict comparisons.",
        )
        print("Smallest final ratio exceeds", margin * 1000 // 1, "/1000. Interval", i)
        print("First center:", len(gaps), "intervals,", len(gaps) * len(SITES), "comparisons.")
        print("Smallest gap exceeds", gap * 1000 // 1, "/1000. Interval", j)
