"""Independent ball check of signs in the moving-point paper at a finite grid.

Uses root-of-unity evaluation of the underlying full determinants, including
Gaussian tails, instead of the polynomial recurrence. Run from the repository
root with Python 3.12 and python-flint 0.9.0.
"""

from flint import arb, ctx
from edge_fourier import coefficient, euler, tables
from check_su_motion import signs


def measures(row, T, n):
    p, u, _, d, b, *_ = row
    F, G = signs(row, 0 if T <= 2 * n else arb(9) / 4)
    # -H_D, (T*d_T+lambda)H, H for H=j-E[L_j].
    return F / (2 * T * p**3), G / (2 * T * p**3), (d * u - p * b) / (2 * T * p**2)


def check(n, a, b):
    ctx.prec = max(768, 2 * n * n + 336)
    T = arb(n * a) / b
    tab = tables(n, T)
    count = 0
    for j in range(1, (n - 2) // 2 + 1):
        y = arb(j) / (n - 1)
        for idx in range(11):
            D = y + (arb(1) / 2 - y) * idx / 10
            row = euler(coefficient(n, T, D, j, tab), T)
            f, g, h = measures(row, T, n)
            assert f > 0 and g > 0, (n, j, a, b, idx, f, g)
            if idx == 0:
                assert h > 0
            if idx == 10:
                assert h < 0
            if (n, a, b, j, idx) == (28, 5, 4, 1, 0):
                print(
                    "degree 28 at T=35 and the first projection",
                    [v.str(18) for v in (f, g, h)],
                    flush=True,
                )
            count += 1
    print(n, str(a) + "/" + str(b), count, flush=True)
    return count


def walls(n, a, b):
    # Independently check translation, curvature and vanishing of the
    # uncorrected mixed derivative at both confluent ends.
    ctx.prec = max(740, 4 * n * n + 360)
    T = arb(n * a) / b
    tab = tables(n, T)
    lam = 0 if T <= 2 * n else arb(9) / 4

    def entry(D, j):
        M = coefficient(n, T, arb(D), j, tab)
        f, g, h = measures(euler(M, T), T, n)
        return f, g, h, M[0, 0]

    left = [entry(0, j) for j in range(n)]
    right = [entry(1, j) for j in range(n)]
    for j, (f, g, h, z) in enumerate(left):
        assert f > 0 and (h - arb(j) / n).contains(0)
        assert (g - lam * arb(j) / n).contains(0)
        x, y, other, w = right[(j - 1) % n]
        assert x > 0 and f.overlaps(x) and w.overlaps(z)
        assert (other - h + int(j > 0)).contains(0)
        assert (y - g + lam * int(j > 0)).contains(0)
    return 2 * n


if __name__ == "__main__":
    degrees = (12, 13, 16, 18, 21, 24, 28, 32)
    times = ((5, 4), (8, 5), (2, 1), (17, 8), (4, 1), (10, 1))
    print("motion points", sum(check(n, a, b) for n in degrees for a, b in times))
    print(
        "vertex evaluations",
        sum(
            walls(n, a, b)
            for n in (2, 3, 4, 5, 6, 9, 12, 16)
            for a, b in ((1, 1), (5, 4), (2, 1), (5, 1), (10, 1))
        ),
    )
