"""Central transition in degrees 4 through 48. Python 3.12 and python-flint 0.9.0.

From the repository root run python verify/check_su_center.py [4 5 ...].
The printed times in seconds never enter a decision.
"""

from math import factorial, comb
from time import perf_counter
import sys

from flint import arb, acb, acb_mat, arb_mat, arb_poly, ctx
from check_su_edge import demand, verify_polynomial

# Each bracket in T = pi^2/t is [a-1,a+2] * 10^-8. Endpoints checked below.
ROOTS = dict(
    enumerate(
        [
            935589290,
            1523856536,
            2181678808,
            2929292873,
            3772431826,
            4713211711,
            5752589761,
            6891064026,
            8128920250,
            9466334554,
            10903421615,
            12440259413,
            14076902873,
        ],
        5,
    )
)


def bracket(n):
    return arb(ROOTS[n] - 1) / 10**8, arb(ROOTS[n] + 2) / 10**8


def ell(n, T):
    return T / n + (n * n - 1) * (arb(1) / 2 - arb.pi() ** 2 * n / (12 * T))


def coefficient(n, T, K, jets=False):
    # Matrices are transposed. j indexes Taylor orders, r polynomial powers.
    m = n - 1
    size = n + 4 if jets else n

    def block(k):
        row = [(-T * k * k).exp()]
        for i in range(1, size):
            row.append(row[-1] * (-2 * T * k) / i)
        rows = []
        for _ in range(n + (4 if jets else 2)):
            rows.append(row)
            row = [v * k + w for v, w in zip(row, [arb(0)] + row)]
        return arb_mat(rows)

    zero = acb_mat(block(0))
    blocks = []
    for k in range(1, K + 1):
        p, q = block(k), block(-k)
        blocks.append((acb_mat(p + q), acb_mat(p - q)))
    total = [arb(0) for _ in range(7)]
    powers = tuple(range(n))

    def moved(indices, i):
        return indices[:i] + (indices[i] + 2,) + indices[i + 1 :]

    ones = [moved(powers, i) for i in (n - 2, n - 1)]
    twos = [moved(v, i) for v in ones for i in range(n) if v[i] + 2 not in v]
    M = n * K + 2
    for h in range(M // 2 + 1):
        z = acb(arb(2 * h) / M).exp_pi_i()
        w = z
        u = zero
        for p, q in blocks:
            u = u + w.real * p + acb(0, w.imag) * q
            w *= z
        mat = acb_mat(n, n, [u[i, j] for i in powers for j in powers])
        scale = z * (1 if h == 0 or 2 * h == M else 2)

        def add(idx):
            total[idx] += (scale * mat.det()).real

        add(0)
        for i in (n - 2, n - 1):
            for j in powers:
                mat[i, j] = u[i + 2, j]
            add(1)
            for j in powers:
                mat[i, j] = u[i, j]
        if jets:
            for v in twos:
                for i in powers:
                    if v[i] != i:
                        for j in powers:
                            mat[i, j] = u[v[i], j]
                add(2)
                for i in powers:
                    if v[i] != i:
                        for j in powers:
                            mat[i, j] = u[i, j]
            for d in range(1, 5):
                for i in powers:
                    mat[i, m] = u[i, m + d]
                add(2 + d)
    return [v * ((-1) ** m) / M for v in total]


def val(n, T, K):
    phi, minus, *_ = coefficient(n, T, K)
    return ell(n, T) * phi - T * minus


def tail(n, lo, K, d):
    y = 2 * lo * (K + 1) ** 2
    demand(y >= 10 * d and d >= 5)
    U = 4 * arb(d + 1).sqrt() * y**d / factorial(d) * (-y / 2 + d * d / y).exp()
    return n * U * (2 * K + 1 + U) ** (n - 1)


def error(n, lo, hi, K):
    cap = hi / n + (n * n - 1) * (arb(1) / 2 + arb.pi() ** 2 * n / (12 * lo))
    return (cap + n + 1) * tail(n, lo, K, n + 1)


def crossing(n):
    lo, hi = bracket(n)
    T = lo.union(hi)
    K = 4
    e = tail(n, lo, K, n + 3)
    p, u, v, a, b, c, d = coefficient(n, T, K, True)
    p += arb(0, e.upper())
    u += arb(0, (e * (n + 1) / lo).upper())
    v += arb(0, (e * 2 * n * ((n + 3) / (2 * lo)) ** 2).upper())
    demand(p > 0)
    deriv = 1 / arb(n) + arb.pi() ** 2 * n * (n * n - 1) / (12 * T**2)
    gp = deriv * p - (1 + ell(n, T)) * u + T * v
    demand(gp < 0, n, "crossing", gp)
    # Replacing the last Taylor order m by m+i changes the scaling.
    a, b, c, d = [
        ((-1) ** i * factorial(i)) * (v + arb(0, (e * (2 * hi) ** i).upper())) / p
        for i, v in enumerate([a, b, c, d], 1)
    ]
    log3 = c - 3 * b * a + 2 * a**3
    log4 = (
        d
        - 4 * c * a
        - 3 * b * b
        + 12 * b * a * a
        - 6 * a**4
        + 2 * (n - 1) * arb.pi() ** 4 / 15
    )
    demand(log3 < 0 and log4 > 0, n, "cubic and quartic", log3, log4)
    return (arb.pi() ** 2 / T).str(11), log3.str(6), log4.str(6)


def ellipse(n, lo, hi, rho, N):
    center = (lo + hi) / 2
    half = (hi - lo) / 2
    a = half * (rho + 1 / rho) / 2
    if not a < center:
        return None
    b = half * (rho - 1 / rho) / 2
    eps = arb(1) / (n * n)
    ratio = (1 + b * b / (center * center - a * a)).sqrt()
    M = ratio / eps * (ratio / (1 - eps)) ** (arb(n * n - 1) / 2)
    return 4 * M / (rho - 1) / rho**N


def panel(n, lo, hi, sign):
    demand(lo < hi and lo >= n)
    target = min(val(n, T, 4).abs_lower() for T in (lo, hi)) / 10**5
    demand(target > 0, n, lo, hi)
    K = next(k for k in range(2, 8) if error(n, lo, hi, k) < target)
    for N in range(16, 2501, 8):
        for r in range(3, 25):
            err = ellipse(n, lo, hi, arb(r) / 2, N)
            if err is not None and err < target:
                break
        else:
            continue
        break
    else:
        raise ArithmeticError("degree")
    C = [(arb(i) / N).cos_pi() for i in range(2 * N)]
    Y = []
    delta = error(n, lo, hi, K)
    for j in range(N + 1):
        T = (lo + hi + (hi - lo) * C[j]) / 2
        y = sign * val(n, T, K) + arb(0, delta.upper())
        demand(y > 0, n, lo, hi, j, T, y)
        Y.append(y / 2 if j == 0 or j == N else y)
    coeff = []
    for j in range(N + 1):
        w = sum(z * C[(i * j) % (2 * N)] for i, z in enumerate(Y))
        coeff.append(w / N if j == 0 or j == N else 2 * w / N)
    err += sum(c.rad() for c in coeff)
    with ctx.workprec(ctx.prec + 4 * N):
        X = arb_poly([0, 1])
        u = v = arb_poly()
        for c in reversed(coeff[1:]):
            u, v = c.mid() + 2 * X * u - v, u
        P = coeff[0].mid() + X * u - v
        leaves = verify_polynomial(P, err)
    return K, N, r, leaves


def middle(n):
    if n >= 18:
        cuts = [arb(n), arb(3 * n) / 2, arb(9 * n) / 4]
        return [panel(n, idx, h, 1) for idx, h in zip(cuts, cuts[1:])]
    cuts = [arb(j * n) for j in (1, 2, 3, 5, 7, 9, 11)]
    if n == 4:
        return [panel(n, idx, h, -1) for idx, h in zip(cuts, cuts[1:])]
    lo, hi = bracket(n)
    demand(n < lo < hi < 11 * n)
    left = [x for x in cuts if x < lo] + [lo]
    right = [hi] + [x for x in cuts if x > hi]
    return [
        panel(n, idx, h, s)
        for s, row in [(1, left), (-1, right)]
        for idx, h in zip(row, row[1:])
    ]


def spectral(n):
    b = arb.pi() ** 2
    Z = arb(1)
    E = V = arb(0)
    p = [arb(0)]
    for i in range(1, n):
        r = min(i, n - i)
        c = comb(n, i) ** 2 * (-b * i * (n - i) * (n + 1) / (n * n)).exp()
        demand(c < 1)
        p.append(c)
        Z /= 1 - c
        E += r * c / (1 - c)
        V += r * r * c / (1 - c) ** 2
    tail = Z * (E + (E * E + V) / n) - (1 + arb(1) / n) * 2 * p[1]
    if n == 4:
        lead = p[2] * 5 / n
        tail -= (2 + arb(4) / n) * p[2]
    else:
        lead = 2 * p[1] * (1 - arb(1) / n**2) * (arb(2) / n).cos_pi()
    demand(0 < tail < lead, n, tail, lead)
    return tail / lead


if __name__ == "__main__":
    ctx.prec = 192
    print("Maximum spectral ratio", max(spectral(n) for n in range(4, 49)), flush=True)
    for n in list(map(int, sys.argv[1:])) or range(4, 49):
        demand(4 <= n <= 48)
        ctx.prec = 320 + 12 * n if n < 18 else 192 + 4 * n
        start = perf_counter()
        if n in ROOTS:
            print("transition", n, *crossing(n), flush=True)
        print("panels", n, middle(n), round(perf_counter() - start, 2), flush=True)
