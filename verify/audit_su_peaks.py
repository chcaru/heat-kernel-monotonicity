"""Independent finite checks of the formulas for successive SU(n) heat peaks.

Run from the repository root with Python 3.12 and python-flint 0.9.0.
The truncated sums and their discrepancies are diagnostics. They neither
bound missing terms nor certify a finite onset for the asymptotic theorem.
"""

from math import comb, factorial, prod

from flint import acb, acb_mat, arb, arb_mat, ctx

from check_extended import B, V, labels


def require(cond, *details):
    if not cond:
        raise ArithmeticError(details)


def transformed(n, T, K):
    """All central modes at once, using the Hermite generating function.

    Factor the Gaussian in the translation matrix on each shifted lattice
    point. Differentiate the generating function in T before taking any
    determinant. We get the derivative via the trace of the inverse times
    the derivative matrix. Only samples where the inverse exists are used.
    """

    def block(k):
        base = (-T * k * k).exp()
        row = [base]
        for j in range(1, n):
            row.append(row[-1] * (-2 * k * T) / j)
        values, derivatives = [], []
        for i in range(n):
            prev = [arb(0)] + row[:-1]
            values.append(row)
            derivatives.append(
                [-k * k * a - 2 * k * b for a, b in zip(row, prev, strict=True)]
            )
            row = [k * a + b for a, b in zip(row, prev, strict=True)]
        return acb_mat(arb_mat(values)), acb_mat(arb_mat(derivatives))

    blocks = [block(k) for k in range(-K, K + 1)]
    L = n * K + n // 2 + 1
    totals = [[arb(0), arb(0)] for _ in range(n // 2 + 1)]
    for j in range(L // 2 + 1):
        z = acb(2 * arb(j) / L).exp_pi_i()
        A, D = blocks[-1]
        for a, d in reversed(blocks[:-1]):
            A, D = A * z + a, D * z + d
        scale = z ** (-K)
        A, D = A * scale, D * scale
        det = A.det()
        adj = A.inv() * D
        deriv = det * sum(adj[i, i] for i in range(n))
        w = acb((1 if not j or 2 * j == L else 2)) / L
        for row in totals:
            row[0] += (w * det).real
            row[1] += (w * deriv).real
            w *= z
    den = prod(factorial(i) for i in range(n))
    nu = arb(n * n - 1) / 2
    t = arb.pi() ** 2 / T
    prefactor = (
        arb(n).sqrt()
        * (T / arb.pi()) ** nu
        * (n * nu * t / 6).exp()
        / ((2 * arb.pi()) ** (n * (n - 1) // 2) * den)
    )
    for k, (val, deriv) in enumerate(totals):
        shift = arb(k * k) / n
        factor = (-1) ** (k * (n - 1)) * prefactor * (T * shift).exp()
        yield (
            factor * val,
            -factor / t * (T * deriv + (nu - n * nu * t / 6 + T * shift) * val),
        )


def compare(n):
    T = arb(n)
    t = arb.pi() ** 2 / T
    cosines = [(2 * arb(i) / n).cos_pi() for i in range(n)]
    counts = [arb(0)] * n
    derivatives = [arb(0)] * n
    count = 0
    for x, charge, j in labels(n, 13 * n * n):
        d, r = divmod(V(x), B(n))
        require(r == 0)
        c = arb(j) / n
        m = d * d * (-t * c).exp()
        counts[charge % n] += m
        derivatives[charge % n] -= c * m
        count += 1
    worst = arb(0)
    for k, (v, dv) in enumerate(transformed(n, T, 5)):
        for value, arr in [(v, counts), (dv, derivatives)]:
            spectral = sum(z * cosines[i * k % n] for i, z in enumerate(arr))
            err = abs(value - spectral)
            require(err < arb("1e-22"), n, k, err)
            worst = worst.max(err)
        if k:
            require((dv < 0 if 4 * k < n else dv > 0), n, k, dv)
    return count, worst


def laguerre(n, k, T):
    """Shortest signed coefficient after removal of the central Gaussian.

    Compute the k-th exterior trace of the truncated translation matrix
    by Newton sums. The sign cancels the central phase. No other lifts
    are included in this check.
    """
    row = [arb(1)]
    for j in range(1, n):
        row.append(row[-1] * (-2 * T) / j)
    mat = []
    for i in range(n):
        mat.append(row)
        row = [a + b for a, b in zip(row, [arb(0)] + row[:-1], strict=True)]
    A = arb_mat(mat)
    power = A
    elementary = [arb(1)]
    traces = [arb(0)]
    for i in range(1, k + 1):
        traces.append(sum(power[j, j] for j in range(n)))
        elementary.append(
            sum(
                (-1) ** (h + 1) * traces[h] * elementary[i - h] for h in range(1, i + 1)
            )
            / i
        )
        if i < k:
            power = power * A
    return (-1) ** (k * (n - 1)) * elementary[k]


def shortest(n, k):
    T = arb(n * n) / (2 * k)
    a = laguerre(n, k, T)
    if k == 1:
        exact = sum(comb(n, j + 1) * (-2 * T) ** j / factorial(j) for j in range(n))
        require(a.overlaps((-1) ** (n - 1) * exact))

    # Z_j = j! times the product of monic Hermite norms
    def Z(j):
        return prod(factorial(i) for i in range(1, j + 1))

    m = n - k
    factor = comb(n, k) * (2 * T) ** (k * m) * Z(k) * Z(m) / Z(n)
    return (a / factor).log() + k * arb(n) ** 2 / (2 * T)


if __name__ == "__main__":
    ctx.prec = 640
    total = 0
    peak = arb(0)
    for n in range(4, 17):
        count, err = compare(n)
        total += count
        peak = peak.max(err)
    print(
        "Central images vs spectral sums",
        total,
        "highest weights, max absolute discrepancy",
        peak.str(5),
    )
    for k in (1, 2, 3, 4):
        errors = []
        for n in (32, 64, 128):
            ctx.prec = 128 + 12 * n
            errors.append(abs(shortest(n, k)))
        require(errors[0] > errors[1] > errors[2] > 0, k, errors)
        print("Absolute shortest-term log errors", k, *(v.str(7) for v in errors))
