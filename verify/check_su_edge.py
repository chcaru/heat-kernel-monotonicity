"""Verify the SU(n) edge sign by interpolation with rigorous error bounds.

Run from the repository root, e.g. python verify/check_su_edge.py 11 12.
Requires python-flint. No floating point decisions in the proof.
"""

from math import comb, factorial
import sys
from time import perf_counter

from flint import acb, acb_mat, arb, arb_mat, arb_poly, ctx


def demand(ok, *why):
    if not ok:
        raise ArithmeticError(why)


def value(n, T, K):
    m = n - 1
    D = arb(1) / m
    H = m * arb.pi() * D.cot_pi()

    def block(k):
        r = arb(k) - D
        # The last row incorporates minus the D-derivative.
        E = (-T * r * r).exp()
        end = [(H - 2 * T * k) * E]
        for j in range(1, n):
            end.append(r * end[-1] + E)
            E *= r
        rows = []
        y = (-T * (k * k)).exp()
        row = [y]
        for i in range(1, m):
            row.append(row[-1] * (-2 * k * T) / i)
        for j in range(n):
            rows.append(row + [end[j]])
            row = [v * k + w for v, w in zip(row, [arb(0)] + row)]
        return arb_mat(rows)

    # end recurrence check: a_j=(H-2Tk)r^j + j r^(j-1)
    zero = acb_mat(block(0))
    A = []
    for k in range(1, K + 1):
        p, q = block(k), block(-k)
        A.append((acb_mat(p + q), acb_mat(p - q)))
    M = n * K + 2
    total = arb(0)
    for h in range(1 + M // 2):
        z = acb(arb(h * 2) / M).exp_pi_i()
        u = zero
        w = z
        for p, q in A:
            u = u + w.real * p + acb(0, w.imag) * q
            w *= z
        y = (z * u.det()).real
        total += y if h == 0 or 2 * h == M else 2 * y
    return total * m**m / M


def image_error(n, lo, hi, K):
    """Uniform bound on |G-G_K| for real T in [lo,hi]."""
    m = n - 1
    D = arb(1) / m
    h = K + 1
    y = 2 * lo * h * h
    demand(lo >= m, hi >= lo, h >= 3, m >= 4, "image tail assumptions")
    U = 4 * n * y**m / factorial(m) * (-y / 2 + m * m / y).exp()
    C = n * (m * m + m + 2 * hi)
    V = 4 * C * (h + 1) ** (m + 1) * (-lo * (h - D) ** 2).exp()
    L = C * (2 * K + 1) * (K + 1) ** (m + 1) + V
    W = 2 * K + 1 + U
    return m**m * W ** (m - 1) * (m * U * L + W * V)


def interpolation_error(n, lo, hi, rho, N):
    """Bernstein ellipse estimate. Return None if the ellipse is too large."""
    d = (hi - lo) / 2
    c = (lo + hi) / 2
    a = d * (rho + 1 / rho) / 2
    b = d * (rho - 1 / rho) / 2
    if not a < c:
        return None
    eps = arb(1) / (n * n)
    s = arb.pi() ** 2 * (c - a) / (c + a) ** 2
    ratio = (1 + b * b / (c * c - a * a)).sqrt() / (1 - eps)
    M = 2 * arb.pi() / (eps * s).sqrt() * ratio ** (arb(n * n - 1) / 2)
    return 4 * M / (rho - 1) / rho**N


def interpolate(n, lo, hi, N, K):
    """Lobatto interpolant, enclosing the coefficients including image errors."""
    C = [(arb(i) / N).cos_pi() for i in range(2 * N)]
    err = image_error(n, lo, hi, K)
    Y = []
    for i in range(N + 1):
        T = (lo + hi + (hi - lo) * C[i]) / 2
        v = value(n, T, K) + arb(0, err.upper())
        demand(v > 0, "sample", n, T, K, v)
        Y.append(v / 2 if i in (0, N) else v)
    out = []
    for j in range(N + 1):
        c = sum(y * C[(i * j) % (2 * N)] for i, y in enumerate(Y))
        out.append(c / N if j in (0, N) else 2 * c / N)
    return out


def verify_polynomial(P, err, depth=0):
    coeff = P.coeffs()
    if coeff and coeff[0] > err + sum(abs(v) for v in coeff[1:]):
        return 1
    demand(depth < 18, "subdivision", depth, P[0], err)
    return sum(
        verify_polynomial(P(arb_poly([sign, 1]) * (arb(1) / 2)), err, depth + 1)
        for sign in (-1, 1)
    )


def panel(n, lo, hi):
    # Conservative selection of K and N. Positivity is checked independently.
    target = min(value(n, T, 4).abs_lower() for T in (lo, hi)) / 10**6
    demand(target > 0, "endpoint", n, lo, hi)
    K = next(k for k in range(2, 7) if image_error(n, lo, hi, k) < target)
    for N in range(16, 2001, 8):
        for r in range(3, 23):
            err = interpolation_error(n, lo, hi, arb(r) / 2, N)
            if err is not None and err < target:
                break
        else:
            continue
        break
    else:
        raise ArithmeticError("degree")
    coeff = interpolate(n, lo, hi, N, K)
    err += sum(c.rad() for c in coeff)
    with ctx.workprec(ctx.prec + 4 * N):
        # Clenshaw evaluation at the indeterminate X using midpoint coefficients.
        X = arb_poly([0, 1])
        u = v = arb_poly()
        for c in reversed(coeff[1:]):
            u, v = c.mid() + 2 * X * u - v, u
        P = coeff[0].mid() + X * u - v
        leaves = verify_polynomial(P, err)
    return (K, N, r, leaves)


def middle(n):
    m = n - 1
    cuts = [arb(n), arb(2 * m), arb(3 * m), arb(4 * m), arb(6 * m)]
    if m < 10:
        cuts.extend(arb(c * m) for c in (10, 16, 24))
    return [panel(n, left, right) for left, right in zip(cuts, cuts[1:])]


def late(n):
    """Test the small-degree spectral majorant at nt = log(n)+11/2."""
    m = n - 1
    b = arb(n).log() + arb(11) / 2
    Z = arb(1)
    E = V = arb(0)
    P = [arb(0)]
    for i in range(1, n):
        r = min(i, n - i)
        p = comb(n, i) ** 2 * (-b * i * (n - i) * (n + 1) / (n * n)).exp()
        demand(p < 1, "geometric bound", n, i)
        P.append(p)
        Z /= 1 - p
        E += r * p / (1 - p)
        V += r * r * p / (1 - p) ** 2
    # Subtract degrees one, and (if m>=8) two, from the majorizing product.
    L = 2 * P[1]
    W = Z * (E + (E**2 + V) / n) - (1 + arb(1) / n) * L
    if m >= 8:
        W -= (2 + arb(4) / n) * (3 * P[1] ** 2 + 2 * P[2])
    theta = arb.pi() * 2 / m
    ratio = theta / theta.sin() * n * n / (n * n - 1) * W / L
    demand(ratio < arb(9) / 10, "spectral bound", n, ratio)
    return ratio


def check_ranges():
    ctx.prec = 192
    for n in range(5, 49):
        demand(arb(n).log() + arb(11) / 2 < arb.pi() ** 2, "overlap")
        late(n)
    print("All 44 spectral bounds below 9/10. Time ranges overlap.")


if __name__ == "__main__":
    check_ranges()
    for n in list(map(int, sys.argv[1:])) or range(5, 49):
        demand(5 <= n <= 48, "degree")
        ctx.prec = 192 + 8 * n
        start = perf_counter()
        print(n, middle(n), round(perf_counter() - start, 2), flush=True)
