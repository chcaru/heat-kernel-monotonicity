"""Check the Gaussian determinant against the earlier character calculation.

The default is a diagnostic at T=n. Use --profile for Corollary 6.3. The proof of positivity on the whole range in
Appendix B runs separately and requires only check_su_edge.py.
"""

from math import comb, factorial, prod
import sys
from flint import acb, acb_mat, arb, ctx
from check_extended import spectrum
from check_su_edge import demand, image_error, value


def gaussian(n):
    m = n - 1
    T = arb(n)
    t = arb.pi() ** 2 / T
    p = n * m // 2
    d = m * (m - 1) // 2
    norm = prod(factorial(j) for j in range(n))
    A = (
        arb(n).sqrt()
        * (t * n * (n * n - 1) / 12).exp()
        * (arb.pi() / t) ** (arb(n * n - 1) / 2)
        / (2**p * norm)
    )
    err = image_error(n, T, T, 4)
    G = value(n, T, 4) + arb(0, err.upper())
    return (
        n
        * A
        * G
        * (T * n / (m * m)).exp()
        / (arb.pi() ** d * (m * (arb(1) / m).sin_pi()) ** m)
    )


def character(n):
    m = n - 1
    J = 10 * n * n
    rows, count = spectrum(n, J)
    sine = [(arb(2 * j) / m).sin_pi() for j in range(m)]
    S = arb(0)
    b = arb.pi() ** 2
    for j, row in enumerate(rows):
        if any(row):
            S += sum(c * s for c, s in zip(row, sine)) * (-b * j / (n * n)).exp()
    # Each positive fundamental-weight ray has successive summand ratios
    # decreasing with h. Bound the remainder of the ray geometrically.
    # Submultiplicative dimensions and superadditive Casimirs majorize
    # K_{7/n}(1) by the product of the ray sums.
    Z = arb(1)
    for i in range(1, n):
        term = charge = arb(1)
        for h in range(41):
            R = prod(arb(h + n - j) / (h + i - j) for j in range(i))
            r = R**2 * (-arb(7) * i * (n - i) * (2 * h + n + 1) / (n * n)).exp()
            if h == 40:
                demand(r < 1, "geometric bound")
                charge += term * r / (1 - r)
            else:
                term *= r
                charge += term
        Z *= charge
    # |E[k sin(k theta)]| <= theta C/(n+1) by (cov) in Section 7.
    # u exp(-(b-7)u) decreases for u=C/n >= 10.
    tail = 2 * arb.pi() / m * 10 * (-10 * (b - 7)).exp() * Z
    demand(tail < S / 10**6, "tail", n, tail, S)
    return 2 * arb.pi() * S, 2 * arb.pi() * tail, count


def audit(n):
    ctx.prec = 256 + 8 * n
    slope = gaussian(n)
    approx, err, count = character(n)
    demand(slope > 0 and abs(slope - approx) < err, "comparison", n, slope, approx, err)
    print(
        n,
        count,
        "weights, relative difference",
        float(abs(slope - approx) / slope),
        "relative tail bound",
        float(err / approx),
        flush=True,
    )


def profile(n, z):
    """Check the two terms at the foot, using an undifferentiated determinant."""
    ctx.prec = 256 + 8 * n
    m = n - 1
    D = arb(1) / m
    X = arb(z) * m
    T = X / 2
    K = 2

    # Form entries by the binomial formula, without the derivative recurrence.
    def block(k):
        rows = []
        E = (-T * k * k).exp()
        powers = [arb(1)]
        for i in range(1, m):
            powers.append(powers[-1] * (-X * k) / i)
        for j in range(m):
            rows.append(
                [
                    E
                    * sum(
                        comb(r, i) * k ** (r - i) * powers[j - i]
                        for i in range(min(j, r) + 1)
                    )
                    for r in range(n)
                ]
            )
        y = arb(k) - D
        L = (-T * y * y).exp()
        rows.append([L * (y**r if r else 1) for r in range(n)])
        return acb_mat(rows)

    A = [block(k) for k in range(-K, K + 1)]
    M = 2 * n * K + 1
    b = arb(0)
    for i in range(M // 2 + 1):
        q = acb(arb(2 * i) / M).exp_pi_i()
        mat = A[-1]
        for a in reversed(A[:-1]):
            mat = q * mat + a
        b += (q ** (M + 1 - n * K) * mat.det()).real * (2 if i else 1)
    # The same row error bound applies with the simpler last row.
    error = arb(0, image_error(n, T, T, K).upper())
    den = b * m**m / M + error
    slope = -(value(n, T, K) + error) / den
    leading = arb.pi() ** 2 / 3 - z
    correction = (z + z * z * (1 - arb(4) / z).sqrt()) / m
    gap = slope - leading - correction
    demand(den > 0 and slope < 0 and abs(gap) < abs(correction), "profile", n, z, slope)
    print(
        n,
        z,
        "slope",
        float(slope),
        "leading error",
        float(slope - leading),
        "two-term error",
        float(gap),
        flush=True,
    )


if __name__ == "__main__":
    if sys.argv[1:] == ["--profile"]:
        for n in (12, 24, 48):
            for z in (5, 8, 12):
                profile(n, z)
        sys.exit(0)
    for n in list(map(int, sys.argv[1:])) or range(5, 49):
        audit(n)
