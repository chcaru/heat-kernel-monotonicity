"""Compare the central determinant derivative to a spectral sum at T=n.

Diagnostic only. Uses the Dynkin-label enumeration of check_extended and
the determinant of check_su_center. Does not certify the intervals again.
"""

from math import factorial, prod
import sys

from flint import arb, ctx
from check_extended import labels, B, V
from check_su_center import demand, val, error


def test(n):
    ctx.prec = 256 + 6 * n
    T = arb(n)
    t = arb.pi() ** 2 / T
    norm = prod(factorial(j) for j in range(n))
    nu = arb(n * n - 1) / 2
    factor = (
        arb(n).sqrt()
        * (T / n + t * n * nu / 6).exp()
        * (T / arb.pi()) ** nu
        / ((2 * arb.pi()) ** (n * (n - 1) // 2) * norm)
    )
    K = 4 if n < 9 else 3
    actual = (val(n, T, K) + arb(0, error(n, T, T, K).upper())) * factor / t
    den = B(n)
    phases = [(arb(2 * r) / n).cos_pi() for r in range(n)]
    count = 0
    spectral = arb(0)
    for x, charge, j in labels(n, 10 * n * n):
        dim, rem = divmod(V(x), den)
        demand(rem == 0)
        C = arb(j) / n
        spectral += dim**2 * C * phases[charge % n] * (-t * C).exp()
        count += 1
    # Tail using product of dimension sums on fundamental rays at 7/n.
    trace = arb(1)
    for i in range(1, n):
        term = total = arb(1)
        for h in range(41):
            mult = prod(arb(n + h - k) / (h + i - k) for k in range(i))
            ratio = mult**2 * (-arb(7) * i * (n - i) * (2 * h + n + 1) / n**2).exp()
            if h < 40:
                term *= ratio
                total += term
            else:
                demand(ratio < 1)
                total += term * ratio / (1 - ratio)
        trace *= total
    tail = 10 * n * (-10 * (arb.pi() ** 2 - 7)).exp() * trace
    demand(abs(spectral - actual) < tail, n, spectral, actual, tail)
    demand(abs(spectral - actual) < abs(actual) / 10**10, n)
    return count, abs(spectral - actual) / abs(actual)


if __name__ == "__main__":
    results = []
    for n in list(map(int, sys.argv[1:])) or range(4, 49):
        result = test(n)
        print(n, result[0], result[1].str(6), flush=True)
        results.append(result)
    print(len(results), "degrees", sum(a for a, _ in results), "weights")
