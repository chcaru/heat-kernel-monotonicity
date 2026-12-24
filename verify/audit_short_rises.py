"""Independent numerical diagnostics for short-rises.tex, not proof code.

Use Python 3.12 with python-flint 0.9.0. The image sums retain two
shells, separate coincident eigenangles and use finite differences.
The ball arithmetic controls rounding only. No truncation, separation
or differentiation errors are enclosed.
"""

from itertools import combinations
import math
from flint import arb, ctx


def face(n, m, s):
    """Use angle differences, without evaluating the closed h formula."""
    p = m - s
    angles = [2 * math.pi * s / m] * p + [-2 * math.pi * p / m] * s + [0.0] * (n - m)
    # Only pairs with one middle index can contribute. First project the
    # derivative vector to the face by averaging the extreme entries.
    g = [0.0] * n
    for i in range(m):
        x = angles[i]
        v = 1 / x - 0.5 / math.tan(x / 2)
        g[i] = (n - m) * v
        for k in range(m, n):
            g[k] -= v
    g[:m] = [math.fsum(g[:m]) / m] * m
    derivative = math.fsum(x * x for x in g) / 2
    # Diagonal of a random rank-s complex projector has beta(s,m-s)
    # entries, with constant sum. Thus all cross-covariances are known.
    variance = p * s / (m * m * (m + 1))
    kappa = 4 * math.pi**4 * (s * variance - s * (s - 1) * variance / (m - 1))
    return derivative, derivative**2 / (2 * kappa)


def enumerate_faces():
    count = 0
    for n in range(4, 65):
        best = [(0, 0, 0)] * 2
        closed = []
        for m in range(2, n + 1):
            h = math.pi / math.tan(math.pi / m) - m + m / (m - 1)
            closed.append(
                (
                    n * m * (n - m) * h * h / (8 * math.pi**2),
                    n
                    * n
                    * m**4
                    * (n - m) ** 2
                    * (m + 1)
                    * h**4
                    / (512 * math.pi**8 * (m - 1)),
                )
            )
            for s in range(1, m // 2 + 1):
                count += 1
                for i, x in enumerate(face(n, m, s)):
                    best[i] = max(best[i], (x, m, s))
        for i, (v, m, s) in enumerate(best):
            assert s == 1 and math.isclose(v, max(z[i] for z in closed), rel_tol=1e-11)
        if n in (4, 8, 16, 32, 64):
            print("degree / maximizing m for slope and gain", n, best[0][1], best[1][1])
    print("face patterns", count)


def sample(n, m, t, precision, sep):
    ctx.prec = precision
    pi = arb.pi()
    h = pi / (pi / m).tan() - m + arb(m) / (m - 1)
    slope = n * m * (n - m) * h**2 / (8 * pi**2)
    kappa = 4 * pi**4 * (m - 1) ** 2 / (m * m * (m * m - 1))
    width = slope * t**3 / kappa
    gain = slope**2 * t**4 / (2 * kappa)
    # The logarithm in turns for q+t B_q. Add one turn to the lower
    # extreme after radial scaling. This gives total sum one in the
    # image formula of the classical groups paper, Section 5.
    top = arb(1) / m - t * (n - m) * h / (4 * pi**2)
    angles = [top] * (m - 1) + [top - 1] + [t * m * h / (4 * pi**2)] * (n - m)
    pairs = list(combinations(range(n), 2))
    shifts = []
    for i in range(n):
        k = [0] * n
        k[i] = -1
        shifts.append(k)
    for i, j in pairs:
        for pos in range(n):
            if pos not in (i, j):
                k = [0] * n
                k[i] = k[j] = -1
                k[pos] = 1
                shifts.append(k)

    def value(u):
        r = 1 - u * width
        x = [r * v + (2 * i + 1 - n) * sep for i, v in enumerate(angles)]
        x[m - 1] += 1
        den = math.prod((pi * (x[i] - x[j])).sin() for i, j in pairs)
        total = arb(0)
        for k in shifts:
            y = [a + b for a, b in zip(x, k)]
            vand = math.prod(y[i] - y[j] for i, j in pairs)
            total += vand * (-(pi**2) * sum(a * a for a in y) / t).exp()
        result = (-1) ** (n - 1) * total / den
        assert result > 0
        return result.log()

    def diff(u):
        delta = arb(1) / 1000
        return (value(u + delta) - value(u - delta)) / (2 * delta)

    # Estimate the critical parameter by a secant step, with scaled
    # abscissas 0 and 2. Report three ratios predicted to tend to one.
    d0, d2 = diff(arb(0)), diff(arb(2))
    minimum = 2 * d0 / (d0 - d2)
    # Use a point estimate as the next input. Reusing the whole secant
    # enclosure at every copy of an angle loses the cancellations.
    return -d0 / (width * t * slope), minimum, (value(0) - value(minimum.mid())) / gain


def images():
    for n, m in [(4, 3), (6, 3), (6, 5), (8, 4), (8, 6)]:
        last = None
        for k in (100, 500, 2500):
            ctx.prec = 1024
            a = sample(n, m, arb(1) / k, 1024, arb(10) ** -27)
            b = sample(n, m, arb(1) / k, 1536, arb(10) ** -38)
            assert all(abs(x - y) < arb("1e-10") for x, y in zip(a, b))
            errors = [abs(x - 1) for x in b]
            if last is not None:
                assert all(e < old for e, old in zip(errors, last))
            last = errors
            print("n, m, 1/t, slope, width, gain", n, m, k, *(x.str(8) for x in b))


if __name__ == "__main__":
    enumerate_faces()
    images()
