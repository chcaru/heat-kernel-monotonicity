"""Mellin signs on the SU(4) ray in short-rises. Run without -O.

Use Jacobi-Trudi for values and derivatives at a point. Group by
the heat exponent and integrate using the upper incomplete gamma.
Bound the whole small-time part including collisions by Taylor's theorem.
All assertions are on interval bounds, including those for the tails.
"""

from collections import defaultdict
from itertools import combinations_with_replacement
from math import comb

from flint import acb, arb, ctx


WIDTH = 65
DEN = 10**12
TESTS = -24974255267, 3854339169750, 5912797531299, 999988695994


def heat(s, width):
    # The complete symmetric polynomials and their first derivatives.
    h = [acb(1)] + [acb(0)] * (width + 1)
    g = [acb(0)] * (width + 2)
    for a in (5, 5, 1, -11):
        u = s * a / 8
        w = acb(u.cos_pi(), u.sin_pi())
        dw = acb(0, arb.pi() * a / 8) * w
        for j in range(1, len(h)):
            g[j] += w * g[j - 1] + dw * h[j - 1]
            h[j] += w * h[j - 1]
    h.extend([acb(0), acb(0)])
    g.extend([acb(0), acb(0)])
    value, slope = defaultdict(acb), defaultdict(acb)
    count = 0
    for c, b in combinations_with_replacement(range(width), 2):
        # Delete row 1 and column 1, 2 or 3 of Jacobi-Trudi.
        def det(i, j):
            u, v, r, z = b + i, b + j, c + i - 1, c + j - 1
            return h[u] * h[z] - h[v] * h[r], g[u] * h[z] + h[u] * g[z] - g[v] * h[
                r
            ] - h[v] * g[r]

        x, dx = det(0, 1)
        y, dy = det(-1, 1)
        z, dz = det(-1, 0)
        for a in range(b, width):
            count += 1
            p = 4 * (a * a + b * b + c * c + 3 * a + b - c) - (a + b + c) ** 2
            d = (
                (a - b + 1)
                * (a - c + 2)
                * (a + 3)
                * (b - c + 1)
                * (b + 2)
                * (c + 1)
                // 12
            )
            value[p] += d * (h[a] * x - h[a + 1] * y + h[a + 2] * z)
            slope[p] += d * (
                g[a] * x
                - g[a + 1] * y
                + g[a + 2] * z
                + h[a] * dx
                - h[a + 1] * dy
                + h[a + 2] * dz
            )
    assert count == comb(width + 2, 3)
    assert value.pop(0) == 1 and slope.pop(0) == 0
    assert all(v.imag.contains(0) for table in (value, slope) for v in table.values())
    print(count, "characters and", len(value), "levels")
    return [{p: v.real for p, v in table.items()} for table in (value, slope)]


def moment(rows, beta, start):
    b = arb(beta)
    return sum(
        v * ((arb(p) * start / 4).gamma_upper(b)) * (arb(4) / p) ** b
        for p, v in rows.items()
    )


def errors():
    pi = arb.pi()
    # With h=1-s, spectral cutoff 1/20, T = pi^2/t.
    # The factors of D=S/h^2 and its logarithmic derivative.
    s = (arb(99) / 100).union(1)
    h = 1 - s
    assert pi**2 * 43 * s * s / 64 > arb("6.4")
    assert 20 * pi**2 > 19
    # Sinc and its derivative by cos(x) >= 1-x^2/2 and |sin(x)| <= |x|.
    low = 1 - (pi * h) ** 2 / 6
    assert pi**3 * (pi * s / 4).sin() ** 2 * (3 * pi * s / 4).sin() * low**2 > 1
    assert (
        pi / 2 * abs((pi * s / 4).cot())
        + 3 * pi / 4 * abs((3 * pi * s / 4).cot())
        + 2 * pi**2 * h / 3 / low
    ) < 6
    # Coefficient norms of F: <= 5 B^7 T. Each derivative costs
    # at most 7 + 6T <= 7T on the 125 shifts with m<=2.
    near = 5 * 6**7 * 125 * 7**3
    assert near + 1 < 10**11
    # For m>=3 we can even allow the exponential multiplier from the wall proof.
    assert (arb(10) / 8) ** 17 * (-arb(6) * 19).exp() < arb(1) / 2
    assert 2 * 10**5 * 8**17 * 19**8 * (-arb("5.6") * 19).exp() < arb("1e-15")
    # The kernel and first derivative: (1+1+6+2T) times the
    # 10^11*T^4 bound times the heat prefactor. Allow two values.
    assert 2 * 3 * 10**11 * pi**10 * pi.sqrt() ** 15 / 384 * (arb(1) / 4).exp() < 10**19
    start = arb(1) / 20
    # For beta in [-1,7] use t^(-2) on (0,start). Substitute x = 6.4/t.
    q = arb("6.4") / start
    early = 10**19 * start ** (-arb(27) / 2) * (-q).exp() / (q - arb(27) / 2)
    assert early < arb("1e-21")

    def term(m):
        a = arb(m) * (m + 6) / 2
        assert a > 6 / start
        return (
            (m + 1) ** 14
            * (13 * m)
            * start ** (-2)
            * (-a * start).exp()
            / (a - 6 / start)
        )

    # Ratio bound ignoring improvement from a-6/start.
    r = (
        (arb(WIDTH + 2) / (WIDTH + 1)) ** 14
        * (WIDTH + 1)
        / WIDTH
        * (-(2 * WIDTH + 7) * start / 2).exp()
    )
    assert r < arb(1) / 2
    assert 2 * term(WIDTH) < arb("1e-21")
    print("Two omitted parts each below 1e-21 for -1 <= beta <= 7.")
    return start


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    ctx.prec = 256
    a = errors()
    A, B = heat(arb(1), WIDTH)
    C, D = heat(arb(143) / 144, WIDTH)
    data = [B, {p: A[p] - C[p] for p in A}, D]
    for j, n in enumerate(TESTS):
        for i, sign in enumerate((-1, 1)):
            x = arb(n + i) / DEN
            if j == 3:
                assert x > arb(99) / 100
                b = arb(0)
                g = heat(x, WIDTH)[1]
            else:
                b, g = x, data[j]
            assert -1 < b < 7
            v = moment(g, b, a)
            print("Test", j + 1, n + i, v.str(12), flush=True)
            assert sign * v > arb("5e-18") + 2 * arb("1e-21")
    print("Three order brackets and the limiting radius passed.")


if __name__ == "__main__":
    main()
