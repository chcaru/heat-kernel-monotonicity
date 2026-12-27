"""Endpoint comparison on the rational SU(4) ray in short-rises.

A certificate over rationals, using the same normalization as
check_su4_onset.py. The two collision patterns need different
orders of differentiation. Run python verify/check_su4_chord.py.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product

from check_su4_onset import Ball, PAIRS, PI, U, decay, shell, trig

Y = tuple(Q(a, 16) for a in U)
R = Q(143, 144)
L = Q(35, 4)
RATE = 4
CUT = 1536
START = Q(9, 8)
LEFT = 1211212990849
DEN = 10**12


def cubic(z):
    """[h^3] of V(z+hD) exp(-T(2h<z,D> + 2h^2)), D=(1,0,0,-1)."""
    direction = (1, 0, 0, -1)
    c = [Q(1), Q(0), Q(0), Q(0)]
    for i, j in PAIRS:
        c = [
            (z[i] - z[j]) * x + (direction[i] - direction[j]) * y
            for x, y in zip(c, [0] + c[:3], strict=True)
        ]
    x = z[0] - z[3]
    return (
        c[3],
        -2 * x * c[2] - 2 * c[1],
        2 * x * x * c[1] + 4 * x * c[0],
        -Q(4, 3) * x**3 * c[0],
    )


def tables():
    full = defaultdict(lambda: [Q(0)] * 4)
    inner = defaultdict(lambda: [Q(0)] * 4)
    ref = R**2 * sum(x * x for x in Y)
    for k in product(range(-3, 4), repeat=4):
        if sum(k):
            continue
        for r, table in [(R, inner), (1, full)]:
            z = [x * r + j for x, j in zip(Y, k, strict=True)]
            d = sum(x * x for x in z) - ref
            assert d >= 0
            if r == R:
                # [h] in direction (1,0,0,0).
                a, b = Q(1), Q(0)
                for i, j in PAIRS:
                    a, b = a * (z[i] - z[j]), b * (z[i] - z[j]) + int(i == 0) * a
                vals = (b, -2 * z[0] * a, 0, 0)
            else:
                vals = cubic(z)
            for i, val in enumerate(vals):
                table[d][i] += val
    return inner, full


def terms():
    inner, full = tables()
    A, B = trig(R / 4), trig(R)
    D = PI * A * A * B * B * trig(3 * R / 4)
    C = trig(Q(1, 4))
    E = 2 * PI * PI * PI * C * C * C
    weight = D / E
    assert len(inner) == 118 and len(full) == 52
    assert 0 < weight < Q(1, 10000)
    keep = []
    small = Ball.enclose(0)
    for d in sorted(set(inner) | set(full)):
        a, b, c, e = [x - weight * y for x, y in zip(inner[d], full[d], strict=True)]
        f = decay(d * L)
        if d >= RATE:
            small += (abs(a) + abs(b) * L + abs(c) * L**2 + abs(e) * L**3) * f
        else:
            keep.append(
                (
                    1 - d / RATE,
                    f * (a + b * L + c * L**2 + e * L**3),
                    f * (b + 2 * c * L + 3 * e * L**2) / RATE,
                    f * (c + 3 * e * L) / (RATE**2),
                    f * e / (RATE**3),
                )
            )
    return keep, small


def generate(keep, length):
    """Coefficients in (RATE*(T-L))^k/k! including the exponential tilt."""
    terms = [list(row) for row in keep]
    for _ in range(length):
        yield terms
        for row in terms:
            q, a, b, c, d = row
            row[1:] = q * a + b, q * b + 2 * c, q * c + 3 * d, q * d


def early():
    assert PI * PI > L * START
    # m >= 4. Include both collision types, with 0 < D/E < 1.
    tail = 1000 * L**3 * 10**12 * decay(12 * L)
    ratio = Q(6, 5) ** 12 * decay(8 * L)
    assert ratio < Q(1, 2) and 2 * tail < Q("1e-27")

    main, small = terms()
    assert len(main) == 19 and small + 2 * tail < Q("2e-13")
    # At k=0,...,CUT-1 use the derivative recurrence. At CUT
    # replace each monomial coefficient by its absolute value.
    for rows in generate(main, CUT):
        assert sum(a for _, a, _, _, _ in rows) > Q("1e-9")
    assert main[0][0] == 1 and all(x == Ball(0, 0) for x in main[0][2:])
    assert main[0][1] > Q(45, 1000)
    other = [(q, abs(a), abs(b), abs(c), abs(d)) for q, a, b, c, d in main[1:]]
    assert all(0 < row[0] < Q(CUT - 2, CUT + 1) for row in other)
    # All monomials decrease in coefficient magnitude from CUT on.
    for rows in generate(other, CUT + 1):
        pass
    assert sum(a for _, a, _, _, _ in rows) < Q(20, 1000)
    print(f"19 energies. First {CUT} coefficients above 1e-9, then above 0.025.")
    print("Discarded part below 2e-13 for T >= 35/4.")


def spectral():
    # Group the endpoint differences at each eigenvalue by branching.
    A = defaultdict(lambda: Ball(0, 0))
    for m in range(1, 10):
        for p, row in shell(m).items():
            for k, mult in row.items():
                A[p] += mult * (trig(Q(k, 8), True) - trig(Q(k, 8) * R, True))
    assert sorted(A)[:2] == [15, 20]

    # Bound BOTH the difference and its scaled derivative via p.
    first = 8 * 10 * 14 * 11**14 * decay(90)
    ratio = Q(11 * 15, 10 * 14) * Q(12, 11) ** 14 * decay(Q(9 * 27, 16))
    assert ratio < Q(1, 2) and 2 * first < Q("1e-21")
    bound = 5 * decay(5 * START) * A[20]
    for p, v in A.items():
        if p > 20:
            bound += (p - 15) * decay(p * START / 4) * Ball(0, max(0, v.high))
    assert bound + 2 * first < -Q(7, 10**5)
    print("Strict decrease in z, scaled derivative below -7e-5.")
    for i, sign in ((0, -1), (1, 1)):
        t = Q(LEFT + i, DEN)
        assert t > START
        diff = sum(decay(p * t / 4) * v for p, v in A.items())
        assert sign * diff > Q("1e-17") + 2 * first
    print(f"1.{LEFT - DEN:012} < endpoint threshold < 1.{LEFT + 1 - DEN:012}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    early()
    spectral()
