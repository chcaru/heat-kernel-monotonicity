"""One-time obstruction on dual root tori. See flat-surfaces.tex.

Rational estimates for the n >= 5 comparison in type A, followed by
image and frequency bounds for E6* and E7*. Python standard library.
The companion audit uses orbits and ball arithmetic instead.
"""
from collections import Counter
from fractions import Fraction as F
from math import comb

from check_classification import dot, mul
from check_flat_roots import exp_lower, geometry, integers, sinebounds, tails

# Columns are fundamental-weight coordinates of the test points.
POINT = {6: tuple(F(x, 6) for x in (1, 2, 0, 0, 0, 1)),
         7: tuple(F(x, 8) for x in (3, 0, 0, 0, 0, 0, 2))}
IMAGE = {
    6: tuple(F(x, 9) for x in (1, -4, 2, 12, -21, 4, 28, -36, 5, 16, -16, 12, 7, 8)),
    7: tuple(F(x, 16) for x in (1, 0, -10, 16, -5, -16, 60, -96, 46, 80, -200, 272, -196,
                                -176, 550, -592, 328, 336)),
}
COUNTS = {6: (1152, 4159), 7: (1690, 14673)}
# Lower bounds for the Fourier coefficients in ascending powers of exp(-2b).
DUAL = {6: (F(57, 100), -5, 0, -19, 0), 7: (F(65, 100), -5, 0, -1, -45)}


def exp_upper(x):
    assert 0 <= x < 1
    return exp_lower(x, 12) + x**13/(1-x)


def circle():
    # s <= 8. All right sides used to bound remainders are increasing in x.
    x = F(3, 10)
    assert exp_lower(F(313, 100)**2 / 8)*x > 1
    total = 1+2*x+2*x**4/(1-x**5)
    assert 6*total**2/(1-x**7) < 16
    assert 6*x**4+6*x**6+16*x**7 < F(1, 10)
    assert 3*x**2+6*x**4+3*x**10+16*x**7 < F(1, 2)
    assert (1+F(61, 10)*x**2)*2/(1-x**10) < 5
    assert F(61, 10)+7*x**2+5*x**6 < F(27, 4)
    assert 4/(1-F(9, 4)*x**10) < 5
    assert F(27, 4)+(1+F(27, 4)*x**2)*5*x**4 < F(341, 50)
    assert (F(341, 50)-F(3, 2))*x**2 < F(1, 2)

    # s >= 8. Put c=4 log 2 < 14/5. Evaluate at n=5 and bound n>=6.
    c = F(14, 5)
    assert exp_lower(c/4) > 2 and exp_lower(F(12)) > 10001
    for n, a, z, target in [(5, F(113, 100), F(43, 100), F(7, 2)),
                             (6, F(5, 4), F(12, 25), F(21, 5))]:
        r = 1 - c/8 * (F(3, 5) if n == 5 else 1)
        assert r*a*a > 1 and c*(n-2)/(n*n*r) < z
        assert 16*(1-2/(n*r)) > 6
        assert 2*a*exp_upper(z)*F(10001, 10000) < target
        assert (n-1)-(n+1)/exp_lower(F(16, n)) > target
    print("Type A dual: strict circle comparisons in both ranges.")


def exceptional(n):
    c, g, *_ = geometry(n)
    q = POINT[n]
    p = mul(g, q)
    r = dot(p, q)
    assert r == {6: F(5, 9), 7: F(9, 16)}[n]
    pol = Counter()
    count = 0
    for norm, v in integers(g, q, 5):
        count += 1
        k = (norm-r)*(n-3)
        assert k.denominator == 1 and k >= 0
        pol[int(k)] += dot(p, v)-r
    assert count == COUNTS[n][0]
    assert {k: v for k, v in pol.items() if v} == {
        k: v for k, v in enumerate(IMAGE[n]) if v}
    upper = F(1, 10-n)
    assert exp_lower(F(9, 2*(n-3)))*upper > 1
    degree = len(IMAGE[n])-1
    lower = min(sum(pol[j]*upper**j*F(comb(i, j), comb(degree, j))
                    for j in range(i+1)) for i in range(degree+1))
    assert lower > F(1, 50)
    print(f"E{n}* image: {count} vectors, minimum Bernstein coefficient {lower}")

    step = F(1, 75)
    assert exp_lower(F(13, 3))*step > 1
    freq = Counter()
    count = 0
    for norm, v in integers(c, (0,)*n, 11):
        count += 1
        slope = dot(q, v)
        phase = slope % 1
        if not phase or phase == F(1, 2):
            continue
        if phase > F(1, 2):
            phase, slope = 1-phase, -slope
        assert norm in (2, 4, 6, 8, 10)
        freq[(int(norm/2)-1, phase)] -= slope
    assert count == COUNTS[n][1]
    bb = Counter()
    for (k, phase), a in freq.items():
        bb[k] += a*sinebounds(n+1)[phase][int(a < 0)]
    assert all(bb[k] >= y for k, y in enumerate(DUAL[n]))
    lower = sum(step**k*a for k, a in enumerate(DUAL[n]))
    assert lower > F(1, 2)
    print(f"E{n}* dual: {count} vectors, lower bound {lower} before tail")


if __name__ == "__main__":
    circle()
    tails()
    for rank in (6, 7):
        exceptional(rank)
