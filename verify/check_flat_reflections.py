"""Exact constant checks and interval tests of two reflection inequalities.

Run with python-flint 0.9.0. These tests illustrate Section 8 of
paper/flat-surfaces.tex. The proof there uses no discretization.
"""
from fractions import Fraction as Q
from math import factorial

from flint import arb, ctx, fmpq


def constants():
    # Partial sums are strict lower bounds for all the exponentials used here.
    def exp(x):
        return sum(Q(x)**j / factorial(j) for j in range(17))

    # Reflections for C >= 4 and C <= 4. In the latter range
    # tau >= 3*pi^2/16 > 27/16, since pi > 3.
    assert Q(25, 9)/exp(12) < Q(1, 10)
    assert 10 < exp(Q(8, 3))
    assert Q(9, 4)/exp(Q(135, 16)) < Q(1, 5)
    assert 40 < exp(Q(15, 4))
    # Second vertical derivative at the shortest half-period.
    assert 4/exp(Q(27, 2)) < Q(1, 10)
    assert 20 < exp(3)
    assert 7 < exp(2)
    assert 2/exp(8) < Q(1, 100) and Q(25, 2)/exp(4)*Q(100, 99) < Q(1, 4)
    assert 4/exp(6) < Q(1, 100) and 1/exp(1) + 2/exp(2)*Q(100, 99) < 1
    assert 1/exp(Q(15, 2)) < Q(1, 100) and 1/exp(4)*Q(100, 99) < Q(1, 50)
    assert Q(3, 4) + Q(1, 7) + Q(1, 50) < 1
    print("Rational comparisons for both reflections and the curvature passed.")


def cutoff(b, t, dual):
    """Shell k = max(|i|,|j|), 8k terms, b in [4/5,2] and |a| <= 1/2.

    On |x| <= 5/4 and 0 <= y <= b/2, the largest component of a
    displacement lies in [(k-3)/2, 2(k+1)]. For the dual vector
    (i,(j-ia)/b) the corresponding interval is [k/4,2k].
    Bound value, first derivatives and the second y derivative together.
    """
    pi = arb.pi()
    base = 4*pi*pi*t/16 if dual else 1/(16*t)
    c = 0 if dual else 3
    for k in range(4, 260):
        u = 4*pi*k if dual else (k+1)/t
        prefactor = (1+u+u*u+(0 if dual else 1/(2*t))) / (b if dual else 4*pi*t)
        first = 8*k*prefactor*(-base*(k-c)**2).exp()
        # The prefactor including 8k is a polynomial with nonnegative
        # coefficients and degree at most three.
        ratio = (arb(k+1)/k)**3 * (-base*(2*(k-c)+1)).exp()
        if ratio < 1 and first/(1-ratio) < arb("1e-74"):
            return range(1-k, k), arb(0, (first/(1-ratio)).upper())
    raise ArithmeticError("increase truncation search")


def evaluate(a, b, t, points, dual):
    pi = arb.pi()
    indices, error = cutoff(b, t, dual)
    answers = [[arb(0) for _ in range(4)] for _ in points]
    scale = 1/b if dual else 1/(4*pi*t)
    for j in indices:
        for i in indices:
            if dual:
                u, v = i, (j-i*a)/b
                c = (-4*pi*pi*t*(u*u+v*v)).exp()
                for (x, y), row in zip(points, answers):
                    phase = 2*(u*x+v*y)
                    z = c*phase.cos_pi()
                    w = -2*pi*c*phase.sin_pi()
                    row[0] += z
                    row[1] += u*w
                    row[2] += v*w
                    row[3] -= (2*pi*v)**2*z
            else:
                hx, hy = i+a*j, b*j
                for (x, y), row in zip(points, answers):
                    u, v = x-hx, y-hy
                    z = (-(u*u+v*v)/(4*t)).exp()
                    w = -z/(2*t)
                    row[0] += z
                    row[1] += u*w
                    row[2] += v*w
                    row[3] += (1-v*v/(2*t))*w
    return [[v*scale + error for v in r] for r in answers]


def compare(a, b, t, x, d):
    half, center = arb(1)/2, (1+a)/2
    y = b*d
    points = [(x, y), (-x, y), (center+x, y), (center-x, y),
              (arb(0), y), (half, y), (center, y),
              (x, arb(0)), (center+x, b/2), (half, arb(0))]
    images, modes = [evaluate(a, b, t, points, dual) for dual in (False, True)]
    for r, s in zip(images, modes):
        for z, w in zip(r, s):
            assert (z-w).contains(0) and abs(z-w) < arb("1e-66")
    for table in (images, modes):
        assert table[0][0] > table[1][0] and table[2][0] > table[3][0]
        assert table[4][1] > 0 > table[5][1] and table[6][1] > 0
        assert table[7][2] > 0 > table[8][2]
        assert table[9][3] < 0
    return len(points)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    constants()
    ctx.prec = 352
    eps = fmpq(1, 10**18)
    count = points = 0
    for A in (eps, fmpq(27, 100), fmpq(1, 2)-eps):
        a = arb(A)
        for b in ((1-a*a).sqrt(), arb(137)/100):
            for C in (arb(2), arb(3), arb(4), arb(9)/2, arb(12)):
                t = b*b/(4*C)
                count += 1
                points += compare(a, b, t, arb(3)/16, arb(1)/5)
                print("Case", count, "passed", flush=True)
    for a, b, C, x, d in [
        (arb(eps), arb(1), arb(4), arb(eps), arb(eps)),
        (arb(1)/2-eps, arb(1), arb(4), arb(1)/2-eps, arb(1)/2-eps),
        (arb("0.40485737199249666"), arb("1.7949592466800066"),
         arb("1.5672088747879667"), arb("0.3928012695329764"), arb("0.3870239579587871")),
    ]:
        count += 1
        points += compare(a, b, b*b/(4*C), x, d)
        print("Case", count, "passed", flush=True)
    assert count == 33 and points == 330
    print(2*count, "reflection signs,", 5*count, "boundary signs,", count, "curvatures.")
    print(4*points, "pairs of image and Fourier enclosures agree to 1e-66.")


if __name__ == "__main__":
    main()
