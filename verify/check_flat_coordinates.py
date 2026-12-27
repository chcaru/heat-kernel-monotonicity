"""Exact bounds for the circle estimates in flat-surfaces.tex.

The grid argument is one-dimensional twice, once to get the two constants
in each row, then to apply that row throughout the x interval. All bounds
use fractions, including the exponential remainders.
"""
from fractions import Fraction as F
from functools import cache


# Times in hundredths, constants in thousandths.
ROWS = ((100, 200, 1480, 580), (200, 280, 3650, 430),
        (280, 340, 8200, 310), (340, 400, 14900, 215))


@cache
def lower(u):
    """Lower bound for exp(u) on [0,16]."""
    assert 0 <= u <= 16
    term = total = F(1)
    for k in range(1, 65):
        term *= F(u)/k
        total += term
    # For u <= 16 the tail after k=64 is smaller than term_64/2.
    assert F(u)/65 <= F(1, 4)
    return total


@cache
def upper(u):
    """Upper bound for exp(u), with a geometric tail."""
    from math import factorial
    return lower(u) + F(u)**64 / (2*factorial(64))


def scalar_bounds():
    # The image weights use exp(-a), a >= 4.9. Apart from exponents
    # 0 and 1 they are bounded by moments of all integers n >= 3.
    pi0, pi1 = F(314159, 100000), F(314160, 100000)
    assert pi0**2/2 > F("4.9")
    assert lower(F("4.9")) > 130 and lower(F("9.8")) > 18000
    z = F(1, 130)
    tail = [3**j*z**2 / (1-2*z) for j in (0, 1, 2)]  # divided by z
    small, big = F(".9"), F("1.1")
    assert (1-tail[1])/(1+z*(1+tail[0])) > small
    assert 1+tail[1] < big and 1+tail[2] < big
    assert (1-tail[2])/(1+z*(1+tail[0])) - big**2*z > small
    assert 9/(1-2*z) < 10
    assert -2*small**2 + 10*z < F("-1.5")
    assert big**2 < F("1.5")*F("4.9")
    az = F("4.9")*z
    assert 16*big**2*az < small
    assert F(1, 2)-2*az*big > F(".4")
    assert pi0/4 - pi1*big/18000 > F(".785")
    assert 2/pi0 < F(".637") and 4/pi1 > F("1.27")

    # Circle endpoint and convexity estimates. x >= 1 in the first
    # inequality and a >= 1 in the alternating second derivative.
    e = lower(1)
    assert pi1 < 2*e*(1-1/e**2)
    assert lower(F(".8")) > 2
    assert 4/e**4*(1+1/e**4)**2 < 1

    # Three ranges x/y for y >= 4. Use log v >= 2(v-1)/(v+1) at v=1.96.
    c = F(".49")
    assert (1-1/lower(16))**2/2 > c
    assert c*e > 1+3/e**3
    assert 1+2*(4*c-1)/(4*c+1) > 12/e**2
    assert 2/e**2 < F(1, 2)

    # Anisotropic parity lattice. The small-time estimate on -f'
    # uses the second moment on nonnegative triangular numbers.
    assert 16/(1-e**-8)**4 < 24
    h = F(".09")
    assert pi0**2/4 > F("2.45") and lower(F("2.45"))*h > 1
    assert (1+h**2)/(1-h**2)**3 < big
    assert 16*big*F("2.45")*h < 4
    assert 2-2*h**3 > F("1.9")
    assert 4*F("1.9")-6*F("1.9")**2*h > 5
    assert 1+2/(lower(pi0)-1) < F(3, 2)
    # For a>3.2, d>=3a: q(a)>=1-4/a, and -N'(x) >= 2/pi - 3d^2 exp(-d).
    d0 = F("9.6")
    assert pi0**2/3 > F("3.2")
    assert 1-4*big/lower(d0) > F(".99")
    assert 16*big/lower(d0) < F(".99")**2
    assert 16*big < 6*pi0*F(".99")
    assert 27*F("3.2")**2 < lower(F("6.4"))
    assert 2*F("1.9")-F("1.9")**2*h > 3 and 6 > pi1
    print("Image moments, endpoint bounds, large times and parity constants verified")


def constants(i):
    a, b = F(i, 100), F(i+1, 100)
    C = lower(a)*(1-1/lower(4*a))**2/2*(1+8/(upper(4*b)+1))
    H = 4/upper(b)*(a-1 + 8*a/upper(4*b) + (3*a-1)/upper(2*b))
    return C, H


def estimate(j, A, B):
    u, v = F(j, 100), F(j+1, 100)
    return 4*A*v/upper(3*v) + B*lower(u)*(1-1/lower(4*u))**2/2


def main():
    scalar_bounds()
    assert ROWS[0][0] == 100 and ROWS[-1][1] == 400
    assert all(row[1] == nxt[0] for row, nxt in zip(ROWS, ROWS[1:]))
    for first, last, a, b in ROWS:
        A, B = F(a, 1000), F(b, 1000)
        for x in (0, F(1, 2)):
            assert A*(F(".785")-F(".637")*x)+B*F("1.27")*x > F("1.01")
        mins = tuple(map(min, zip(*(constants(i) for i in range(first, last)))))
        assert mins[0] > A and mins[1] > B
        result, j = min((estimate(j, A, B), j) for j in range(50, 400))
        assert result > F("1.01")
        print(f"{first}..{last} A={a} B={b} min>{result*100000//1}/100000 at j={j}")
    print("300 y intervals and 1400 x intervals verified with fractions")


if __name__ == "__main__":
    main()
