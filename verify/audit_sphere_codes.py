"""Independent time-Taylor audit of the sphere inequalities in isolated.tex.

Generate zonal coefficients by power series. Multiply the time jets
before taking bounds, with no monotonicity assumption in heat time.
The angular strips use the two product comparisons in the paper.
"""
from fractions import Fraction as F
from functools import cache
from math import comb

from flint import arb, arb_poly, ctx

N = 128
ORDER = 24


def as_ball(x):
    return arb(x.numerator)/x.denominator


@cache
def cosine(v):
    return (arb.pi()*(1-as_ball(v))/2).cos()


@cache
def coefficients(m, v):
    # Recurrence for (1-2cx+x^2)^(-(m+1)/2), obtained by differentiation.
    c = [arb(1)]
    co = cosine(v)
    for j in range(1, N):
        u = (2*j+m-1)*co*c[-1]
        if j >= 2:
            u -= (j+m-1)*c[-2]
        c.append(u/j)
    return [x-(c[j-2] if j >= 2 else 0) for j, x in enumerate(c)]


def series(m, v, start, width):
    rows = [[arb(0)]*ORDER for _ in range(2)]
    errors = [arb(0), arb(0)]
    # Because N >= 2*m the dimension ratios are at most 3 throughout
    # the omitted tail, whose following exponential ratios decrease.
    assert N >= 2*m and 3*(-start*(2*N+m)).exp() < arb(1)/2
    tail = 2*comb(N+m, m)*(-start*N*(N+m-1)).exp()
    for j, weight in enumerate(coefficients(m, v)):
        e = j*(j+m-1)
        row = rows[j % 2]
        c = weight*(-start*e).exp()
        step = -width*e
        for k in range(ORDER):
            row[k] += c
            c *= step/(k+1)
        # Taylor in (time-start)/width on [0,1], using exp(-t)<=1 for t>=0.
        errors[j % 2] += c.abs_upper()
    for row, err in zip(rows, errors):
        row[0] += arb(0, (err+tail).abs_upper())
    return tuple(map(arb_poly, rows))


def positive(poly):
    # Drop every positive nonconstant term on [0,1].
    return poly[0]+sum(min(arb(0), poly[k].lower()) for k in range(1, len(poly))) > 0


def signs(m, a, b):
    start = as_ball(a/m)
    width = as_ball((b-a)/m)
    v0 = F(1, 3)
    E, G = series(m, v0, start, width)
    H, J = series(m+2, v0, start, width)
    if not positive(J*E**2-H*G**2):
        return False
    steps = 6 if m == 2 else 1
    for i in range(steps):
        v1 = v0+F(1, 15*steps)
        A, B = series(m, v1, start, width)
        C, D = series(m+2, v1, start, width)
        second = D*(A**4+B**4)-2*C*A*B**3
        if not positive(second):
            first = (2*as_ball(v0)*cosine(v1)*E*G*(A*C-B*D)
                     -cosine(v0)*(E**2+G**2)*(B*C-A*D))
            if not positive(first):
                return False
        E, G, v0 = A, B, v1
    assert v0 == F(2, 5)
    return True


def cover(m):
    # Skip analytic initial intervals using only their two endpoints.
    first = F(2) if m >= 24 else F(3, 2) if m >= 12 else F(1) if m >= 6 else F(1, 2)
    if first > F(1, 2):
        assert (-2*(m+1)*(-as_ball(first)).exp()).exp() < arb(1)/160
    stack = [(first, F(5), 0)]
    num = depth = 0
    while stack:
        a, b, level = stack.pop()
        if (b-a)*4 <= a and signs(m, a, b):
            num += 1
            depth = max(depth, level)
            continue
        assert level < 25, (m, a, b)
        c = (a+b)/2
        stack.extend([(a, c, level+1), (c, b, level+1)])
    return num, depth


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions for this certificate")
    ctx.prec = 256
    counts, depths = zip(*(cover(m) for m in range(2, 48)))
    print("Time jets by dimension:", *counts)
    print("Taylor signs verified on", sum(counts), "intervals, maximum depth", max(depths))
