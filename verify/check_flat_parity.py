"""Cartesian check for E6, E7, E8 and their duals in flat-surfaces.tex.

No root or frequency enumeration. Convolve one-variable polynomials, retaining
the parity, degree, phase and first moment. The first n-1 coordinates are
free, the remaining h=9-n coordinates are (-b,...,-b,b). The ambient E8 is
the union of the integral and half-integral vectors of even sum. Restrict
to this subspace for the roots and project onto it for the weights.
Indeed the first n simple roots are part of an E8 basis. Any integral
functional on them extends to E8, which is self-dual.
The fundamental weights are solved for directly in these coordinates.

Python 3.10+, standard library. check_flat_roots.py supplies the printed
bounds and a separate direct enumeration. The two checks use different
lattice descriptions.
"""
from collections import Counter
from fractions import Fraction as F

import check_flat_duals as star
from check_flat_roots import COUNTS, DATA, DUAL, IMAGE, LOSSES, sinebounds


def axes(n, labels):
    # alpha_1=(1,-1,-1,-1,-1,-1,-1,1)/2, alpha_2=e1+e2,
    # alpha_i=e_(i-1)-e_(i-2) for 3 <= i <= n.
    x = [(labels[1]-labels[2])/2, (labels[1]+labels[2])/2]
    for a in labels[3:]:
        x.append(x[-1]+a)
    return x + [(2*labels[0]-x[0]+sum(x[1:]))/(9-n)]


def series(n, q, d, dual, weights=False):
    h = 9-n
    qd = sum(a*b for a, b in zip(q, d)) + (h-1)*q[-1]*d[-1]
    result = Counter()
    vectors = 0
    for shift in (F(0), F(1, 2)):
        # A key consists of squared length, phase modulo one, and parity.
        # Coefficients give the count and the sum of the linear factors.
        poly = {(0, 0, 0): (1, 0)}
        for i, (x, y) in enumerate(zip(q, d)):
            terms = []
            m = 1 if i < n-1 else h
            # Total length < sqrt(11), since 1+sqrt(5) < sqrt(11).
            # Thus |h*z_i| < sqrt(11*h) in the projected coordinate.
            assert abs(x) < 1
            for j in range(-8, 9):
                if dual != weights:
                    z = (j+(2-m)*shift)/m
                    parity = j % 2
                else:
                    z = j+shift
                    parity = ((2-m)*j+(1-m)*int(2*shift)) % 2
                power = m*(z if dual else z-x)**2
                phase = (m*z*x) % 1 if dual else 0
                if power < (11 if dual else 5):
                    terms.append(((power, phase, parity), m*z*y))
            tmp = {}
            for (r, a, b), (c, w) in poly.items():
                for (s, f, p), velocity in terms:
                    if r+s >= (11 if dual else 5):
                        continue
                    key = (r+s, (a+f) % 1, b ^ p)
                    count, total = tmp.get(key, (0, 0))
                    tmp[key] = count+c, total+w+c*velocity
            poly = tmp
        for (r, a, b), (count, total) in poly.items():
            # In the restriction, the eight subtracted shifts total
            # either 0 or 4 and do not affect parity.
            if not b:
                result[(r, a)] += total if dual else total-count*qd
                vectors += count
    assert vectors == (star.COUNTS if weights else COUNTS)[n][int(dual)]
    return result


def check(n):
    i, j, h, step, sign, _ = DATA[n]
    left, right = {6: (1, 2), 7: (2, 2), 8: (2, 3)}[n]

    def pair(a, b):
        labels = [F(0)]*n
        labels[i-1], labels[j-1] = F(a)/left, F(b)/right
        return axes(n, labels)

    q, d = pair(1-h, h), pair(-1, 1)
    r = sum(v*v for v in q)+(8-n)*q[-1]**2
    assert sum(x*y for x, y in zip(q, d)) + (8-n)*q[-1]*d[-1] == 0
    entries = series(n, q, d, False)
    assert {x: sign*y for (x, _), y in entries.items() if y} == {
        r+(j+1)*step: y for j, y in enumerate(IMAGE[n]) if y}

    first, spacing, limit, base = DUAL[n]
    fourier = series(n, q, d, True)
    bins = Counter()
    for (power, angle), y in fourier.items():
        if not y or 2*angle in (0, 1):
            continue
        if angle > F(1, 2):
            angle, y = 1-angle, -y
        k = (power-first)/spacing
        assert k.denominator == 1 and k >= 0
        bins[(int(k), sinebounds(n)[angle])] -= sign*y
    lower = Counter()
    for (k, endpoints), value in bins.items():
        lower[k] += value*endpoints[int(value < 0)]
    assert lower[0] > base
    for k, y in lower.items():
        assert y >= -LOSSES[n].get(k, 0)
    assert lower[0] + sum(min(0, y)*limit**k for k, y in lower.items()) > F(1, 10)
    print(f"E{n}: parity products match image polynomial, counts and dual bounds")


def check_dual(n):
    q = axes(n, star.POINT[n])
    start = sum(v*v for v in q)+(8-n)*q[-1]**2
    entries = series(n, q, q, False, True)
    assert {x: y for (x, _), y in entries.items() if y} == {
        start+F(j, n-3): y for j, y in enumerate(star.IMAGE[n]) if y}
    freq = series(n, q, q, True, True)
    lower = Counter()
    for (power, phase), value in freq.items():
        if not value or 2*phase in (0, 1):
            continue
        if phase < F(1, 2):
            value = -value
        else:
            phase = 1-phase
        k = power/2-1
        assert k.denominator == 1 and 0 <= k <= 4
        lower[int(k)] += value*sinebounds(n+1)[phase][int(value < 0)]
    assert all(lower[k] >= a for k, a in enumerate(star.DUAL[n]))
    print(f"E{n}*: parity products match image polynomial, counts and dual bounds")


if __name__ == "__main__":
    for rank in (6, 7, 8):
        check(rank)
    for rank in (6, 7):
        check_dual(rank)
