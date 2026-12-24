"""Exact finite examples for Strict minors of doubly infinite Hurwitz matrices.

Run from the repository root with Python 3.12 and python-flint 0.9.0.
A recurrence evaluates all requested coefficients of a rational bilateral
series exactly. No truncation of an infinite convolution is involved.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb, lcm

from flint import fmpz_mat


S, T = Q(1, 3), Q(1, 5)


@cache
def base(d, e, k):
    """Coefficient of z^k in (1-S*z)^(-d) (1-T/z)^(-e) for T < |z| < 1/S."""
    if d == e == 0:
        return Q(int(k == 0))
    if e == 0:
        return Q(0) if k < 0 else comb(d+k-1, k) * S**k
    if d == 0:
        return Q(0) if k > 0 else comb(e-k-1, -k) * T**(-k)
    return (base(d-1, e, k)+base(d, e-1, k)-base(d-1, e-1, k))/(1-S*T)


def polynomial(n, odd):
    # Poles of B/A at -2,-4,... and zeros at -1,-3,...
    a = [1]
    for j in range(1, n+1):
        a = [(2*j-odd)*v+w for v, w in zip(a+[0], [0]+a)]
    return tuple(a)


def integer_matrix(rows):
    # A positive scaling of each row preserves all signs.
    def integers(row):
        u = list(row)
        scale = lcm(*(x.denominator for x in u))
        return [int(x*scale) for x in u]
    return fmpz_mat([integers(row) for row in rows])


def check(d, e, r, s, origin=False, u=0, v=0, shift=0):
    assert d >= 0 and e >= 0 and r <= s <= r+1
    a, b = polynomial(r, 0), polynomial(s, 1)
    if origin:
        # Replace A,B by B,zA. The quotient becomes z/(B/A).
        a, b = b, (0,)+a
    limit = min(d, e, r+s+1)

    @cache
    def common(k):
        return sum(comb(u, i)*comb(v, j)*base(d, e, k-i+j-shift)
                   for i in range(u+1) for j in range(v+1))

    @cache
    def coeff(i, j):
        h, t = divmod(i, 2)
        return sum(v*common(j-h-k) for k, v in enumerate((a, b)[t]))

    def det(rows, cols):
        return integer_matrix([[coeff(i, j) for j in cols] for i in rows]).det()

    def independent(rows):
        lo = min(i//2 for i in rows)
        hi = max(i//2 for i in rows)+max(len(a), len(b))

        def poly(i, j):
            h, t = divmod(i, 2)
            p = (a, b)[t]
            return p[j-h] if 0 <= j-h < len(p) else 0

        return fmpz_mat([[poly(i, j) for j in range(lo, hi+1)] for i in rows]).rank() == len(rows)

    rowset, colset = range(-4, 5), range(-4, 4)
    small = integer_matrix([[coeff(i, j) for j in colset] for i in rowset])
    tested = zeros = 0
    for k in range(1, len(colset)+1):
        blocks = list(combinations(range(len(colset)), k))
        for rows in combinations(range(len(rowset)), k):
            indices = [rowset[i] for i in rows]
            row_rank = independent(indices)
            lo = [i//2+int(origin and i % 2) for i in indices]
            hi = [i//2+len((a, b)[i % 2])-1 for i in indices]
            capacity = all(lo[i]+j-i <= hi[j] for j in range(k) for i in range(j+1))
            assert capacity == row_rank
            for cols in blocks:
                value = fmpz_mat([[small[i, j] for j in cols] for i in rows]).det()
                actual = [colset[j] for j in cols]
                predicted = (capacity and
                             all(actual[i] <= hi[i+d]+shift+u-d for i in range(k-d)) and
                             all(actual[i] >= lo[i-e]+shift-v+e for i in range(e, k)))
                assert value >= 0
                assert predicted == (value > 0), (indices, actual, lo, hi, value)
                if k <= limit:
                    assert value > 0
                if k <= min(d, e):
                    assert (value > 0) == row_rank
                if not row_rank:
                    assert value == 0
                zeros += int(value == 0)
                tested += 1

    # Exhibit a zero at each predicted obstruction, including when
    # that obstruction is outside the small window of the matrix.
    for order, start in ((d, 2*d+len(a)+u+shift+2), (e, -2*e-v+shift-4)):
        assert det(range(0, 2*(order+1), 2), range(start, start+order+1)) == 0
    relation = sorted([2*i for i, x in enumerate(b) if x]+
                      [2*i+1 for i, x in enumerate(a) if x])
    assert not independent(relation)
    assert det(relation, range(-r-1, s+1)) == 0
    assert tested == comb(len(rowset)+len(colset), len(rowset))-1
    print((d, e, r, s, origin, u, v, shift), "strict through", limit, "minors", tested, "zeros", zeros)
    return tested


if __name__ == "__main__":
    cases = [(0, 3, 1, 2), (4, 0, 1, 1), (3, 4, 0, 0),
             (4, 4, 0, 1), (5, 6, 1, 1), (6, 5, 1, 2),
             (5, 4, 2, 2), (3, 6, 2, 3), (7, 6, 2, 2),
             (7, 7, 2, 3), (8, 8, 3, 3), (9, 8, 3, 4)]
    cases += [(1, 2, 1, 1, True, 1, 2, 0), (3, 1, 1, 2, True, 0, 1, -1),
              (0, 0, 0, 0, True, 1, 1, 0), (0, 0, 2, 3, True, 0, 0, -1),
              (1, 3, 1, 2, False, 2, 0, 1), (3, 2, 0, 1, True, 2, 1, -2),
              (0, 1, 1, 1, False, 1, 1, 3), (2, 1, 0, 0, False, 0, 2, 1)]
    total = sum(check(*args) for args in cases)
    print(total, "window minors,", 3*len(cases), "specified zero minors")
