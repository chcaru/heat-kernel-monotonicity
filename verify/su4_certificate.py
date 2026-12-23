"""Alternative integer certificate for the SU(4) sign at t >= 1/5.

No imports from the exploratory scan, no numerical exponentials, no grid.
See results/checks-2026-12-23.md for the tail and polynomial transform.
The paper proves the sign independently. The indices x,y,z are shifted
highest weights.
"""

from itertools import combinations, product
from math import isqrt


def coefficients(cutoff=2000):
    """Coefficients of -2/sqrt(3) times the angle derivative at 2*pi/3.

    Index j is four times the Casimir. The derivative here is with respect
    to the angle in radians, i.e. 1/(2*pi) times the paper's F'(1/3).
    """
    b = [0] * (cutoff + 1)
    for z, y, x in combinations(range(1, isqrt((cutoff + 20) // 2) + 1), 3):
        j = 4 * (x*x + y*y + z*z) - (x + y + z)**2 - 20
        if j > cutoff:
            continue
        dim4, rem = divmod(x*y*z * (x-y)*(x-z)*(y-z), 12)
        if rem or j < 0:
            raise ArithmeticError("invalid highest weight")
        dimension = 0
        # Shifted interlacing triple for the restriction to U(3) x U(1).
        for r, s, h in product(range(y, x), range(z, y), range(z)):
            dim3, rem = divmod((r-s)*(r-h)*(s-h), 2)
            if rem:
                raise ArithmeticError("invalid interlacing weight")
            dimension += dim3
            k = 4 * (r + s + h - 3) - 3 * (x + y + z - 6)
            b[j] += dim4 * dim3 * k * (0, 1, -1)[k % 3]
        if dimension != dim4:
            raise ArithmeticError("branching dimensions do not sum correctly")
    return b


def transform(b):
    """21^N (1+X)^N [10^8 P(20 X/(21 (1+X))) - 1]."""
    if any(b[:15]) or b[15] != 24:
        raise ArithmeticError("unexpected first Casimir contribution")
    n = len(b) - 16
    a = [10**8 * v * 20**i * 21**(n-i) for i, v in enumerate(b[15:])]
    a[0] -= 21**n
    # At step j, multiply the prefix polynomial of degree j by 1+X
    # and add the next, still untouched, monomial of degree j+1.
    for j in range(n):
        for i in range(j, -1, -1):
            a[i+1] += a[i]
    return a


def main():
    b = coefficients()
    a = transform(b)
    if len(a) != 1986 or min(a) <= 0:
        raise ArithmeticError("coefficient test failed")
    # Ratio <= 24/25, then sum at most 25 times the initial bound.
    if 20 * 2002**8 * 25 >= 21 * 2001**8 * 24:
        raise ArithmeticError("tail ratio test failed")
    if 225 * 2001**8 * 20**1986 * 10**8 >= 21**1986:
        raise ArithmeticError("tail too large")
    print("First nonzero (j, b_j):", [(j, v) for j, v in enumerate(b[:40]) if v])
    print("Strictly positive transformed coefficients:", len(a))
    print("Tail after j = 2000 is less than 1/10^8 for 0 <= q <= 20/21.")


if __name__ == "__main__":
    main()
