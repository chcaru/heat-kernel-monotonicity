"""Checks for the alternative SU(4) certificate with rational arithmetic.

The spectrum is recomputed with a confluent determinant instead of branching.
The small-time Taylor coefficient is computed as a polynomial with rational
coefficients. Run directly or with 'python -m unittest discover -s verify -p
check_certificate.py'.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, prod
import unittest

from su4_certificate import coefficients, transform


def vandermonde(lam):
    return prod(a - b for a, b in combinations(lam, 2))


def confluent_coefficients():
    """Expand the last row of the alternant at (z,z,z,w).

    With s=w/z the character is z^|lambda| H(s)/(1-s)^3. The coefficient
    of s^l_i in H is the signed Vandermonde of the other exponents / 2.
    Use Dynkin labels and the inverse Cartan matrix for the Casimir.
    """
    result = [0] * 2001
    for a, b, c in product(range(29), repeat=3):
        j = (3*a*a + 4*b*b + 3*c*c + 4*a*b + 2*a*c + 4*b*c
             + 12*a + 16*b + 12*c)
        if j > 2000:
            continue
        l = (a+b+c+3, b+c+2, c+1, 0)
        dim = vandermonde(l) // 12
        h = {v: (-1)**(i+1) * (vandermonde(l[:i] + l[i+1:]) // 2)
             for i, v in enumerate(l)}
        total = 0
        for r in range(l[0] - 2):
            mult = sum(t * comb(r-k+2, 2) for k, t in h.items() if k <= r)
            total += mult
            freq = a + 2*b + 3*c - 4*r
            result[j] += dim * mult * freq * (0, 1, -1)[freq % 3]
        if total != dim:
            raise ArithmeticError("confluent dimension mismatch")
    return result


def shortest_terms():
    """Compute [h^3] and its u derivative at u=1/3, after removing e^(-2T/3).

    Each factor of the Vandermonde is linear in h and u-1/3. Store powers of
    h, u-1/3 and T. Only the constant and linear terms in u-1/3 are needed.
    """
    value, derivative = [Q(0)] * 4, [Q(0)] * 4
    for j in range(3):
        y = [Q(1, 3), Q(1, 3), Q(1, 3), Q(0)]
        y[j] -= 1
        du, dh = (1, 1, 1, -3), (1, 0, -1, 0)
        poly = {(0, 0): Q(1)}
        for r, s in combinations(range(4), 2):
            new = {}
            for (i, k), coef in poly.items():
                for p, q, d in [(0, 0, y), (0, 1, du), (1, 0, dh)]:
                    if i+p <= 3 and k+q <= 1:
                        key = (i+p, k+q)
                        new[key] = new.get(key, 0) + coef * (d[r] - d[s])
            poly = new
        # E'(1/3)=0 for each shortest term. The common e^(-2Th^2)
        # does not affect the first nonzero coefficient of the sum.
        for i in range(4):
            factor = Q((2 * dh[j])**i, factorial(i))
            value[i] += factor * poly.get((3-i, 0), 0)
            derivative[i] += factor * poly.get((3-i, 1), 0)
    return value, derivative


class CheckCertificate(unittest.TestCase):
    def test_spectrum(self):
        self.assertEqual(coefficients(), confluent_coefficients())

    def test_polynomial(self):
        b = coefficients()
        a = transform(b)
        self.assertGreater(min(a), 0)
        # Direct binomial expansion at every coefficient with smaller,
        # unscaled intermediates, using sum_i t_i (k)_i / (N)_i.
        n = len(a) - 1
        t = [v * 10**8 * 20**i * 21**(n-i) for i, v in enumerate(b[15:])]
        t[0] -= 21**n
        for k in range(n + 1):
            weight = comb(n, k)
            total = 0
            for i in range(k+1):
                total += t[i] * weight
                if i < k:
                    weight = weight * (k-i) // (n-i)
            self.assertEqual(total, a[k])

    def test_shortest_terms(self):
        v, d = shortest_terms()
        self.assertEqual(v, [Q(-4*i, 27) for i in (30, -15, 2, 0)])
        self.assertEqual(d, [Q(4*i, 27) for i in (-216, 216, -36, 0)])


if __name__ == "__main__":
    unittest.main()
