"""Independent checks of the two analytic estimates in Appendix A.

Run with Python 3. The identities and bounds use integers and fractions.
The final comparison of the two full normalizations uses Decimal and
finite sums as a diagnostic only. The manuscript needs no program.
"""
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial, isqrt, prod
import unittest

from su4_certificate import coefficients

T0, P0, q0 = Q(39, 4), Q(108, 5), Q(39, 50)


def lifts(limit):
    # At u=1/3, (3 y + 3 k) has squared length 6(1 + ell).
    bound = (isqrt(6*(limit+1)) + 1) // 3
    for abc in product(range(-bound, bound+1), repeat=3):
        k = (*abc, -1-sum(abc))
        square = sum((1+3*x)**2 for x in abc) + (3*k[3])**2
        if square % 6:
            raise ArithmeticError("nonintegral shell")
        ell = square // 6 - 1
        if ell <= limit:
            yield ell, k


def coefficient(k, D, T):
    # The four entries after removing the last unshifted coordinate.
    # Multiply the six linear factors in h, truncating at degree three.
    x = [D+k[0], D+k[1], D+k[2], k[3]]
    w = [1, 0, -1, 0]
    c = [1, 0, 0, 0]
    for a, b in combinations(range(4), 2):
        c = [v*(x[a]-x[b]) + (c[i-1]*(w[a]-w[b]) if i else 0)
             for i, v in enumerate(c)]
    r = -2*T*(k[0]-k[2])
    return sum(Q(c[3-i]*r**i, factorial(i)) for i in range(4))


def G(D, T):
    return 4*D**2*(D-1)*(T**2-3*T) + 4*D*T + 6*D**3-6*D**2-6*D-2


def label_data(a, b, c):
    """Return (4 Casimir, dimension, normalized derivative).

    Evaluate the Jacobi-Trudi determinant in the four letters
    z,z,z,z^(-3), keeping the whole Laurent polynomial. The entries
    are complete homogeneous symmetric functions.
    """
    shape = (a+b+c, b+c, c)
    # h_m(z,z,z,z^-3) = sum_{i=0}^m binom(i+2,2) z^(4i-3m).
    def h(m):
        return [(4*i-3*m, (i+1)*(i+2)//2) for i in range(m+1)]

    char = defaultdict(int)
    for i, j, k in product(range(3), repeat=3):
        if len({i, j, k}) != 3:
            continue
        sign = 1 if (j-i) % 3 == 1 else -1
        for factors in product(h(shape[0]+i), h(shape[1]+j-1), h(shape[2]+k-2)):
            freq = sum(p[0] for p in factors)
            char[freq] += sign*factors[0][1]*factors[1][1]*factors[2][1]
    if any(v < 0 or (v and abs(k) > 3*shape[0]) for k, v in char.items()):
        raise ArithmeticError("bad weight or multiplicity")
    j = 3*(a*a+c*c) + 4*b*b + 4*b*(a+c) + 2*a*c + 12*(a+c) + 16*b
    slope = sum(v*k*(0, 1, -1)[k % 3] for k,v in char.items())
    return j, sum(char.values()), slope


def diagonal_limit(m, w):
    """Expand all m shortest lifts at D=1/m, differentiating in D as well.

    First multiply each difference by m to keep integer arithmetic.
    After dividing by the Vandermonde in w the degree-d coefficient,
    as a polynomial in T, must be independent of the chosen splitting.
    """
    d, p = m*(m-1)//2, m*(m+1)//2
    if sum(w) or len(set(w)) != m:
        raise ArithmeticError("invalid splitting")
    den = m**p * prod(x-y for x,y in combinations(w,2))
    w = [*w,0]
    # jets[i][j] contains the coefficients of h^i T^j, before j! division.
    jets = [[[0,0] for j in range(i+1)] for i in range(d+1)]
    for k in range(m):
        v = [1]*m + [0]
        v[k] -= m
        a,b = [1]+[0]*d,[0]*(d+1)
        for i,j in combinations(range(m+1),2):
            x,y,dx = v[i]-v[j], m*(w[i]-w[j]), m if j==m else 0
            for r in range(d,-1,-1):
                b[r] = b[r]*x + dx*a[r] + (y*b[r-1] if r else 0)
                a[r] = a[r]*x + (y*a[r-1] if r else 0)
        for i,row in enumerate(jets):
            for j,z in enumerate(row):
                z[0] += a[i-j]*(2*w[k])**j
                z[1] += b[i-j]*(2*w[k])**j
    if any(z != [0,0] for row in jets[:d] for z in row):
        raise ArithmeticError("uncancelled lower degree")
    if any(z != [0,0] for z in jets[d][m:]):
        raise ArithmeticError("unexpected higher T coefficient")
    return [[Q((-1)**m*c,den*factorial(j)) for c in z]
            for j,z in enumerate(jets[d][:m])]


class AnalyticBounds(unittest.TestCase):
    def test_diagonal_limit(self):
        for m in range(3,13):
            linear = [m-1-2*j for j in range(m)]
            squares = [j*j for j in reversed(range(m))]
            skew = [m*x-sum(squares) for x in squares]
            row = diagonal_limit(m, linear)
            self.assertEqual(row, diagonal_limit(m, skew))
            D = Q(1,m)
            lead = Q(2**(m-1),factorial(m-1))*D**(m-1)*(1-D)
            self.assertEqual(row[-1],[lead,lead*((m-1)/D-1/(1-D))])

    def test_small_shells(self):
        groups = defaultdict(list)
        for ell,k in lifts(3):
            groups[ell].append(k)
        self.assertEqual([len(groups[j]) for j in range(4)], [3,1,3,3])
        # Polynomial in D,T of degree at most 3 in each. Agreement at a
        # 4 by 4 grid therefore proves each identity over the rationals.
        for D,T in product(range(4), repeat=2):
            for ell,target in enumerate([G(D,T), 2*(1+D)**3, -G(2-D,T)]):
                self.assertEqual(sum(coefficient(k,D,T) for k in groups[ell]),target)
        # Test all coefficients of the value and u derivative at D=1/3.
        for T in range(4):
            for ell in range(3):
                def total(u):
                    return sum(coefficient(k,4*u-1,T) for k in groups[ell])
                u = Q(1,3)
                # Central difference exact through degree three.
                der = (8*(total(u+1)-total(u-1)) - total(u+2)+total(u-2))/12
                values = [-Q(4,27)*(2*T*T-15*T+30), Q(128,27),
                          -Q(4,27)*(50*T*T-105*T-6)]
                derivs = [-Q(16,3)*(T*T-6*T+6), Q(128,3),
                          Q(16,3)*(15*T*T-42*T+18)]
                self.assertEqual((total(u),der),(values[ell],derivs[ell]))

    def test_rational_bounds(self):
        # 3.14 < pi < 22/7 and 1.73 < sqrt(3) < 1.74.
        self.assertTrue(Q(173,100)**2 < 3 < Q(174,100)**2)
        self.assertGreater(4*Q(314,100)*Q(173,100), P0)
        self.assertLess(4*Q(22,7)*Q(174,100), 22)
        self.assertGreater(Q(314,100)**2, T0)
        def exp_lower(x, n):
            return sum(Q(x**i, factorial(i)) for i in range(n+1))
        self.assertGreater(exp_lower(Q(13,2),10),600)
        self.assertGreater(exp_lower(Q(1,4),3)*q0,1)
        self.assertLess(exp_lower(3,4)+2*Q(3**5,120),21)
        # Lower bound for the nearest shell is increasing above T0.
        self.assertGreater(2*(2*P0-36)*T0+216-15*P0,0)
        self.assertGreater(Q(4,27)*((2*P0-36)*T0**2+(216-15*P0)*T0+30*P0-216),9)
        #  T^p exp(-2 ell T/3) decreases for T>=T0, p<=4, ell>=1.
        self.assertLess(Q(50*10,600),1)
        self.assertLess(Q(60*10**3,600**2),1)
        self.assertLess(Q(3*210*10**4,600**3)*Q(8,3)**5,4)
        self.assertLess(Q(6,5)**7/600,Q(1,100))
        self.assertLess(Q(27*210*10**4,600**4)*Q(10,3)**7*Q(100,99),3)

    def test_large_time(self):
        q = q0
        R = {(1,0,0):(15,4,3), (0,1,0):(20,6,-12),
             (1,0,1):(32,15,24), (2,0,0):(36,10,-18),
             (1,1,0):(39,20,-6), (0,2,0):(48,20,48)}
        for (a,b,c),target in R.items():
            self.assertEqual(label_data(a,b,c),target)
            self.assertEqual(label_data(c,b,a),target)
        self.assertGreater(24-72*q**5,3)
        self.assertLess(q**4+Q(2,3)*q**7,1)
        base = defaultdict(int)
        for a,b,c in product(range(4), repeat=3):
            if a+b+c == 3:
                j,d,_ = label_data(a,b,c)
                base[j-15] += d*d
        self.assertEqual(dict(base), {40:2592,45:4096,48:800,49:4050,56:7200,69:2500})
        self.assertLess(9*sum(v*q**k for k,v in base.items()),2)
        self.assertLess(Q(4,3)*(32*q**21+36*q**32), Q(1,4))

    def test_matching_normalizations(self):
        # Independent normalization check close to the split t=1. These
        # truncated series are diagnostics. No theorem uses this tolerance.
        b = coefficients()
        with localcontext() as context:
            context.prec = 78
            pi = Decimal("3.141592653589793238462643383279502884197169399375105820974944592307816406286")
            rt = Decimal(3).sqrt()
            def dec(q):
                return Decimal(q.numerator)/Decimal(q.denominator)

            # Precompute the coefficients of h^0 through h^3 in the
            # Vandermonde and its u derivative before the exponential.
            data = []
            for ell,k in lifts(16):
                y = [Q(1,3)+i for i in k[:3]] + [Q(k[3])]
                du,dh = (1,1,1,-3), (1,0,-1,0)
                c,d = [Q(1),0,0,0], [0]*4
                for i,j in combinations(range(4),2):
                    x,w,v = y[i]-y[j], dh[i]-dh[j], du[i]-du[j]
                    d = [x*d[p]+v*c[p]+(w*d[p-1] if p else 0) for p in range(4)]
                    c = [x*c[p]+(w*c[p-1] if p else 0) for p in range(4)]
                data.append((ell,k[0]-k[2],sum(2*a*b for a,b in zip(y,du)),
                             list(map(dec,c)), list(map(dec,d))))
            for t in map(Decimal, ("0.5", "0.9", "1", "1.1")):
                T = pi*pi/t
                q = (-t/4).exp()
                spectral = -pi*rt*sum(c*q**j for j,c in enumerate(b) if c)
                total = 0
                for ell,delta,der,c,d in data:
                    z = -2*T*delta
                    powers = [z*z*z/6,z*z/2,z,Decimal(1)]
                    v = sum((y-(T*dec(der)+4*pi*rt)*x)*p for x,y,p in zip(c,d,powers))
                    total += (-2*(1+ell)*T/3).exp()*v
                const = (pi/t)**7*(pi/t).sqrt()*(5*t).exp()/384
                wrapped = -const*total/(2*pi**3*(rt/2)**3)
                rel = abs(wrapped/spectral-1)
                print(f"t={t}, spectral derivative {spectral:.12E}, relative difference {rel:.2E}")
                self.assertLess(rel, Decimal("1e-24"))


if __name__ == "__main__":
    unittest.main()
