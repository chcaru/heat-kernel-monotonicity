"""An independent enclosure of mixed log slopes from SU(n) characters.

Run with Python 3.12 and python-flint 0.9.0. Integer sums over highest
weights are exact. Evaluation uses balls, including bounds on every
omitted term and both of its differentiated series. No zero tracking,
theta determinant, numerical differentiation, or contour data enter.
"""
from collections import defaultdict
from itertools import combinations_with_replacement
from math import comb, factorial, prod

from flint import acb, arb, ctx


def cutoff(n, T, target):
    """Common error for K, d_D K, d_T K and d_T d_D K.

    Put L=lambda_1, lambda_n=0, and denote the Casimir by C. The sum
    P of pair differences is >= (n-1)L, C >= P + L^2/2, C <= nL(L+n).
    As in su-feet Section 7, dim^2 <= exp(2 log(n) P/(n-1)).
    A Schur derivative has modulus <= 2 pi n L dim. There are at most
    (L+1)^(n-2) highest weights in this shell. The consecutive ratios
    of our majorant decrease. This check uses times with t(n-1)>2 log n.
    """
    t = arb.pi()**2/T
    a = t*(n-1)-2*arb(n).log()
    assert a > 0

    def bound(L):
        return ((L+1)**(n-2)*(1+2*arb.pi()*n*L)*(1+t/T*n*L*(L+n))
                * (-a*L-t*L**2/2).exp())

    for L in range(2, 200):
        b = bound(L)
        ratio = bound(L+1)/b
        if ratio < 1 and b/(1-ratio) < target:
            return L, b/(1-ratio)
    raise ArithmeticError("Insufficient spectral cutoff")


def spectrum(n, L):
    """Confluent Weyl numerator at a single distinct eigenvalue.

    Let a_i = lambda_i + n-1-i. At eigenvalues (u,...,u,u z) the character
    is u^|lambda|/(z-1)^(n-1) times sum_i (-1)^i z^a_i times the dimension
    for the n-1 remaining exponents. This is expansion of the alternant
    along the last variable. Group the coefficients of dim*character by
    the integer n*C and frequency |lambda|-n*a_i before evaluating.
    """
    indices = range(n)
    pairs = [(i, j) for i in indices for j in range(i+1, n)]
    normal = prod(j-i for i, j in pairs)
    coeff = defaultdict(int)
    for row in combinations_with_replacement(range(L), n-1):
        lam = row[::-1]+(0,)
        mass = sum(lam)
        a = [v+n-1-i for i, v in enumerate(lam)]
        dim, rem = divmod(prod(a[i]-a[j] for i, j in pairs), normal)
        assert rem == 0
        energy = n*(sum(v*v for v in lam)+sum(lam[i]-lam[j] for i, j in pairs))-mass**2
        for i in indices:
            d, rem = divmod(dim*factorial(n-1), prod(a[i]-a[k] for k in indices if i != k))
            assert rem == 0
            coeff[energy, mass-n*a[i]] += dim*d
    return coeff


def levels(n, T, coeff):
    """Return the trigonometric polynomial coefficients and T derivatives."""
    t = arb.pi()**2/T
    scale = -t/n
    energies = {e: (scale*e).exp() for e, _ in coeff}
    f = defaultdict(arb)
    ft = defaultdict(arb)
    for (energy, freq), weight in coeff.items():
        if weight:
            base = weight*energies[energy]
            f[freq] += base
            ft[freq] += base*energy*(-scale/T)
    return f, ft


def evaluate(n, j, y, polynomials, tail):
    z = acb(-2*y).exp_pi_i()
    w = acb(2*(j+y)/n).exp_pi_i()
    scale = (z-1)**(n-1)
    angle = acb(0, 2*arb.pi())
    dlog = -(n-1)*angle*z/(z-1)
    values = []
    for poly in polynomials:
        s, ds = acb(0), acb(0)
        for freq, weight in poly.items():
            term = weight*w**freq
            s += term
            ds += term*freq
        for v in (s/scale, (ds*(angle/n)-s*dlog)/scale):
            # The cutoff is invariant under duality.
            assert v.imag.contains(0)
            values.append(v.real + arb(0, tail))
    F, D, U, V = values
    assert F > 0
    return D/F, (V-D*U/F)/F


def check(n, time):
    T = arb(time)
    L, tail = cutoff(n, T, arb("1e-21"))
    coeff = spectrum(n, L)
    polys = levels(n, T, coeff)
    m = n-1
    slopes = []
    values = {}
    for j in range(1, m):
        p = arb(j)/m
        D, M = evaluate(n, j, p, polys, tail)
        expected = 2*j-m
        assert D.rad() < arb("1e-14") and M.rad() < arb("1e-14")
        if (n, time, j) == (6, 12, 2):
            assert comb(L+n-2, n-1) == 6188 and tail < arb("2e-24")
            assert arb("-0.03782095") < M < arb("-0.03782094")
        if expected:
            assert D*expected > 0 and M*expected > 0
        else:
            assert D.contains(0) and M.contains(0)
        if expected < 0:
            slopes.append(M.str(10, radius=False))
            y = p/2
            D1, M1 = evaluate(n, j, y, polys, tail)
            assert D1+2*T*(m*y-j)/n < 0 and M1+2*(m*y-j)/n < 0
        if expected > 0:
            a, b = values[m-j]
            assert (D+a).contains(0) and (M+b).contains(0)
        values[j] = D, M
    print("n", n, "T", time, "characters", comb(L+n-2, n-1), "tail", tail.str(3),
          "mixed at left feet", *slopes, flush=True)


if __name__ == "__main__":
    ctx.prec = 250
    for n, T in ((4, 2), (4, 10), (5, 7), (6, 4), (6, 12), (7, 11),
                 (8, 9), (9, 10), (10, 7), (11, 8), (12, 9)):
        check(n, T)
