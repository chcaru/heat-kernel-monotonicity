"""Tests for price-groups.tex, from the repository root.

Python 3.12, python-flint 0.9.0, mpmath 1.3.0, SymPy 1.14.0.
Exact identities and scalar inequalities use rational arithmetic.
The direct heat evaluations enclose the full series with tails.
"""
from collections import Counter
from math import comb

import sympy as sy
from flint import acb, acb_mat, arb, ctx

from check_radial_values import characters
from check_zero_contraction import minor


def scalar_checks():
    # Polynomial signs over 0 <= x <= c by translation x=c/(1+y).
    y = sy.Symbol("y", nonnegative=True)

    def nonnegative(f):
        p = sy.Poly(sy.fraction(sy.cancel(f))[0], y)
        q = sy.Poly(sy.fraction(sy.cancel(f))[1], y)
        assert all(v >= 0 for v in p.all_coeffs()+q.all_coeffs())

    u = 1/(16*(1+y))  # 1/n^2
    nonnegative(1-5*u-(1+5*u)**2*(1/(1+32*u)+36*u/4000))
    v = 1/(8000*(1+y))
    nonnegative(1+5*v-(1+v)/(1-v)**3)
    v = 1/(4*(1+y))
    nonnegative(1+5*v-(1+4*v)*(1+5*v/2000))
    nonnegative(1-2*v/(1000-v)-sy.Rational(1, 4)-v)
    nonnegative(5*v-2*v/(1000-v)-v)
    i = 2+y
    nonnegative(i**5-(i+1)**3)
    nonnegative(2*(2*i-1)-3*i)  # 1-i/(n-1) >= 1/3 at n >= 2i
    s = 15+y
    nonnegative(-sy.Rational(1, 2)-s+sy.Rational(2, 5)*s*s-32)
    assert arb(3).exp() > 20 and arb(9).exp() > 8000
    assert 72*sy.Rational(1, 4000*8)*(1+sy.Rational(5, 4))**2 < sy.Rational(1, 4)
    # Compare the bounds on the fundamental activities over many ranks.
    for n in range(2, 201):
        tau = 4*arb(n).log()+9
        B = 0
        for i in range(1, n):
            B += min(i, n-i)**2*comb(n, i)**2*(-tau*i*(n-i)/(n-1)).exp()
        assert B < 2*n*n*(-tau).exp()*(1+arb(4)/(n*n))
        if n >= 4:
            t = tau*n/(n*n-1)
            c = [-2*(arb(n)-1-2/arb(n)), -2*(arb(n)+1-2/arb(n)), -2*arb(n)]
            W = 6*(c[0]*t).exp() if n == 4 else sum(
                a*(b*t).exp() for a, b in zip([n*(n-1), n*(n+1), 2*(n*n-1)], c))
            assert W > 4*n*n*(-2*tau).exp()*(1+arb(32)/(n*n))


def plane(n, i, j, s, phase=False):
    """Rational SU(2) rotation or pair of conjugate phases."""
    c, b = (1-s*s)/(1+s*s), 2*s/(1+s*s)
    m = sy.eye(n)
    if phase:
        m[i, i], m[j, j] = c+sy.I*b, c-sy.I*b
    else:
        m[i, i], m[j, j], m[i, j], m[j, i] = c, c, b, -b
    return m


def cases(n):
    u = plane(n, 0, 1, sy.Rational(1, 2), True)
    v = plane(n, 0, 1, sy.Rational(1, 3))
    yield "overlapping", u, v*plane(n, 0, 1, sy.Rational(2, 3), True)
    if n >= 3:
        c = plane(n, 1, 2, sy.Rational(2, 5))
        yield "conjugated", u, c*v*c.T
        yield "near identity", plane(n, 0, 1, sy.Rational(1, 10**6), True), c*v*c.T
    if n >= 4:
        b = plane(n, 2, 3, sy.Rational(2, 3), True)
        yield "disjoint", u, b
        c = plane(n, 1, 2, sy.Rational(1, 10**6))
        yield "near disjoint", u, c*b*c.T


def norm2(a):
    return sy.expand((a.H*a).trace())


def tensor_checks():
    count = 0
    for n in range(2, 7):
        I = sy.eye(n)
        swap = sy.zeros(n*n)
        for i in range(n):
            for j in range(n):
                swap[i*n+j, j*n+i] = 1
        for kind, u, v in cases(n):
            for q in (u, v):
                assert sy.expand(q.det()) == 1 and (q*q.H).expand() == I
            A, B = I-u, I-v
            a, b, h = norm2(A)/2, norm2(B)/2, norm2(A*B)/4
            z = sy.expand((A.H*B).trace())
            if kind == 'disjoint':
                assert not h and a*b > 0
            K = sy.kronecker_product
            for conj in [False, True]:
                f, g = [q.conjugate() if conj else q for q in [A, B]]
                H = K(A, g)+K(B, f)
                W = (sy.eye(n*n)-K(u, I-f))*(sy.eye(n*n)-K(v, I-g))
                R = K(A*B, (I-f)*(I-g))+K(I-A-B, f*g)
                assert (W-H-R).expand().is_zero_matrix
                assert norm2(R) <= 64*n*h
                if conj:
                    assert norm2(H)/4 == sy.expand(2*a*b+sy.re(z*z)/2)
                else:
                    for sign in (1, -1):
                        q = (sy.eye(n*n)+sign*swap)/2
                        assert norm2(H*q)/4 == sy.expand(a*b+z*z.conjugate()/4+sign*2*h)
                count += 1
    return count


def to_ball(q):
    def convert(v):
        return arb(int(v.p))/int(v.q)

    a, b = q.expand().as_real_imag()
    return acb(convert(a), convert(b))


def heat(m, cut):
    n = m.rows
    M = acb_mat([[to_ball(v) for v in row] for row in m.tolist()])
    L, terms, tail = cut
    poly = M.charpoly()
    # h_r from the coefficient of z^r in 1/det(I-zM).
    h = [acb(1)]
    for r in range(1, L+n):
        h.append(-sum(poly[n-i]*h[r-i] for i in range(1, min(r, n)+1)))
    result = acb(0)
    for indices, factor in terms:
        rows = [[h[i+j] if i+j >= 0 else 0 for j in range(len(indices))]
                for i in indices]
        det = acb_mat(rows).det() if rows else acb(1)
        if not (det.real.rad()+det.imag.rad() < arb('1e-105')):
            det = minor(rows)
        result += factor*det
    assert result.imag.contains(0)
    return result.real+arb(0, tail)


def direct_checks(n, asymptotic, count):
    t = arb(14) if asymptotic else (4*arb(n).log()+9)*n/(n*n-1)
    # The smaller tolerance covers the exponentially small difference
    # between the geometric and additive comparisons at late times.
    cut = characters(n, t, arb('1e-92') if asymptotic else arb('1e-55'))
    cache = {}

    def k(q):
        key = sy.ImmutableMatrix(q.expand())
        if key not in cache:
            cache[key] = heat(q, cut)
        return cache[key]

    Z = k(sy.eye(n))
    assert 1 < Z < 1+arb(1)/(1000*n*n)
    for kind, u, v in cases(n):
        if asymptotic and kind != 'disjoint':
            continue
        x, y, p, q = k(u), k(v), k(u*v), k(u*v.H)
        L, D = (p+q)/2-x-y+Z, (p*q).sqrt()-x*y/Z
        assert L > 0 and L > D > L/n**2, (n, kind, t, L, D)
        count[kind] += 1
        if asymptotic:
            lead = 4*arb(n)/(n-1)*(1+(n == 4))*(-2*(1+arb(1)/n)*t).exp()
            ratio = (1-D/L)/lead
            print(n, 't = 14', 'ratio', ratio.str(18))
            assert abs(ratio-1) < arb('1e-6')
    return len(cache), len(cut[1])


if __name__ == "__main__":
    ctx.prec = 640
    scalar_checks()
    print('Activity and quadratic estimates passed in degrees 2 to 200')
    print('Exact tensor cases', tensor_checks())
    for late in [False, True]:
        counts = Counter()
        total = 0
        for n in range(4 if late else 2, 7):
            size, chars = direct_checks(n, late, counts)
            total += size*chars
            print(n, 'heat values', size, 'characters', chars, flush=True)
        print('Total character evaluations', total, 'cases', dict(counts))
