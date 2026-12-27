"""Interior SU(n) heat values from the character sum and two-turn determinant.

Python 3.12, python-flint 0.9.0, mpmath 1.3.0. The character sum encloses
the full series, including its tail, using real and complex balls. The
Gaussian coefficient and finite difference checks are numerical only.
Run python verify/check_radial_values.py from the repository root.
"""
from itertools import combinations_with_replacement
from math import prod

from flint import acb, acb_mat, arb, ctx
from mpmath import mp

from audit_su_central_order import coefficients


def characters(n, t, target):
    """Schur functions for partitions of width < L, last row zero.

    On a shell lambda_1 = L the number of terms is <= (L+1)^(n-2).
    Dimension is <= (L+1)^(n(n-1)/2) by Weyl and bounds the character.
    The Casimir is the squared norm after centering plus the sum of
    pairwise differences. These are >= L^2/2 and >= (n-1)L using
    the first and last entries. The majorant has decreasing ratios.
    """
    power = n*n-2
    for L in range(2, 200):
        bound = (L+1)**power * (-t*(arb(L*L)/2 + (n-1)*L)).exp()
        ratio = (arb(L+2)/(L+1))**power * (-t*(L+n-arb(1)/2)).exp()
        if ratio < 1 and bound/(1-ratio) < target:
            break
    else:
        raise ArithmeticError("spectral tail")
    pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
    denom = prod(j-i for i, j in pairs)
    terms = []
    for segment in combinations_with_replacement(range(L), n-1):
        p = segment[::-1]+(0,)
        diffs = [p[i]-p[j] for i, j in pairs]
        dim, rem = divmod(prod(x+j-i for x, (i, j) in zip(diffs, pairs)), denom)
        assert rem == 0
        q = sum(a*a for a in p) - arb(sum(p)**2)/n + sum(diffs)
        width = n-1
        while width and p[width-1] == 0:
            width -= 1
        terms.append((tuple(p[i]-i for i in range(width)), dim*(-t*q).exp()))
    return L, terms, bound/(1-ratio)


def spectral(n, cut, y, s):
    """Jacobi-Trudi at the actual eigenvalues. Haar probability."""
    center = (1+y)/n
    turns = [s*(y-center), s*(1-center)] + [-s*center]*(n-2)
    return spectral_turns(cut, turns)


def spectral_turns(cut, turns):
    """Evaluate a complete width cutoff at arbitrary traceless turns."""
    L, terms, tail = cut
    n = len(turns)
    h = [acb(1)] + [acb(0)]*(L+n)
    for u in turns:
        z = acb(2*u).exp_pi_i()
        for j in range(1, len(h)):
            h[j] += z*h[j-1]
    total = acb(0)
    for indices, factor in terms:
        jacobi = [[h[r+j] if r+j >= 0 else 0 for j in range(len(indices))]
                  for r in indices]
        if not indices:
            total += factor
            continue
        matrix = acb_mat(jacobi)
        value = matrix.det()
        # A zero pivot can make a determinant enclosure needlessly wide,
        # even with exact roots of unity. Use the constant coefficient of
        # the characteristic polynomial in that case.
        if not value.rad() < arb("1e-80"):
            value = (-1)**len(indices)*matrix.charpoly()[0]
        total += factor*value
    # The finite cutoff includes each dual with the same width.
    assert total.imag.contains(0)
    return total.real + arb(0, tail)


def midpoint(ball):
    return mp.mpf(ball.mid().str(100, radius=False))


def edge(n, T, y):
    m = n-1
    v = coefficients([mp.mpf(0)]*m+[y], T)[0]
    return [a*mp.exp(T*(j+y)**2/n)/mp.sinpi(y)**m for j, a in enumerate(v)]


def radial(n, T, y, s):
    # Taylor rows in coefficients() absorb the factorial in Appendix C.
    d = n-2
    h, z = s-1, s*y
    v = coefficients([mp.mpf(0)]*d+[h, z], T)[0][1]
    denominator = (mp.sinpi(h)*mp.sinpi(z))**d * mp.sinpi(z-h)
    return v * mp.pi**d * mp.exp(T*(s*(1+y))**2/n)/denominator


def check(n, T):
    m = n-1
    y = arb(1)/m-arb(1)/10000
    epsilon = arb(1)/10**12
    radii = [1-2*epsilon, 1-epsilon, arb(1)]
    cut = characters(n, arb.pi()**2/T, arb("1e-65"))
    values = [spectral(n, cut, y, s) for s in radii]
    assert 0 < values[0] < values[1] < values[2], (n, T, values)
    assert all(v.rad() < arb("1e-60") for v in values)
    yy = midpoint(y)
    u, v = [radial(n, T, yy, midpoint(s)) for s in radii[:2]]
    a = edge(n, T, yy)[1]
    err = max(abs(g/a-midpoint(f/values[2])) for g, f in zip((u, v), values))
    assert err < mp.mpf("1e-38"), (n, T, err)
    assert 0 < u < v < a
    step = mp.mpf("1e-19")
    minus, plus = [edge(n, T, yy+h) for h in (-step, step)]
    slopes = [mp.log(b/c)/(2*step) for b, c in zip(plus, minus)]
    drift = (yy-1/mp.mpf(m))*slopes[1]
    assert drift > 0
    rho = mp.exp(-2*mp.sqrt(3*n)*(mp.coth(mp.mpf(T)/2)-1))
    assert max(slopes[(j+1) % n]-slopes[j] for j in range(n)) < 2*T*rho/n
    assert max(slopes)-min(slopes) < 2*T*m*rho/n
    secant = mp.log(v/u)/midpoint(epsilon)
    assert abs(secant/drift-1) < mp.mpf("1e-4"), (secant, drift)
    print(f"n={n} T={T} width<{cut[0]} terms={len(cut[1])}",
          "heat gain", (values[1]-values[0]).str(16),
          "ratio error", mp.nstr(err, 4),
          "slope error (relative)", mp.nstr(abs(secant/drift-1), 4), flush=True)


def example():
    # n=4, D=1/4. The actual turn vector is (-1, 11, -5, -5)/16.
    cut = characters(4, arb(3)/2, arb("1e-65"))
    u, v = [spectral(4, cut, arb(1)/4, arb(a)/1000) for a in (995, 999)]
    assert arb("0.98014190") < u < arb("0.98014191")
    assert arb("0.98014772") < v < arb("0.98014773")
    print("SU(4), t=3/2, s=199/200 and 999/1000", "width", cut[0],
          "terms", len(cut[1]), "tail", cut[2].str(6), "values",
          u.str(18), v.str(18), flush=True)


if __name__ == "__main__":
    mp.dps = 95
    ctx.prec = 1240
    example()
    for degree, time in ((4, 2), (4, 7), (4, 20), (5, 3), (5, 8), (6, 5), (7, 3)):
        check(degree, time)
