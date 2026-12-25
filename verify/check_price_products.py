"""Independent ball checks for price-products.tex.

Use spherical harmonics for actual heat values and for Fourier restrictions,
then directly test the reduction and four-point gaps on antipodal quotients.
Requires python-flint. No sampling of Brownian paths.
"""
from itertools import product
from math import comb, prod

from flint import arb, ctx

ctx.prec = 640
ZERO = arb(0)
ONE = arb(1)
TOL = arb("1e-60")


def sphere(d, t):
    """Probability-volume spectral weights with a uniform absolute tail.

    Each normalized spherical polynomial has absolute value <= 1 at
    real arguments in [-1,1], by the projection addition formula.
    """
    assert d >= 2 and t > 0
    coeff = []
    for l in range(300):
        h = comb(l+d, d) - (comb(l+d-2, d) if l >= 2 else 0)
        v = h * (-t*l*(l+d-1)).exp()
        ratio = (arb(2*l+d+1)/(2*l+d-1) * (arb(l+d-1)/(l+1))
                 * (-t*(2*l+d)).exp())
        if l >= 20 and ratio < 1 and v/(1-ratio) < arb("1e-125"):
            return coeff, v/(1-ratio)
        coeff.append(v)
    raise ArithmeticError("spherical tail")


def evaluate(d, cut, x):
    coeff, tail = cut
    a, b = ONE, x
    val = coeff[0]+b*coeff[1]
    for l in range(1, len(coeff)-1):
        a, b = b, ((2*l+d-1)*x*b-l*a)/(l+d-1)
        val += b*coeff[l+1]
    val += arb(0, tail)
    assert val > 0
    return val


def clock_checks():
    # e^(tau*k^2) times the kth circle coefficient is the Laplace
    # transform of the excess clock evaluated at k^2. Test the signs
    # of its divided differences on several sets of nodes.
    total = 0
    for d, t in product([2, 3, 4, 7, 12], [ONE/8, ONE/2, ONE, 2*ONE]):
        weights, tail = sphere(d, t)
        a = arb(d-1)/2
        h = [ONE]
        norm = [ONE]
        for l in range(1, len(weights)):
            h.append(h[-1]*(a+l-1)/l)
            norm.append(norm[-1]*(2*a+l-1)/l)
        coeff = [ZERO]*len(weights)
        for l, w in enumerate(weights):
            for j in range(l//2+1):
                coeff[l-2*j] += w*h[j]*h[l-j]/norm[l]
        cut = (weights, tail)
        for angle in (ONE/8, ONE/3, ONE*3/4):
            via_fourier = coeff[0]+2*sum(c*(k*angle).cos_pi()
                                         for k, c in enumerate(coeff) if k)
            x = via_fourier+arb(0, tail)-evaluate(d, cut, angle.cos_pi())
            assert x.contains(0) and abs(x) < TOL
        # Relative enclosures for k up to 8 require the *first omitted*
        # degree to exceed k even when the raw coefficient is very small.
        vals = [(coeff[k]+arb(0, tail))*(t*k*k).exp() for k in range(9)]
        for idx in [(0, 1, 2, 3, 4, 5, 6, 7, 8), (0, 2, 4, 7), (1, 3, 6, 8)]:
            row = [vals[k] for k in idx]
            for j in range(1, len(idx)):
                row = [(row[i]-row[i+1])/(idx[i+j]**2-idx[i]**2)
                       for i in range(len(row)-1)]
                assert all(x > 0 for x in row)
                total += len(row)
    print("60 great-circle Fourier comparisons and", total,
          "clock divided differences.")


def alignment():
    tests = 0
    for d, t in product((2, 3, 6), (ONE/6, ONE/2, ONE)):
        cut = sphere(d, t)

        def both(c):
            return [evaluate(d, cut, c), evaluate(d, cut, -c)]

        def mixed(pair, a):
            return (a*pair[0]+(1-a)*pair[1]).log()

        for u, v, w in [(3, -4, 2), (4, 2, -1), (-6, -5, 0), (1, 7, 7),
                        (0, -2, 3), (0, 0, -5)]:
            p, q = arb(u)/8, arb(v)/8
            z = w*((1-p*p)*(1-q*q)).sqrt()/8
            defect = (1-p*p)*(1-q*q)-z*z
            assert defect > 0
            c = p*q
            s = 1+c*c-z*z
            P = ((s+(s*s-4*c*c).sqrt())/2).sqrt()
            Q = c/P
            assert ((1-P*P)*(1-Q*Q)-z*z).contains(0)
            ap, aq, bp, bq = map(both, (p, q, P, Q))
            for a, b in product([ZERO, ONE/7, ONE/2, 6*ONE/7, ONE], repeat=2):
                lhs = mixed(ap, a)+mixed(aq, b)
                vals = [mixed(f, a)+mixed(g, b)
                        for f, g in [(bp, bq), (bq, bp), (bp[::-1], bq[::-1]),
                                     (bq[::-1], bp[::-1])]]
                assert any(x > lhs+defect*arb("1e-9") for x in vals)
                tests += 1
    print(tests, "great-circle maximizations.")


def subgroups(n):
    groups = {frozenset([0])}
    for i in range(1, 2**n):
        groups |= {g | frozenset(a ^ i for a in g) for g in groups}
    return groups


def signs(d, t, angle1, angle2, cosine):
    p = angle1.cos_pi()
    q = angle2.cos_pi()
    z = cosine * angle1.sin_pi()*angle2.sin_pi()
    cut = sphere(d, t)
    return [[evaluate(d, cut, s*c) for s in (1, -1)]
            for c in (ONE, p, q, p*q+z, p*q-z)]


def flat(t, x, y, tilted):
    # Angles in units of pi. The tilted inverse metric has eigenvalues
    # (5 +/- sqrt(5))/2, so in both cases the smallest is at least one.
    points = [(ZERO, ZERO), x, y, tuple(a+b for a, b in zip(x, y)),
              tuple(a-b for a, b in zip(x, y))]
    radius = 40
    n = radius+1
    tail = 8*n*(-t*n*n).exp()/(1-(ONE+1/arb(n))*(-t*(2*n+1)).exp())
    assert tail > 0 and tail < arb("1e-120")
    # Group Fourier terms by the parity of both coordinates.
    val = [[ZERO]*4 for _ in points]
    for i, j in product(range(-radius, radius+1), repeat=2):
        q = 2*i*i+2*i*j+3*j*j if tilted else i*i+j*j
        w = (-t*q).exp()
        for row, (a, b) in zip(val, points):
            row[(i % 2)+2*(j % 2)] += w*(i*a+j*b).cos_pi()
    return [[sum((-1)**((h & k).bit_count())*v for k, v in enumerate(row))
             + arb(0, tail) for h in range(4)] for row in val]


def gap(sph, group, euclidean=None):
    def log_entry(j):
        total = ZERO
        for h in group:
            p = prod(arr[j][(h >> i) & 1] for i, arr in enumerate(sph))
            if euclidean is not None:
                p *= euclidean[j][h >> len(sph)]
            total += p
        assert total > 0
        return total.log()
    e, x, y, u, v = map(log_entry, range(5))
    return e+(u+v)/2-x-y


def check(x, strict):
    if strict:
        assert x > 0, x
        return 1
    assert x.contains(0) and abs(x) < TOL, x
    return 0


def quotient():
    groups = subgroups(3)
    assert len(groups) == 16
    count = hits = 0
    for time in [ONE/4, ONE/2, ONE, ONE*2]:
        for radii in [(1, 1, 1), (1, 2, 3)]:
            for u, v, cosines in [
                ((1, 2, 3), (2, 3, 4), (-4, 0, 7)),
                ((4, 4, 4), (3, 7, 5), (8, -8, 8)),
                ((3, 1, 0), (5, 0, 0), (8, 8, 8)),
                ((3, 0, 0), (0, 5, 0), (8, 8, 8)),
                ((2, 1, 1), (0, 0, 0), (8, 8, 8))]:
                rows = [signs(d, time/(r*r), arb(a)/8, arb(b)/8, arb(w)/8)
                        for d, r, a, b, w in zip((2, 2, 3), radii, u, v, cosines)]
                for h in groups:
                    # For disjoint motions at sites 0,1, they split iff
                    # some preserving coordinate projection separates them.
                    linked = not any(all((a & mask) in h for a in h)
                                     for mask in (1, 5))
                    strict = (u[0]*v[0] != 0 or (v[1] != 0 and linked))
                    hits += check(gap(rows, h), strict)
                    count += 1
    print("Antipodal products:", count, "cases,", hits, "strict,",
          count-hits, "equalities.")


def mixed():
    strict = equal = 0
    for t in (ONE/4, ONE*3/4, ONE*2):
        xy = ((ONE/6, ONE/6), (ONE/5, -ONE/5))
        v = flat(t, *xy, False)
        equal += 1-check(gap([], [0, 3], v), False)
        strict += check(gap([], [0, 3], flat(t, *xy, True)), True)
        # Two independent generators. Each flips one sphere and shifts
        # its corresponding flat axis. Displacements act on the spheres.
        sph = [signs(2, t, ONE/5, ZERO, ONE),
               signs(3, t, ZERO, ONE/3, ONE)]
        for tilt in (False, True):
            fl = flat(t, (ZERO, ZERO), (ZERO, ZERO), tilt)
            val = gap(sph, [0, 5, 10, 15], fl)
            if tilt:
                strict += check(val, True)
            else:
                equal += 1-check(val, False)
        # A sphere flip tied to the diagonal half-turn changes the
        # period lattice. These two rotated directions now interact.
        sph = [signs(2, t, ONE/5, ZERO, ONE)]
        strict += check(gap(sph, [0, 7], v), True)
    print("Coupled flat cases:", strict, "strict,", equal, "equalities.")


if __name__ == "__main__":
    clock_checks()
    alignment()
    quotient()
    mixed()
