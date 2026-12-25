"""Proof checks for the all-time four-point inequality on SU(3).

Run without arguments for the proof. A list of panel numbers restricts
only the most expensive (three-variable) stage. All constants used in
the inequalities are integers or Arb enclosures. Printed floats do not
participate in any test.
"""

import argparse
import math
import time
from functools import lru_cache

from flint import arb, arb_mat, arb_poly, ctx

# Range in hundredths of q. Sizes a, v, q. Ellipse radii in tenths.
# Then the exponent of the absolute error allowance and the last p+r.
PANELS = [
    (0, 40, 44, 41, 51, 43, 72, 49, -7, 13),
    (40, 55, 55, 48, 43, 38, 78, 78, -7, 17),
    (55, 70, 60, 51, 45, 34, 60, 62, -7, 22),
    (70, 80, 79, 64, 49, 31, 53, 72, -8, 28),
    (80, 85, 97, 76, 47, 30, 51, 95, -10, 35),
    (85, 88, 124, 95, 51, 30, 51, 120, -17, 43),
]


@lru_cache(None)
def grid(n):
    return [(1 - (arb(2*j+1)/(2*n)).cos_pi()) / 2 for j in range(n)]


@lru_cache(None)
def convert(n):
    """Lagrange values at the n Chebyshev roots to Bernstein coefficients."""
    nodes = grid(n)
    w = [math.comb(n-1, j) for j in range(n)]
    columns = []
    for i, t in enumerate(nodes):
        f = arb_poly([1])
        d = arb(1)
        for j, u in enumerate(nodes):
            if i != j:
                f *= arb_poly([-u, 1-u])
                d *= t-u
        columns.append([f[k]/(d*w[k]) for k in range(n)])
    return arb_mat(columns).transpose()


def character_coefficients(end):
    """Gelfand-Tsetlin expansion, taking real parts and reflecting a."""
    out = {}
    for level in range(end+1):
        for r in range(level//2+1):
            p = level-r
            power = level*level-p*r+3*level
            d = (p+1)*(r+1)*(level+2)//2
            weight = d if p == r else 2*d
            terms = {}
            for i in range(r, level+1):
                for j in range(r+1):
                    for u in range(j, i+1):
                        v = i+j-u
                        w = level+r-i-j
                        key = abs(u-w), abs(level+r-3*v)
                        terms[key] = terms.get(key, 0) + weight
            assert sum(terms.values()) == d*weight
            band = out.setdefault(power, {})
            for key, value in terms.items():
                band[key] = band.get(key, 0)+value
    return sorted(out.items())


def fourier(end, times):
    """Return K's coefficients in cos(ma) cos(nb), and pole moments."""
    terms = character_coefficients(end)
    freqs = sorted(set().union(*(band.keys() for _, band in terms)))
    phases = arb_mat([[q**power for q in times] for power, _ in terms])
    counts = arb_mat([[band.get(key, 0) for _, band in terms] for key in freqs])
    rows = (counts*phases).tolist()
    mjets = arb_mat([[1, m*m, m**4] for m, _ in freqs]).transpose()
    pole = (mjets*arb_mat(rows)).transpose().tolist()
    nt = len(times)
    coefs = [[arb(0)]*((2*end+1)*nt) for _ in range(end+1)]
    for (m, n), row in zip(freqs, rows):
        coefs[m][n*nt:n*nt+nt] = row
    return arb_mat(coefs), [(u, a/2, b/4) for u, a, b in pole]


def derivatives(z, end):
    s, c = z.sin_cos()
    sn, cn = arb(0), arb(1)
    val, first, second = [], [], []
    for m in range(end+1):
        val.append(cn)
        first.append(-m*sn)
        second.append(-m*m*cn)
        sn, cn = sn*c+cn*s, cn*c-sn*s
    return val, first, second


def moments(r, x):
    # Common geometric majorant after level 239.
    assert (arb(240)/239)**11*x.exp()*r**360 < arb(1)/2
    bands = [(d+1)**7*(d*x).exp()*r**(arb(3*d*d)/4+3*d)
             for d in range(241)]
    bands[-1] *= 2
    return [sum(c*(2*d+1)**k for d, c in enumerate(bands))
            for k in (0, 1, 2, 4)]


def tail_factor(r, end):
    d = end+1
    assert (arb(d+1)/d)**11*r**(arb(3*d)/2+3) < arb(1)/2
    return 2*(d+1)**7*(2*d+1)**4*r**(arb(3*d*d)/4+3*d)


def majorant(r, e, big):
    """Entry bounds on the three ellipses, before division by a^2."""
    u, _, a, b = moments(r, arb(0))
    x, y, z, _ = moments(r, e)
    w = 6*e.exp()
    core = u*(x*z+y*y)+x*x*(a+u*w*(1+w)/80)
    if big:
        core = u*core+x*x*(u*b+3*a*a)*w*(1+w)/3
    return 6*core/r**4


def approximation(panel):
    lo, hi, na, nv, nt, ra, rv, rt, k, end = panel
    r = arb(hi)/100
    ra, rv, rt = (arb(x)/10 for x in (ra, rv, rt))
    pi = arb.pi()
    big = hi <= 55
    # Distance to zero on the a ellipse and at the closest root.
    ae = pi*(ra+1/ra-2)/4
    an = pi/(4*na**2)
    assert pi*grid(na)[0] >= an
    def cost(n, rho, axis, radius, freq):
        m = majorant(radius, freq, big)/axis**2
        return 4*m/(rho**(n-1)*(rho-1))
    qa = cost(na, ra, ae, r, pi*(ra-1/ra)/3)
    qv = cost(nv, rv, an, r, pi*(rv-1/rv)/6)
    qr = r+(hi-lo)*(rt+1/rt-2)/400
    assert qr < 1
    qt = cost(nt, rt, an, qr, arb(0))
    tail = tail_factor(r, end)
    node = 4*tail*majorant(r, arb(0), big)/an**2
    errors = [qa, 2*na*qv, 4*na*nv*qt, 8*na*nv*nt*node]
    print(lo, hi, 'entry error', [float(x) for x in errors])
    assert 2*sum(errors) < arb(10)**k


def samples(panel):
    lo, hi, na, nv, nt, _, _, _, _, end = panel
    times = [(lo+(hi-lo)*t)/100 for t in grid(nt)]
    angles = [arb.pi()*x for x in grid(na)]
    coefs, pole = fourier(end, times)
    first = arb_mat([r for a in angles for r in derivatives(a, end)])*coefs
    weights = [1/q**4 if hi <= 55 else arb(1) for q in times]
    pole = [(u, A, (u*B-3*A**2)/3) for u, A, B in pole]
    out = []
    for i, a in enumerate(angles):
        mat = [arb_mat(2*end+1, nt,
                       [first[3*i+j, k] for k in range((2*end+1)*nt)])
               for j in range(3)]
        bs = [a*v/3 for v in grid(nv)]
        jets = [derivatives(b, 2*end) for b in bs]
        val, db, dbb = [arb_mat(list(rows)) for rows in zip(*jets)]
        all_entries = [(bjet*mat[j]).entries()
                       for bjet, j in [(val, 0), (val, 1), (db, 0),
                                       (val, 2), (db, 1), (dbb, 0)]]
        hvals = [3-2*a.cos()*b.cos()-(2*b).cos() for b in bs]
        row = []
        for k, (f, fa, fb, faa, fab, fbb) in enumerate(zip(*all_entries)):
            j = k % nt
            h = hvals[k//nt]
            u, A, c = pole[j]
            if hi <= 55:
                scale = u*u
                offset = u*A-c*h*(90+(7 if lo else 0)*h)/100
            else:
                scale = u
                offset = A-u*h*(166+43*h)/16000
            fac = weights[j]/(a*a)
            inc = f*f*offset
            row.extend([fac*(scale*(f*faa-fa*fa)+2*inc),
                        fac*scale*(f*fab-fa*fb),
                        fac*(scale*(f*fbb-fb*fb)+6*inc)])
        out.append(row)
    return arb_mat(out)


def contract(weights, data, next_axis):
    """Transform the leading axis, then rotate it to last place."""
    values = weights*data
    flat = values.transpose().entries()
    return arb_mat(next_axis, len(flat)//next_axis, flat)


def run(i):
    panel = PANELS[i]
    lo, hi, na, nv, nt, _, _, _, k, _ = panel
    ctx.prec = na+nv+nt+220
    grid.cache_clear()
    convert.cache_clear()
    t = time.monotonic()
    approximation(panel)
    data = samples(panel)
    for n, n2 in zip([na, nv, nt], [nv, nt, 3]):
        data = contract(convert(n), data, n2)
    gap = arb(10)**k
    assert data.nrows() == 3 and data.ncols() == na*nv*nt
    for index, (a, b, c) in enumerate(zip(*data.tolist())):
        x, y = a-gap, c-gap
        assert x > 0 and y > 0 and x*y > b*b, (i, index, a, b, c)
    print('panel', i, na*nv*nt, 'matrices checked in',
          round(time.monotonic()-t, 2), 's', flush=True)


# (q endpoints in hundredths, nodes in a and q, radii in tenths, cutoff)
LINES = [
    (0, 40, 58, 64, 45, 49, 16),
    (40, 55, 66, 60, 39, 78, 19),
    (55, 70, 76, 60, 35, 62, 25),
    (70, 75, 86, 60, 33, 95, 29),
]


def radial_data(panel):
    lo, hi, na, nt, ra, rt, end = panel
    small = hi <= 55
    R = arb("7.1" if lo == 0 else ("8.1" if small else "10.25"))
    limit = (R/2).sqrt()
    times = [(lo+(hi-lo)*t)/100 for t in grid(nt)]
    coefs, pole = fourier(end, times)
    # Along b = 0 and at a nonidentity central vertex.
    rows = coefs.tolist()
    axis = arb_mat([[sum(row[j::nt]) for j in range(nt)] for row in rows])
    central = [sum((-1)**m*sum(value*(arb(n)/3).cos_pi()
                               for n, value in enumerate(row[j::nt]))
                   for m, row in enumerate(rows)) for j in range(nt)]
    endpoint = (arb_mat([derivatives(limit, end)[0]])*axis).entries()
    boundary = []
    for (u, A, B), s, z, q in zip(pole, central, endpoint, times):
        c = (u*B-3*A*A)/3
        bound = (u*A-(arb("5.85") if lo == 0 else arb("8.6"))*c
                 if small else A-arb("0.19")*u)
        boundary.append([(s*u-z*z)/(q**4 if small else 1), bound/q**4 if small else bound])
    angles = [limit*t for t in grid(na)]
    jets = (arb_mat([w for a in angles for w in derivatives(a, end)[:2]])
            * axis).tolist()
    out = []
    for i, a in enumerate(angles):
        s = 2*a*a
        if lo == 0:
            w = (1010+25*s)/1000
        elif small:
            w = (101200+4600*s+225*s*s)/100000
        else:
            w = (10100+400*s+49*s*s)/10000
        row = []
        for j, ((u, A, B), q) in enumerate(zip(pole, times)):
            f, fa = jets[2*i][j], jets[2*i+1][j]
            c = (u*B-3*A*A)/3
            lhs = u*fa+2*a*A*f
            residual = (2*c*w*a**3*f-u*lhs if small
                        else w*a**3*u*f/40-lhs)
            row.append(residual/((q**4 if small else 1)*a**3))
        out.append(row)
    return limit, arb_mat(out), arb_mat(boundary)


def radial_error(panel, limit):
    lo, hi, na, nt, ra, rt, end = panel
    r = arb(hi)/100
    ra, rt = arb(ra)/10, arb(rt)/10
    ae = limit*(ra+1/ra-2)/4
    an = limit/(4*na**2)
    amax = limit*(ra+1/ra+2)/4
    def envelope(radius, freq, top, bottom):
        u, _, m, b = moments(radius, arb(0))
        x, y, _, _ = moments(radius, freq)
        w = 2+2*top**2+4*top**4
        left = u*y+2*top*m*x
        if hi <= 55:
            cost = 2*(u*b+3*m*m)*w*top**3*x+u*left
        else:
            cost = u*w*top**3*x+left
        return (cost/bottom**3+2*u*u+10*(u*b+3*m*m)+m*u)/radius**4
    ea = envelope(r, limit*(ra-1/ra)/4, amax, ae)
    qr = r+(hi-lo)*(rt+1/rt-2)/400
    assert qr < 1
    et = envelope(qr, arb(0), limit, an)
    ev = envelope(r, arb(0), limit, an)
    errors = [4*ea/(ra**(na-1)*(ra-1)),
              8*na*et/(rt**(nt-1)*(rt-1)),
              4*na*nt*4*tail_factor(r, end)*ev]
    print('scalar errors', lo, hi, [float(x) for x in errors])
    assert sum(errors) < arb("1e-8")


def radial(i):
    panel = LINES[i]
    lo, hi, na, nt, *_ = panel
    ctx.prec = 384
    grid.cache_clear()
    convert.cache_clear()
    limit, line, boundary = radial_data(panel)
    radial_error(panel, limit)
    values = (convert(na)*line*convert(nt).transpose()).entries()
    boundary = (convert(nt)*boundary).tolist()
    assert all(x > arb('1e-8') for x in values)
    assert all(x > arb('1e-8') for row in boundary for x in row)
    print('radial', lo, hi, 'checks', (na+2)*nt, flush=True)


def short_time_comparison():
    ctx.prec = 180
    pi = arb.pi()

    def lower(z):
        u = z.lower().max(0)
        if u > pi/2:
            return 1+(u-pi/2)**2
        return arb(1)/3+2*u**2/15+2*u**4/63

    def test(a, v):
        b = a*v/3
        x, y, z = [lower(q) for q in (a, (a+3*b)/2, (a-3*b)/2)]
        delta = ((x-y)**2+(y-z)**2+(z-x)**2)/2
        e = x+y+z-delta.upper().sqrt()
        h = 3-2*a.cos()*b.cos()-(2*b).cos()
        g = h*(166+43*h)/16000
        d = (83+43*h)/8000
        m = 2*(a*a.sin()*b.cos()+b*b.sin()*(a.cos()+2*b.cos()))
        r = e-1-4*g-2*d*m
        p = 9*r/4-(g+2*d)*e-arb("0.126")+d*(8-8*h/3)
        return r > 0 and p > arb("0.01")

    # The closed rectangles include the walls. Only lower endpoint
    # weights enter the minimum eigenvalue.
    stack = [(0, 0, 1)]
    count, largest = 0, 0
    while stack:
        i, j, n = stack.pop()
        a = pi*(7+3*arb(2*i+1, 1)/(2*n))/10
        v = arb(2*j+1, 1)/(2*n)
        if test(a, v):
            count += 1
            largest = max(largest, n)
        else:
            assert n < 4096, (i, j, n)
            stack.extend((2*i+x, 2*j+y, 2*n)
                         for x in (0, 1) for y in (0, 1))
    print('parabolic comparison:', count, 'rectangles, largest denominator', largest)


def elementary_checks():
    ctx.prec = 180
    pi = arb.pi()
    assert 2*pi**2/(-3*arb("0.88").log()/2) > 100
    assert 2*pi**2/(-3*arb("0.75").log()/2) > 45

    def positive(p, left, right):
        n = p.degree()
        a = p(arb_poly([left, (right-left)]))
        for i in range(n+1):
            c = sum(a[k]*math.comb(i,k)/math.comb(n,k) for k in range(i+1))
            assert c > 0

    s = arb_poly([0, 1])
    h = arb_poly([arb("0.5"), -arb(1)/48, arb(11)/25920])
    for j in range(14):
        positive(arb_poly([arb(1)/160-arb('0.0004'), arb(1)/8064])
                 - h*(166+43*s*h)*(arb(1)/16000), j, j+1)

    # m(S)/S, where m = 2 - 2 cos(a) sinc(a/2)^2 and a^2=S/2.
    # Use closed intervals and the Taylor remainder at zero.
    for top, c, d, cap in [('7.1', 90, 0, 115), ('8.1', 90, 14, 135),
                           ('10.25', 83, 43, 155)]:
        poly = arb_poly([arb((-1)**j*(4**(j+2)-2))/
                         (2**j*math.factorial(2*j+4)) for j in range(15)])
        # Add a symmetric enclosure of the alternating tail.
        poly += arb_poly([arb(0, arb("1e-12"))])
        assert arb(4)**17*(arb(top)/2)**15/math.factorial(34) < arb("1e-12")
        positive(poly, 0, arb(top))
        positive(4*poly*(2*c+d*s*poly)-2*cap, 0, arb(top))

    def log_jac(x):
        return -(x.sin()/x).log()

    for r2, upper in [('10.25', '0.25'), ('16.1', '0.98')]:
        a = (arb(r2)/2).sqrt()
        p = log_jac(a)+2*log_jac(a/2)-a*a/4
        assert p+arb('0.00001') < arb(upper)
    for r, low, high in [('3.5', '0.33', '0.35'), ('4', '0.68', '0.70')]:
        x = (arb(3)/8).sqrt()*arb(r)
        assert x/pi > arb(2)/3 and x/pi < arb('0.78')
        p = 2*log_jac(x)-arb(r)**2/8
        assert p+arb('0.995').log()-arb('0.00001') > arb(low)
        assert p+arb('0.00001') < arb(high)
    print('elementary and endpoint comparisons passed')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without optimization to enable assertions')
    parser = argparse.ArgumentParser()
    parser.add_argument('panels', type=int, choices=None, nargs='*')
    args = parser.parse_args()
    elementary_checks()
    short_time_comparison()
    for i in range(len(LINES)):
        radial(i)
    for i in args.panels or range(len(PANELS)):
        run(i)
    print('All requested panels passed.' if args.panels else 'All checks passed.')
