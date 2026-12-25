"""Independent algebraic and numerical checks for the SU(3) paper.

Python 3.12, python-flint 0.9.0. The coverage proof is check_price_su3.py.
This script compares its finite inputs with symmetric power characters,
and encloses full four-point gaps at examples using that second expansion.
"""

from collections import Counter
from flint import acb, acb_series, arb, ctx

import check_price_su3 as certificate


def exact_support():
    # A traceless symmetric tensor of bidegree (p,r) has character
    # h_p h_r^* - h_{p-1} h_{r-1}^*. Count each diagonal monomial.
    end = max(p[-1] for p in certificate.PANELS)
    expected = {}
    count = 0
    for p in range(end+1):
        for r in range(end+1-p):
            count += 1
            power = p*p+p*r+r*r+3*(p+r)
            weight = (p+1)*(r+1)*(p+r+2)//2
            layer = expected.setdefault(power, Counter())
            for i in range(-r, p+1):
                for j in range(-r, p+1):
                    k = p-r-i-j
                    left = p-max(i, 0)-max(j, 0)-max(k, 0)
                    if left >= 0:
                        layer[abs(i-k), abs(i-2*j+k)] += weight*(left+1)
    actual = dict(certificate.character_coefficients(end))
    assert expected == actual
    print(count, 'representations and', len(actual), 'energy layers',
          sum(map(len, actual.values())), 'frequency coefficients')


def complete(z, w, end):
    powers = [z*0+1]
    for m in range(1, end+1):
        f = z*powers[-1]
        if m >= 2:
            f -= w*powers[-2]
        if m >= 3:
            f += powers[-3]
        powers.append(f)
    return powers


def weights(q, end):
    return [(p, r, q**(p*(p+r+3)+r*(r+3))*((p+1)*(r+1)*(p+r+2)//2))
            for p in range(end+1) for r in range(end+1-p)]


def series(z, w, terms, end):
    h, g = complete(z, w, end), complete(w, z, end)
    return sum((h[p]*g[r] - (h[p-1]*g[r-1] if p*r else 0))*coef
               for p, r, coef in terms)


def derivative_check():
    def jet(a, b, da, db):
        phases = [(a+b, da+db), (-2*b, -2*db), (b-a, db-da)]
        z = sum(acb_series([acb(0, c), acb(0, d)]).exp() for c, d in phases)
        w = acb_series([z[j].conjugate() for j in range(ctx.cap)])
        return series(z, w, terms, end)

    def agrees(x, y):
        assert (x-y).contains(0) and abs(x-y) < arb("1e-55"), (x, y)

    ctx.cap = 5
    count = 0
    certificate.grid.cache_clear()
    for lo, hi, _, _, _, ra, rv, rt, err, end in certificate.PANELS:
        small = hi <= 55
        na, nv, nt = 2, 2, 2
        raw = certificate.samples((lo, hi, na, nv, nt, ra, rv, rt, err, end))
        for j, u in enumerate(certificate.grid(nt)):
            q = (lo+(hi-lo)*u)/100
            terms = weights(q, end)
            pole = jet(0, 0, 1, 0)
            norm = pole[0].real
            J = -pole.log()[2].real
            Q = pole.log()[4].real/4
            for i, a0 in enumerate(certificate.grid(na)):
                a = arb.pi()*a0
                for k, z in enumerate(certificate.grid(nv)):
                    b = a*z/3
                    h = 3-2*a.cos()*b.cos()-(2*b).cos()
                    target = (8*Q*h*(90+(7 if lo else 0)*h)/100 if small
                              else h*(166+43*h)/16000)
                    f = jet(a, b, 1, 0)
                    scale = f[0].real**2*norm/a**2
                    if small:
                        scale *= norm/q**4
                    aa = 2*f.log()[2].real
                    bb = 2*jet(a, b, 0, 1).log()[2].real
                    ab = jet(a, b, 1, 1).log()[2].real-(aa+bb)/2
                    index = 3*(nt*k+j)
                    for t, value in enumerate((aa+2*(J-target), ab, bb+6*(J-target))):
                        agrees(raw[i, index+t], value*scale)
                        count += 1
    print(count, 'Hessian entries by automatic differentiation')


def point_checks():
    # Every matrix below gives squared entry moduli of a unitary.
    # The middle one uses the real rotation of axis (1,1,1) by pi.
    align = [[int(i == j) for j in range(3)] for i in range(3)]
    rotate = [[arb(1 if i == j else 4)/9 for j in range(3)] for i in range(3)]
    fourier = [[arb(1)/3]*3]*3
    def phases(u, v, d):
        return [acb(0, arb.pi()*k/d).exp() for k in (u, v, -u-v)]

    eps = 2**15
    cases = [(1, 0, 1), (2, -1, 3), (7, 2, 11), (1, -1, eps),
             (1, 0, 4), (5, -2, 8), (1, 1, 5)]
    # Add the nontrivial center and a singular noncentral cut point.
    cases += [(2, 2, 3), (5, -2, 4)]
    spectra = [phases(*p) for p in cases]
    total, mixed = 0, 0
    for t in map(arb, ["0.10", "0.2", "0.5", 1, 2, 6]):
        end = 1
        while True:
            d = end+1
            first = (d+1)**7*(-t*(arb(d*d)/2+2*d)).exp()
            ratio = (arb(d+2)/(d+1))**7*(-t*(d+arb("2.5"))).exp()
            if ratio < arb("0.5") and 2*first < arb("1e-72"):
                break
            end += 1
        terms = weights((-2*t/3).exp(), end)
        def cost(z):
            val = series(z, z.conjugate(), terms, end)
            assert val.imag.contains(0)
            value = val.real+arb(0, 2*first)
            assert value > 0
            return value.log()
        pole = cost(acb(3))
        base = [cost(sum(x)) for x in spectra]
        def crossed(x, y, w):
            return cost(sum(w[i][j]*x[i]*y[j] for i in range(3) for j in range(3)))
        smallest = None
        for i, x in enumerate(spectra):
            for j in range(i+1):
                y = spectra[j]
                for w in (align, rotate, fourier):
                    a = crossed(x, y, w)
                    b = crossed(x, [u.conjugate() for u in y], w)
                    gap = (a+b)/2+pole-base[i]-base[j]
                    assert gap > 0, (t, i, j, gap)
                    if smallest is None or gap < smallest:
                        smallest = gap
                    total += 1
                    if w is not align and i != 7 and j != 7:
                        mixed += 1
        print(t.str(4), 'width', end, 'smallest gap', smallest.str(9))
    print(total, 'positive full-series enclosures,', mixed, 'mixed bases with noncentral spectra')


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    ctx.prec = 512
    exact_support()
    derivative_check()
    point_checks()
