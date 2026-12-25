"""Independent ball checks for gaussian-heat.tex, using python-flint.

Truncate sums on cubes, include explicit tails, and work in natural logs.
The proofs in the paper do not need numerical hypotheses.
"""
from itertools import combinations_with_replacement, product

from flint import arb, arb_mat, ctx

ctx.prec = 384
ZERO = arb(0)
ONE = arb(1)
TOL = arb("1e-40")


def check_zero(x, eps=TOL):
    assert x.contains(0) and abs(x) < eps, x


def form(q, x):
    return sum(x[i] * x[j] * a for i, row in enumerate(q)
               for j, a in enumerate(row))


def tail(q, den, radius, lower, factor):
    """Bound omitted mass times ||m||_infty^4 for exp(-m'Qm/factor)."""
    d = len(q)
    assert all(len(row) == d for row in q)
    assert all(q[i][j] == q[j][i] for i in range(d) for j in range(i))
    assert den > 0 and lower > 0
    # Q=q/den. Certify the eigenvalue bound by Sylvester's criterion.
    for k in range(1, d + 1):
        m = arb_mat([[arb(q[i][j]) / den - lower * (i == j)
                      for j in range(k)] for i in range(k)])
        assert m.det() > 0
    n = radius + 1
    c = lower / arb(factor)
    lead = (3 * n)**d * n**4 * (-c * n**2).exp()
    ratio = (1 + ONE / n)**(d + 4) * (-c * (2 * n + 1)).exp()
    assert ratio < 1
    ans = lead / (1 - ratio)
    assert ans < arb("1e-55"), ans
    return ans


def cube(d, r):
    return product(range(-r, r + 1), repeat=d)


def ky(x):
    return tuple(v % 2 for v in x)


def pair_moment(q, radius, lower):
    """Compare all entries of the fourth cumulant with conditional moments."""
    d = len(q)
    pairs = list(combinations_with_replacement(range(d), 2))
    k = len(pairs)
    keys = list(product((0, 1), repeat=d))
    par = {key: [ZERO] * (1 + k) for key in keys}
    mass = ZERO
    sec = [ZERO] * k
    fourth = [[ZERO] * k for _ in range(k)]
    weights = {}
    # Use a hemisphere. Negation fixes parity and all the monomials here.
    for x in cube(d, radius):
        if x < (0,) * d:
            continue
        v = form(q, x)
        if v not in weights:
            weights[v] = ((-arb(v) / 2).exp(), (-arb(v) / 4).exp())
        w, z = weights[v]
        if v:
            w, z = 2 * w, 2 * z
        m = [x[i] * x[j] for i, j in pairs]
        row = par[ky(x)]
        row[0] += z
        mass += w
        for i, mi in enumerate(m):
            row[i + 1] += z * mi
            wm = w * mi
            sec[i] += wm
            for j in range(i + 1):
                fourth[i][j] += wm * m[j]

    e = arb(0, tail(q, 1, radius, lower, 2))
    f = arb(0, tail(q, 1, radius, lower, 4))
    mass += e
    cov = arb_mat(d, d)
    for val, (i, j) in zip(sec, pairs):
        cov[i, j] = cov[j, i] = (val + e) / mass
    pa = {}
    dev = {}
    for a, row in par.items():
        h = row[0] + f
        pa[a] = (h / mass)**2
        dev[a] = [(w + f) / h - 2 * cov[i, j]
                  for w, (i, j) in zip(row[1:], pairs)]
    check_zero(sum(pa.values()) - 1)
    gram = arb_mat(k, k)
    for i, (u, v) in enumerate(pairs):
        check_zero(sum(pa[a] * dev[a][i] for a in keys))
        for j, (w, y) in enumerate(pairs[:i + 1]):
            entry = ((fourth[i][j] + e) / mass - cov[u, v] * cov[w, y]
                     - cov[u, w] * cov[v, y] - cov[u, y] * cov[v, w])
            via_parity = sum(pa[a] * dev[a][i] * dev[a][j]
                             for a in keys) / 2
            check_zero(entry - via_parity)
            gram[i, j] = gram[j, i] = entry
    return gram, cov


def check_pd(m):
    for k in range(1, m.nrows() + 1):
        assert arb_mat([row[:k] for row in m.tolist()[:k]]).det() > 0


def test_fourth():
    q1 = [[4, 1], [1, 5]]
    q2 = [[4, 1, -1], [1, 5, 1], [-1, 1, 6]]
    q3 = [[4, 1, 0], [1, 5, 0], [0, 0, 6]]
    q4 = [[4, 4], [4, 9]]  # 4(x+y)^2+5y^2, a product after a shear
    entries = 0
    for q, lower in [(q1, 3), (q2, 2), (q3, 3), (q4, arb(3) / 2)]:
        m, s = pair_moment(q, 20, lower)
        k = m.nrows()
        entries += k * (k + 1) // 2
        check_pd(s)
        if q == q3:
            # (00,01,02,11,12,22). Exactly 02 and 12 vanish.
            for i in [2, 4]:
                for j in range(k):
                    check_zero(m[i, j])
            I = [0, 1, 3, 5]
            check_pd(arb_mat([[m[i, j] for j in I] for i in I]))
        elif q == q4:
            # (x+y)y is a null quadratic and x^2,y^2 are independent modulo it.
            for i in range(k):
                check_zero(m[i, 1] + m[i, 2])
            check_pd(arb_mat([[m[i, j] for j in [0, 2]] for i in [0, 2]]))
        else:
            check_pd(m)
    print(f"Fourth cumulants: {entries} parity comparisons and four kernel tests.")


def heat_checks(q, lower, x, y, den, zero):
    """Direct heat Fourier sum and the second order theta Gram product."""
    d = len(q)
    radius = 21
    z = [tuple(0 for _ in x), x, y, tuple(i+j for i, j in zip(x, y)),
         tuple(i-j for i, j in zip(x, y))]
    heat = [ZERO] * len(z)
    keys = list(product((0, 1), repeat=d))
    h = {a: [ZERO, ZERO] for a in keys}
    table = {}
    weights = {}
    for m in cube(d, radius):
        if m < z[0]:
            continue
        v = form(q, m)
        if v not in weights:
            weights[v] = ((-arb(v) / 2).exp(), (-arb(v) / 4).exp())
        w, r = weights[v]
        if v:
            w, r = 2*w, 2*r
        for i, p in enumerate(z):
            dot = sum(a*b for a, b in zip(m, p)) % (2*den)
            if dot not in table:
                table[dot] = ((arb(2*dot) / den).cos_pi(),
                              (arb(dot) / den).cos_pi())
            c, half = table[dot]
            heat[i] += w * c
            if i >= 3:
                h[ky(m)][i - 3] += r * half
    e = arb(0, tail(q, 1, radius, lower, 2))
    f = arb(0, tail(q, 1, radius, lower, 4))
    v0, vx, vy, vp, vm = [val + e for val in heat]
    inner = sum((a+f)*(b+f) for a, b in h.values())
    check_zero(inner - vx * vy)
    direct = v0.log() + (vp.log()+vm.log())/2 - vx.log() - vy.log()
    length = [sum((t[i]+f)**2 for t in h.values()).sqrt() for i in [0, 1]]
    gram = (length[0]*length[1]/inner).log()
    check_zero(gram - direct)
    if zero:
        check_zero(direct)
    else:
        assert direct > 0
    return direct


def test_heat():
    for a in [1, 2, 5, 9]:
        # Disjoint factors of a tilted product. Move one point off the axis.
        heat_checks([[4, 4], [4, 9]], arb(3)/2, (a, a), (0, 3), 19, True)
        heat_checks([[4, 4], [4, 9]], arb(3)/2, (a, a+1), (0, 3), 19, False)
        heat_checks([[4, 1], [1, 5]], 3, (a, a), (0, 3), 19, False)
    ratios = []
    for den in [2**8, 2**12, 2**16]:
        v = heat_checks([[4, 1], [1, 5]], 3, (1, 0), (0, 1), den, False)
        ratios.append(den**4 * v)
    assert abs(ratios[-1]/ratios[-2]-1) < arb("1e-6")
    print("Heat: 15 comparisons including four equalities. Rescaled",
          "two-axis limit test:", ratios[-1].str(12))


def moments(q, den=1, parity=None):
    """Compute normalizer, covariance, entropy and total correlation.

    For the half-translate test, restrict the one-dimensional sum to odd
    integers. Scaling by 1/2 preserves both divergences.
    """
    d = len(q)
    radius = 14
    cut = tail(q, den, radius, 2, 2)
    Q = arb_mat(q) / den
    z = ZERO
    sec = [[ZERO] * d for _ in q]
    marg = [[ZERO] * (2*radius+1) for _ in q]
    weights = {}
    for x in cube(d, radius):
        if parity is not None and ky(x) != parity:
            continue
        v = form(q, x)
        if v not in weights:
            weights[v] = (-arb(v) / (2*den)).exp()
        w = weights[v]
        z += w
        for i in range(d):
            marg[i][radius+x[i]] += w
            for j in range(i+1):
                sec[i][j] += w * (x[i] * x[j])
    z += arb(0, cut)
    s = arb_mat(d, d)
    for i in range(d):
        for j in range(i+1):
            s[i, j] = s[j, i] = (sec[i][j] + arb(0, cut)) / z
    ent = z.log() + (Q*s).trace()/2
    # Adding omitted mass b to one marginal entry a changes x log x by
    # at most b(1+log Z) from above and at least b log b from below.
    # Sum b log b >= sum_omitted w log w. Bound the latter in magnitude
    # with |log w| <= sum_ij |Qij| * ||x||_infty^2 / 2.
    err = (1 + z + sum(abs(t) for t in Q.entries())/2) * cut
    total = -ent
    for row in marg:
        y = sum(p * p.log() for p in row if p > 0)
        total += z.log() - (y + arb(0, err))/z
    return Q, z, s, ent, total


def gap(v, w):
    Q, z, s, _, _ = v
    R, y, t, _, _ = w
    lat = (y/z).log() + ((R-Q)*s).trace()/2
    ratio = t.inv()*s
    cont = (ratio.trace() - s.nrows() - ratio.det().log())/2
    assert lat > 0 and cont > 0
    return cont-lat


def test_kl():
    laws = [moments(q) for q in [
        [[4, 0], [0, 5]], [[4, 1], [1, 5]], [[5, 1], [1, 4]],
        [[6, -2], [-2, 6]], [[8, 3], [3, 7]], [[5, 0], [0, 6]]
    ]]
    values = [gap(x, y) for x in laws for y in laws if x is not y]
    assert all(v > 0 for v in values)
    for v in (4, 5, 6):
        # m odd, precision v gives the half-lattice a precision of 4v.
        for w in (v+1, v-1):
            assert gap(moments([[v]], parity=(1,)),
                       moments([[w]], parity=(1,))) < 0
    print("KL: 30 strict comparisons. Least gap", min(values).str(10),
          "and six reversals on the half-translate.")


def test_order():
    # Quadratic versus quartic along precision paths. The cross path has
    # first covariance variation purely in the cross block.
    orders = [[], []]
    for j, a in enumerate([0, 1]):
        ref = moments([[4, a], [a, 5]])
        for k in [6, 12, 18]:
            l = 2**k
            x = moments([[4*l, a*l+1], [a*l+1, 5*l]], l)
            orders[j].append(gap(x, ref) * l**(4-2*j))
        assert orders[j][-1] > 0
        assert abs(orders[j][-1]/orders[j][-2]-1) < arb("0.002")
    print("KL gap divided by step^4 at a product and step^2 away:",
          *(row[-1].str(12) for row in orders))

    # Compute total correlation *directly* by summing the marginal entropies.
    # Let the diagonal covariances follow the actual law. They converge to
    # the product values. The coefficient below uses only those limiting
    # one-dimensional fourth moments and the observed correlations.
    excess = []
    for t in (4, 5, 6):
        g, s = pair_moment([[t]], 16, 3)
        excess.append(g[0, 0] / s[0, 0]**2)
    print("Two-scalar predicted coefficient:", (excess[0]*excess[1]/24).str(12))
    for dim in (2, 3):
        for power in [6, 10, 16, 20]:
            l = 2**power
            q = [[(4+i)*l if i == j else 1 for j in range(dim)]
                 for i in range(dim)]
            _, _, s, _, tc = moments(q, l)
            g = -s.det().log()
            pred = ZERO
            for i in range(dim):
                g += s[i, i].log()
                for j in range(i):
                    rho2 = s[i, j]**2 / (s[i, i]*s[j, j])
                    pred += excess[i]*excess[j]*rho2**2 / 24
            assert tc > 0 and g/2 > tc
            ratio = (g/2-tc)/pred
            print(f"d={dim} step=2^-{power:02d} gap / leading sum:",
                  ratio.str(16))
        assert abs(ratio-1) < arb("5e-13")


def main():
    test_fourth()
    test_heat()
    test_kl()
    test_order()


if __name__ == "__main__":
    main()
