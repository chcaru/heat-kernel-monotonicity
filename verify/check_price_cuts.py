"""Formal logarithms at exact toral ties and heat on mixed central quotients.

The combinatorial checks use integers throughout. The heat checks
include tails at 720 bits. Run with Python 3.12, python-flint 0.9.0.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import isqrt

from flint import arb, ctx

from check_price_quotients import site


def add(u, v):
    return tuple(x+y for x, y in zip(u, v))


def Q(t, u):
    a, b, c = t
    i, j = u[:2]
    return a*i*i+2*b*i*j+c*j*j


def frequencies(form, R):
    # Each binary quadratic form used here dominates x^2+y^2.
    a, b, c = form
    assert a >= 1 and c >= 1 and (a-1)*(c-1) >= b*b
    k = isqrt(R)
    return [v for v in product(range(-k, k+1), repeat=2) if Q(form, v) <= R]


def formal(form, modes, R, counts):
    # SU(2) sites each contribute a defining label of cost 3.
    # The columns specify the signs in a finite central quotient.
    # Traces of other simple labels are kept as independent variables,
    # so omitting them does not affect the coefficients tested here.
    def descends(u):
        return all(sum(a*b for a, b in zip(r, u)) % 2 == 0 for r in modes)

    assert modes and all(len(r) == len(modes[0]) for r in modes)
    n = len(modes[0])-2
    base = defaultdict(set)
    for v in frequencies(form, R):
        for z in product([0, 1], repeat=n):
            w, s = v+z, Q(form, v)+3*sum(z)
            if 0 < s <= R and descends(w):
                base[s].add(w)

    # Compute c [q^c] log Z by Z (q d/dq log Z) = q d/dq Z.
    # Mark every nonzero split before any cancellation.
    previous = defaultdict(Counter)
    products = defaultdict(set)
    for d in range(1, R+1):
        for w in base[d]:
            previous[d][w] += d
        for k in range(1, d):
            for a in base[k]:
                for b, coeff in previous[d-k].items():
                    if coeff:
                        v = add(a, b)
                        previous[d][v] -= coeff
                        products[d].add(v)

    # Any split into two at no greater cost suffices to rule out
    # an atom. Conversely a multi-split of cost <= d has a part
    # with nonnegative pairing with the sum of the others.
    atoms = {}
    for s, values in base.items():
        for a in values:
            if not any(tuple(x-y for x, y in zip(a, b)) in base[l]
                       for k in range(1, s) for b in base[k]
                       for l in range(1, s-k+1)):
                atoms[a] = s
                assert previous[s][a] == s
    counts['atoms'] += len(atoms)

    def meet(u, v):
        return any(a and b for a, b in zip(u[2:], v[2:])) or (
            Q(form, add(u, v)) != Q(form, u)+Q(form, v))

    @cache
    def labels(s, token_sites):
        # A vertex receives specific occurrences, not just their sites.
        out = []
        for a, d in atoms.items():
            if d >= s:
                continue
            choices = [[j for j, h in enumerate(token_sites) if h == i]
                       for i, x in enumerate(a[2:]) if x]
            for ix in product(*choices):
                out.append((a, a[:2]+tuple(int(j in ix) for j in range(len(token_sites))), d))
        return out

    @cache
    def distances(s, sites, start):
        vertices = labels(s, sites)
        d = [s+1]*len(vertices)
        for i in start:
            d[i] = vertices[i][2]
        for _ in range(len(vertices)):
            change = False
            for i, (a, _, _) in enumerate(vertices):
                if d[i] >= s:
                    continue
                for j, (b, _, cost) in enumerate(vertices):
                    if d[i]+cost < d[j] and meet(a, b):
                        d[j] = d[i]+cost
                        change = True
            if not change:
                break
        return tuple(d)

    def visible(m, phase, key):
        return sum(a*b for a, b in zip(phase, key)) % m != 0

    for s in range(1, R+1):
        for h in products[s] | base[s]:
            if atoms.get(h) == s or not any(h):
                continue
            sites = tuple(i for i, k in enumerate(h[2:]) for _ in range(k))
            target = h[:2]+(1,)*len(sites)
            vertices = labels(s, sites)
            terminals = {tuple(i for i, (_, u, _) in enumerate(vertices)
                               if visible(m, phase, u))
                         for m in (2, 3)
                         for phase in product(range(m), repeat=len(target))
                         if visible(m, phase, target)}
            # Character values separating the total label from a subgroup
            # yield exactly the terminal-set test of the cut lemma.
            obstruction = False
            for left in terminals:
                d = distances(s, sites, left)
                for right in terminals:
                    counts['terminal pairs'] += 1
                    if not any(d[i] <= s for i in right):
                        obstruction = True
                        break
                if obstruction:
                    break
            if obstruction:
                assert previous[s][h] == 0, (form, modes, s, h, previous[s][h])
                counts['forced cancellations'] += 1
            elif previous[s][h]:
                counts['surviving terms'] += 1
                if previous[s][h] < 0:
                    counts['negative'] += 1
                if len(sites) > len(set(sites)):
                    counts['repeated site'] += 1


def test_formal():
    counts = Counter()
    for form in [(1, 0, 1), (1, 0, 2), (2, 1, 2), (2, -1, 3)]:
        for modes in [((0, 0),), ((1, 1, 1),), ((1, 0, 1, 1),),
                      ((1, 0, 1, 0), (0, 1, 0, 1)), ((1, 1, 1, 1),)]:
            formal(form, modes, 12, counts)
    return counts


def relevant(form):
    # G = (T^2 x SU(2))/<(pi,pi,-I)>. A nonzero even frequency
    # can split off whenever v and k-v have nonnegative pairing.
    # Test v = +/-2 e_i first: |(Q k)_i| <= 2 Q_ii for any
    # unsplit k, including k = +/-2 e_i. Since Q >= I the
    # coordinate box below contains all possibilities.
    a, b, c = form
    assert a >= 1 and c >= 1 and (a-1)*(c-1) >= b*b
    box = isqrt(4*(a*a+c*c))
    out = []
    for k in product(range(-box, box+1), repeat=2):
        if k == (0, 0):
            continue
        r = Q(form, k)
        for v in frequencies(form, r):
            if sum(v) % 2 or v == (0, 0) or v == k:
                continue
            if Q(form, v)+Q(form, tuple(x-y for x, y in zip(k, v))) <= r:
                break
        else:
            out.append(k)
    return out


def evaluate(form, t, atoms, x, u):
    # Torus turns are x_i / 26. Real traces suffice by inversion.
    # site() bounds all omitted SU(2) labels by a geometric series.
    h, z = site(u, 2*t, False)
    cutoff = 13
    C = [(arb(i)/13).cos_pi() for i in range(26)]

    def term(k):
        return (-t*Q(form, k)).exp()*C[(k[0]*x[0]+k[1]*x[1]) % 26]

    tor, shifted = arb(0), arb(0)
    for k in product(range(-cutoff, cutoff+1), repeat=2):
        val = term(k)
        tor += val
        shifted += (-1)**sum(k)*val
    # At max norm j, 8j lattice points and Q(k)>=j^2.
    j = cutoff+1
    ratio = 2*(-t*(2*j+1)).exp()
    assert ratio < 1
    err = arb(0, 8*j*(-t*j*j).exp()/(1-ratio))
    heat = ((tor+err)*(1+h+z)+(shifted+err)*(1+h-z))/2
    # Positive even simple labels alone, the even frequency atoms,
    # and all odd labels paired with unsplit odd frequencies.
    lead = h+sum(term(k)*(z if sum(k) % 2 else 1) for k in atoms)
    return heat, lead


def test_heat():
    ctx.prec = 720
    counts = Counter()
    worst = arb(0)
    a, b = arb(3)/5, arb(5)/13
    for form in [(1, 0, 1), (1, 0, 2), (2, 1, 2), (2, -1, 3)]:
        atoms = relevant(form)
        print(form, 'nonzero frequency atoms', atoms)
        unit = arb(1)
        for t in map(arb, [4, 8, 16]):
            z, base = evaluate(form, t, atoms, (0, 0), unit)
            for x, y, u, v, dot in [
                    ((1, 0), (0, 5), unit, unit, arb(0)),
                    ((0, 0), (2, 3), a, unit, arb(0)),
                    ((3, 7), (1, 6), a, b, arb(0)),
                    ((1, 1), (1, -1), unit, unit, arb(0)),
                    ((13, 0), (0, 13), unit, unit, arb(0)),
                    ((0, 0), (0, 0), a, b, arb(48)/65)]:
                kx, ax = evaluate(form, t, atoms, x, u)
                ky, ay = evaluate(form, t, atoms, y, v)
                kp, ap = evaluate(form, t, atoms, add(x, y), u*v-dot)
                km, am = evaluate(form, t, atoms, add(x, [-j for j in y]), u*v+dot)
                L = (ap+am)/2-ax-ay+base
                D = (kp.log()+km.log())/2-kx.log()-ky.log()+z.log()
                assert D > 0 and L > 0, (form, x, y, t, L, D)
                if t == 16:
                    worst = worst.max(abs(D/L-1))
                counts['mixed heat'] += 1
    print('Largest relative discrepancy at t=16', worst.str(9))
    assert worst < arb('1e-4')
    return counts


if __name__ == "__main__":
    print(dict(test_formal()))
    print(dict(test_heat()))
