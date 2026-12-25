"""Exact partition tests and full-series heat checks for price-quotients.tex.

From the repository root run python verify/check_price_quotients.py.
Uses Python 3.12 and python-flint 0.9.0.
"""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from math import factorial, prod

from flint import arb, ctx


def family(labels, modulus):
    """Each site carries a nonzero character of (Z/modulus)^rank."""
    n = len(labels)
    full = (1 << n)-1
    scores = range(len(labels[0]))
    allowed = {0}
    atoms = []
    for mask in range(1, full+1):
        if all(sum(labels[i][j] for i in range(n) if mask >> i & 1)
               % modulus == 0 for j in scores):
            allowed.add(mask)
            if not any((a & mask) == a for a in atoms):
                atoms.append(mask)
    return full, allowed, atoms


def parts(mask, choices):
    if not mask:
        yield ()
        return
    bit = mask & -mask
    for a in choices:
        if bit & a and a & mask == a:
            for p in parts(mask ^ a, choices):
                yield (a,)+p


def connected(rows):
    if not rows:
        return True
    reached = rows[0]
    for _ in rows:
        for a in rows:
            if reached & a:
                reached |= a
    return all(a & reached for a in rows)


def components(rows):
    left = list(rows)
    while left:
        part = [left.pop()]
        for a in part:
            for b in left.copy():
                if a & b:
                    left.remove(b)
                    part.append(b)
        yield part


def check_family(labels, modulus, count):
    full, allowed, atoms = family(labels, modulus)
    if full not in allowed:
        return
    count['labelings'] += 1

    @cache
    def coeff(mask):
        return sum((-1)**(len(p)-1)*factorial(len(p)-1)
                   for p in parts(mask, allowed))

    assert sum(prod(coeff(a) for a in p) for p in parts(full, allowed)) == 1
    if not connected(atoms):
        assert coeff(full) == 0
        count['disconnected'] += 1
        return
    count['connected'] += 1
    if not coeff(full):
        count['connected with zero coefficient'] += 1
    decomps = list(parts(full, atoms))
    if len(decomps) < 2:
        return
    count['ambiguous'] += 1
    count['max partitions'] = max(count['max partitions'], len(decomps))
    for i, first in enumerate(decomps):
        for second in decomps[:i]:
            for comp in components(first+second):
                assert len(comp) >= 2
                for j in range(len(comp)):
                    assert connected(comp[:j]+comp[j+1:])
                    count['deletions'] += 1

    # Minimum vertex cost by shortest paths, independently of the
    # odd/even completion proof. Include site and scalar phase marks.
    n = len(labels)
    k = len(atoms)
    marks = []
    for j in range(n):
        marks.append(tuple(i for i, a in enumerate(atoms) if a >> j & 1))
    for seed in (1, 11, 19, 101):
        residues = [(seed*(i+3)**3+i*i) % 13 for i in range(n)]
        if sum(residues) % 13:
            m = tuple(i for i, a in enumerate(atoms)
                      if sum(x for j, x in enumerate(residues) if a >> j & 1) % 13)
            assert m
            marks.append(m)
    weights = [1+((17*j*j+7*j+n) % 13) for j in range(n)]
    total = sum(weights)
    w = [sum(v for j, v in enumerate(weights) if a >> j & 1) for a in atoms]
    d = [[w[j] if a & b and i != j else (0 if i == j else 3*total)
          for j, b in enumerate(atoms)] for i, a in enumerate(atoms)]
    for h in range(k):
        for i in range(k):
            if d[i][h] < total:
                for j in range(k):
                    d[i][j] = min(d[i][j], d[i][h]+d[h][j])
    for a in marks:
        for b in marks:
            assert min(w[i]+d[i][j] for i in a for j in b) <= total
            count['mark comparisons'] += 1


def partitions():
    count = Counter()
    for modulus, rank, top in ((2, 1, 8), (2, 2, 8), (2, 3, 8),
                               (3, 1, 9), (3, 2, 7), (4, 1, 8),
                               (5, 1, 8), (6, 1, 8)):
        choices = list(product(range(modulus), repeat=rank))[1:]
        for n in range(2, top+1):
            for x in combinations_with_replacement(choices, n):
                if all(sum(col) % modulus == 0 for col in zip(*x)):
                    check_family(x, modulus, count)
    return count


def site(u, t, circle):
    """Heat at scalar part u=cos(theta) and its two parity sums.

    The odd sum changes sign at the antipode. The even sum here
    excludes the constant. SU(2) uses -tr(XY), circle length 2*pi.
    """
    assert abs(u) < arb(11)/10
    a, b = arb(1), u if circle else 2*u
    odd, even = arb(0), arb(0)
    for j in range(1, 31):
        term = 2*b*(-t*j*j).exp() if circle else (j+1)*b*(-t*j*(j+2)/2).exp()
        if j % 2:
            odd += term
        else:
            even += term
        a, b = b, 2*u*b-a
    # |character| <= dimension. Both absolute tails bounded by
    # sum (j+1)^2 exp(-t*j^2/2) from j=31 onward.
    ratio = 4*(-t*63/2).exp()
    assert ratio < 1
    err = arb(0, 32**2*(-t*31**2/2).exp()/(1-ratio))
    return even+err, odd+err


def pair(labels, angles, t, circle):
    """Direct central average alongside the sum over atomic supports."""
    full, _, atoms = family(labels, 2)
    assert connected(atoms)
    assert all(any(a >> j & 1 for a in atoms) for j in range(len(labels)))
    # All labels are nonzero. A one-site atom must have a positive
    # even label. A many-site atom consists entirely of odd labels.
    even, odd = zip(*(site(u, t, circle and j == 0) for j, u in enumerate(angles)))
    result = arb(0)
    rank = len(labels[0])
    for g in product(range(2), repeat=rank):
        signs = [(-1)**sum(a*b for a, b in zip(col, g)) for col in labels]
        result += prod(1+e+s*o for e, o, s in zip(even, odd, signs))
    leading = sum(even)+sum(prod(v for j, v in enumerate(odd) if mask >> j & 1)
                            for mask in atoms)
    return result/(1 << rank), leading


def examples(n):
    # Unit quaternions with u,v scalar parts. Opposite or
    # orthogonal rotation axes give the specified inner products.
    a, b = arb(3)/5, arb(5)/13
    dot = arb(4*12)/(5*13)
    one = [arb(1)]*n
    yield "separate", [a]+one[1:], one[1:]+[b], [arb(0)]*n
    yield "noncommuting", one[:-1]+[a], one[:-1]+[b], [arb(0)]*n
    yield "all", [a]*n, [b]*n, [dot]+[(-1)**i*dot for i in range(1, n)]
    yield "central", [-arb(1)]+one[1:], one[1:]+[-arb(1)], [arb(0)]*n
    h = arb(2)**-20
    yield "small", [(1-h*h)/(1+h*h)]+one[1:], one[1:]+[b], [arb(0)]*n


def heat_checks():
    ctx.prec = 720
    count = Counter()
    for circle in (False, True):
        worst = arb(0)
        for col in [[1, 1], [1, 1, 1, 1], [1]*6, [1, 2, 3],
                    [1, 1, 2, 2, 3, 3], [1, 2, 3, 4, 5, 6, 7],
                    [1, 2, 4, 8, 16, 31], [1, 2, 4, 8, 16, 32, 64, 127]]:
            n = len(col)
            k = max(col).bit_length()
            labels = [tuple(j >> r & 1 for r in range(k)) for j in col]
            one = [arb(1)]*n
            for t in map(arb, [3, 6, 12]):
                z, f0 = pair(labels, one, t, circle)
                for name, x, y, dots in examples(n):
                    u, fx = pair(labels, x, t, circle)
                    v, fy = pair(labels, y, t, circle)
                    p, fp = pair(labels, [a*b-c for a, b, c in zip(x, y, dots)], t, circle)
                    q, fq = pair(labels, [a*b+c for a, b, c in zip(x, y, dots)], t, circle)
                    leading = (fp+fq)/2-fx-fy+f0
                    defect = (p.log()+q.log())/2-u.log()-v.log()+z.log()
                    assert defect > 0 and leading > 0, (name, col, circle, t, defect, leading)
                    rel = abs(defect/leading-1)
                    if not circle and name == 'separate' and col[-1] in (31, 127) and t == 12:
                        term = 4**n*(-3*t*n/2).exp()*(1-x[0])*(1-y[-1])
                        print('Full odd list', n, 'relative discrepancy', (defect/term-1).str(9))
                        assert abs(defect/term-1) < arb('1e-14')
                    if t == 12:
                        assert rel < arb('1e-3'), (name, col, circle, t, rel)
                        worst = worst.max(rel)
                    count['circle' if circle else 'semisimple'] += 1
        print('Circle included', circle, 'largest relative error at t=12', worst.str(9))
    return count


if __name__ == "__main__":
    print(dict(partitions()))
    print(dict(heat_checks()))
