"""Independent checks for winding-tp.tex.

Python 3.12 with python-flint 0.9.0. Enclose the full Gaussian series.
We use sine and Taylor factors only up to positive triangular operations
inside each block of derivative rows. The cyclic comparison uses generic
points, with all sine factors kept.
"""
from collections import Counter
from itertools import combinations, groupby, product
from math import factorial, comb

from flint import acb, acb_mat, arb, arb_mat, ctx


def clusters(labels):
    return [(arb(v)/16, len(list(group))) for v, group in groupby(labels)]


def jet(t, z, p, r):
    # [h^r] (z+h)^p exp(-2Tzh). The removed exp(-Th^2)
    # acts by triangular row operations with diagonal 1.
    return sum(comb(p, k)*z**(p-k)*(-2*t*z)**(r-k)/factorial(r-k)
               for k in range(min(r, p)+1))


def test(source, fixed, marks, time, cols):
    n = len(source)
    assert len(fixed) == n-1 and list(fixed) == sorted(fixed)
    assert list(source) == sorted(source)
    assert all(0 <= x < 16 for x in source + fixed)
    assert all(marks[i][0] < marks[i+1][0] for i in range(len(marks)-1))
    base = [(a, p) for a, h in clusters(source) for p in range(h)]
    labels = [(a, r, 1) for a, h in clusters(fixed) for r in range(h)]
    loc = []
    for x, count in marks:
        # x in sixteenths of a turn. D=-x/16 is reduced modulo one.
        q, d = divmod(-x, 16)
        equal = fixed.count(d)
        greater = sum(y > d for y in fixed)
        for k in range(count):
            # sin(pi*(D-y)) has a negative leading coefficient as a
            # function of x at a collision. Differentiation is in x.
            r = k+equal
            loc.append((len(labels), q, k, x))
            labels.append((arb(d)/16, r, (-1)**(greater+equal+r)))
    ctx.prec = 1200 + time*230
    t = arb(time)
    pmax = max(p for a, p in base)
    rmax = max(r for b, r, sign in labels)
    rad = 5
    while True:
        # For |l|=L>=rad+1, |l|-1<=|z|<=|l|+1. Bound both tails
        # by four times the leading majorant, using the ratio test.
        L = rad+1
        err = 4*(L+2)**pmax*(1+2*t*(L+1))**rmax*(-t*(L-1)**2).exp()
        ratio = (1+1/arb(L))**(pmax+rmax)*(-t*(2*L-1)).exp()
        if ratio < arb(1)/2 and err < arb(2)**(-ctx.prec+20):
            break
        rad += 1
    width = n*rad
    assert all(abs(c+q) <= width for idx, q, k, x in loc for c in cols)
    blocks = {}
    norm = arb(0)
    for l in range(-rad, rad+1):
        table = []
        for b, r, sign in labels:
            row = []
            for a, p in base:
                z = b-a+l
                val = sign*((-1)**((n-1)*l))*jet(t, z, p, r)*(-t*z*z).exp()
                row.append(val)
                norm += abs(val)
            table.append(row)
        blocks[l] = acb_mat(table)
    # Laurent coefficient of a product is bounded by its circle norm.
    tail = n*factorial(n)*err*(norm+err)**(n-1)
    grid = 2*width+1
    total = [[arb(0)]*len(cols) for entry in loc]
    for u in range(width+1):
        z = acb(arb(2*u+1)/grid).exp_pi_i()
        M = blocks[0]
        for l in range(1, rad+1):
            M += blocks[l]*z**l + blocks[-l]*z**(-l)
        rows = M.tolist()
        for i, (idx, q, k, x) in enumerate(loc):
            det = acb_mat(rows[:n-1]+[rows[idx]]).det()*(1 if u == width else 2)
            for j, c in enumerate(cols):
                total[i][j] += (det*z**(-c-q)).real
    matrix = [[v/grid + arb(0, tail) for v in row] for row in total]
    counts = Counter()
    for mult in product(*(range(k+1) for x, k in marks)):
        if not any(mult):
            continue
        heights = dict(zip((x for x, k in marks), mult))
        use = [i for i, (_, _, k, x) in enumerate(loc) if k < heights[x]]
        for chosen in combinations(range(len(cols)), len(use)):
            minor = arb_mat([[matrix[i][j] for j in chosen] for i in use]).det()
            assert minor > 0, (time, source, fixed, marks, mult, chosen, minor)
            counts[len(use)] += 1
    print(n, time, 'radius', rad, 'by order', dict(sorted(counts.items())), flush=True)
    return sum(counts.values())


def circle_entry(t, x, size, n, w):
    # The twist is the product of w with the determinant sign.
    # The two omitted tails have ratio <= 1/2.
    assert abs(x) < size
    L = 4
    while True:
        err = 4*(-t*(L*size)**2).exp()
        if err < arb(2)**(-ctx.prec+20):
            break
        L += 1
    assert (-t*(2*L+1)*size**2).exp() < arb(1)/2
    a = sum(((-1)**(n-1)*w)**k*(-t*(x+k*size)**2).exp() for k in range(-L, L+1))
    return a+acb(arb(0, err), arb(0, err))


def delta(x):
    v = arb(1)
    for a, b in combinations(x, 2):
        v *= (b-a).sin_pi()
    return v


def folded(src, fixed, args, t):
    n, r = len(src), len(args)
    t = arb(t)
    small = []
    for x in args:
        v = fixed+[-x]
        vals = []
        for k in range(r):
            w = acb(arb(2*k+(r-1)%2)/r).exp_pi_i()
            a = acb_mat([[circle_entry(t, y-u, 1, n, w) for u in src] for y in v])
            vals.append((a.det()/(delta(v)*delta(src)), w))
        small.append([sum(a*z**(-j) for a, z in vals).real/r for j in range(r)])
    A = arb_mat(small).det()
    u = [x+k for k in range(r) for x in src]
    v = [x+k for k in range(r) for x in fixed]+[-x for x in args]
    mat = arb_mat([[circle_entry(t, y-x, r, n*r, acb(1)).real for x in u] for y in v])
    B = mat.det()/delta([z/r for z in v])*delta([z/r for z in args])
    assert A > 0 and (B > 0 or B < 0)
    return A/B


def cyclic():
    ctx.prec = 540
    count = 0
    for n, r, t in product((2, 3, 4), (2, 3, 4, 5), (3, 8)):
        src = [arb(i)/(n+2) for i in range(n)]
        fixed = [(i+arb(1)/4)/(n+2) for i in range(n-1)]
        def sample(b):
            return [-1+(arb(i)+b)/(r+1) for i in range(r)]
        a = folded(src, fixed, sample(arb(1)/13), t)
        b = folded(src, fixed, sample(arb(4)/13), t)
        assert abs(a/b-1) < arb("1e-60"), (n, r, a, b)
        count += 1
    return count


if __name__ == "__main__":
    cols = list(range(-4, 5))
    left = [(-25, 1), (-12, 3), (-6, 2), (0, 2), (18, 1)]
    right = [(-15, 1), (-9, 1), (-7, 5), (-2, 1), (17, 1)]
    confluent = [(-10, 2), (-4, 2), (0, 5)]
    runs = [
        ([0], [], left, 2),
        ([0, 0], [0], right, 4),
        ([0, 5, 11], [6, 12], left, 4),
        ([0, 0, 0, 0], [0, 0, 0], confluent, 3),
        ([0, 1, 5, 6], [1, 2, 7], right, 6),
        ([0]*5, [0]*4, right, 9),
        ([0, 1, 1, 8, 8, 10], [0, 0, 4, 4, 10], confluent, 5),
    ]
    print(sum(test(*case, cols) for case in runs), 'full-series minors', flush=True)
    print(cyclic(), 'cyclic ratios')
