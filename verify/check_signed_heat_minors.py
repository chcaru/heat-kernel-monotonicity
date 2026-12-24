"""Check signed heat minors by direct differentiation of a finite lift.

Python 3.12, python-flint 0.9.0. The ball arithmetic covers the finite
Gaussian truncation, not its omitted tails. No factorization or
interlacing data is used in the coefficient calculation.
"""
from collections import Counter
from itertools import combinations, product

from flint import acb, acb_mat, arb, arb_mat, ctx


def lift(n, time, radius, wanted):
    t, d = arb(time), 1/arb(n-1)
    width = n*radius
    samples = 2*width+1
    assert max(map(abs, wanted)) <= width
    rows = {}
    for j in range(-radius, radius+1):
        # The n-1 equal labels give triangular Taylor rows at zero.
        # The last two rows are value and exact spatial derivative at d.
        block = []
        for i in range(n-1):
            v = [((-1)**(j*(n-1)))*(-t*j*j).exp()]
            for u in range(1, i+1):
                v.append(v[-1]*(-2*t*j)/u)
            row = []
            for _ in range(n):
                row.append(v[-1])
                v = [j*x+y for x, y in zip(v, [0]+v)]
            block.append(row)
        x = j+d
        w = ((-1)**(j*(n-1)))*(-t*x*x).exp()
        value = [w*x**k for k in range(n)]
        diff = [k*b-2*t*x*a for k, (a, b) in enumerate(zip(value, [0]+value))]
        rows[j] = acb_mat(block+[value, diff])

    a = {i: arb(0) for i in wanted}
    b = a.copy()
    for r in range(width+1):
        z = acb(arb(2*r+1)/samples).exp_pi_i()
        m = rows[0]
        for j in range(1, radius+1):
            m = m+z**j*rows[j]+z**(-j)*rows[-j]
        data = m.tolist()
        f = acb_mat(data[:-1]).det()
        df = acb_mat(data[:-2]+[data[-1]]).det()
        for k in wanted:
            phase = z**(-k)*(1 if r == width else 2)
            a[k] += (f*phase).real
            b[k] += (df*phase).real
    # The common DFT normalization cancels.
    p = {i-1: a[i]/a[1] for i in wanted}
    f = {i-1: (p[i-1]*b[1]-b[i])/a[1] for i in wanted}
    assert f[0].contains(0)
    f[0] = arb(0)
    assert all(x > 0 for x in p.values())
    assert all(k == 0 or x*k > 0 for k, x in f.items())
    return p, f


def check(n, t):
    ctx.prec = 850+65*t+10*n
    sites, columns = range(-2, 2), range(-4, 4)
    wanted = sorted({j-i+1 for i in sites for j in columns})
    p, f = lift(n, t, 7, wanted)
    p2, f2 = lift(n, t, 9, wanted)
    # For both truncations, require relative agreement to 26 digits.
    for x, y in ((p, p2), (f, f2)):
        for i in x:
            if i == 0 and x is f:
                continue
            assert abs(x[i]/y[i]-1) < arb("1e-26"), (n, t, i, x[i], y[i])
    counts = Counter()
    for multiplicity in product(range(3), repeat=len(sites)):
        if 2 not in multiplicity:
            continue
        rows = [(i, k) for i, v in zip(sites, multiplicity) for k in range(v)]
        for cols in combinations(columns, len(rows)):
            for pair in ((p, f), (p2, f2)):
                block = arb_mat([[pair[k][j-i] for j in cols] for i, k in rows])
                assert block.det() > 0, (n, t, rows, cols, block.det())
            counts[len(rows)] += 1
    print("n", n, "T", t, "positive signed minors by order", dict(sorted(counts.items())), flush=True)
    return sum(counts.values())


if __name__ == "__main__":
    cases = [(4, 2), (4, 7), (4, 20), (5, 5), (6, 12), (7, 9), (8, 25), (10, 18)]
    print(sum(check(n, t) for n, t in cases), "signed minors")
