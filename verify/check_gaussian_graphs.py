"""Independent formal checks of the correlation terms in gaussian-heat.tex.

Solve an exponential family moment system by series inversion and evaluate
its entropy. Use rational product measures for exact regression tests and
true lattice moments with tails for a second check. Only the comparison
routine on the other side uses graphs. Requires python-flint.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod

from flint import arb, ctx, fmpq

ctx.prec = 384


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def multiply(a, b):
    bt = list(zip(*b))
    return [[dot(row, col) for col in bt] for row in a]


def inverse_moments(caps, r, order, moments=None):
    """Coefficients along I + tR, no graph assumptions in this solver.

    Fit E[XX'] using exponential tilts of independent symmetric unit-variance
    variables. Diagonal statistics are X_i^2 - 1, and off-diagonal ones X_i X_j.
    For the finite fixtures X_i takes 0 and +/-caps[i]. With lattice moments
    supplied, replace expectation by exact-to-order polynomial integration.
    """
    d = len(caps)
    stats = list(combinations_with_replacement(range(d), 2))
    target = [r[i][j] for i, j in stats]
    if moments is None:
        # Tensor grid. A real finite product test, not a lattice Gaussian.
        prob = []
        values = []
        for x in product(*[(-a, 0, a) for a in caps]):
            p = prod(fmpq(1, 2*a*a) if v else 1-fmpq(1, a*a)
                     for v, a in zip(x, caps))
            prob.append(p)
            values.append([x[i]*x[j] - (i == j) for i, j in stats])
        var = [caps[i]**2-1 if i == j else 1 for i, j in stats]
        one = [fmpq(1)] * len(values)

        def extend(k, logs, weights):
            return [sum(j * logs[j][i] * weights[k-j][i]
                        for j in range(1, k)) * fmpq(1, k)
                    for i in range(len(values))]

        def integrate(w):
            p = [a*b for a, b in zip(w, prob)]
            return dot(w, prob), [dot(p, col) for col in zip(*values)]

        def correct(w, lam):
            term = [dot(lam, v) for v in values]
            return term, [a+b for a, b in zip(w, term)]
    else:
        # A sparse polynomial in the standardized independent variables.
        zero = (0,) * d
        exps = [tuple((i == a)+(j == a) for a in range(d)) for i, j in stats]
        var = [moments[i][2]-1 if i == j else 1 for i, j in stats]
        one = {zero: arb(1)}

        def extend(k, logs, weights):
            ans = {}
            for j in range(1, k):
                for a, u in logs[j].items():
                    c = u*j/k
                    for b, v in weights[k-j].items():
                        exp = tuple(i+j0 for i, j0 in zip(a, b))
                        ans[exp] = ans.get(exp, 0) + c*v
            return ans

        @lru_cache(None)
        def moment(p):
            if any(k % 2 for k in p):
                return arb(0)
            return prod(moments[i][k//2] for i, k in enumerate(p))

        def integrate(w):
            mass = sum((v*moment(p) for p, v in w.items()), arb(0))
            means = []
            for (i, j), b in zip(stats, exps):
                val = sum((v*moment(tuple(k+l for k, l in zip(p, b)))
                           for p, v in w.items()), arb(0))
                means.append(val-mass if i == j else val)
            return mass, means

        def correct(w, lam):
            term = dict(zip(exps, lam))
            term[zero] = -sum(v for v, (i, j) in zip(lam, stats) if i == j)
            for p, v in term.items():
                w[p] = w.get(p, 0) + v
            return term, w

    weights = [one]
    logs = [None]
    mass = 1
    power = r
    ans = [0, 0]
    for k in range(1, order):
        # k w_k = sum_j j l_j w_(k-j), first omitting j=k.
        base = extend(k, logs, weights)
        _, means = integrate(base)
        lam = [(mass*t-u)/v for t, u, v in zip(target, means, var)]
        logterm, w = correct(base, lam)
        logs.append(logterm)
        weights.append(w)
        mass, _ = integrate(w)
        # Derivative of the divergence to the base product, by duality,
        # is the dot product of the tilt and the requested moment velocity.
        power = multiply(power, r)
        g = fmpq((-1)**(k+1) * sum(power[i][i] for i in range(d)), 2*(k+1))
        ans.append(g - dot(lam, target)/(k+1))
    return ans


def full_support(caps, r, order, moments=None):
    """Inclusion-exclusion over coordinate subsets removes missing vertices."""
    d = len(caps)
    ans = [0] * (order + 1)
    for k in range(2, d+1):
        for ids in combinations(range(d), k):
            x = [caps[i] for i in ids]
            t = [[r[i][j] for j in ids] for i in ids]
            m = None if moments is None else [moments[i] for i in ids]
            row = inverse_moments(x, t, order, m)
            ans = [a+(-1)**(d-k)*b for a, b in zip(ans, row)]
    return ans


@lru_cache(None)
def graphs(d):
    """Enumerate four-regular multigraphs passing every cut."""
    edges = list(combinations(range(d), 2))
    ok = []
    rejected = []

    def visit(i, remaining, powers):
        if i == len(edges):
            if sum(remaining):
                return
            for mask in range(1, 1 << (d-1)):
                cut = sum(a for (u, v), a in zip(edges, powers)
                          if ((mask >> u) ^ (mask >> v)) & 1)
                if cut < 4:
                    rejected.append(powers)
                    return
            ok.append(powers)
            return
        u, v = edges[i]
        if any(remaining[:u]):
            return
        for a in range(1 + min(remaining[u], remaining[v])):
            left = remaining.copy()
            left[u] -= a
            left[v] -= a
            visit(i+1, left, powers+[a])

    visit(0, [4]*d, [])
    return ok, rejected


def leading(r, excess):
    d = len(r)
    ok, _ = graphs(d)
    x = [r[i][j] for i, j in combinations(range(d), 2)]
    return prod(excess)*sum(prod(fmpq(v**a, factorial(a))
                                 for v, a in zip(x, powers)) for powers in ok)


def lattice_moments(q, order):
    """Raw moments through 2*order with an explicit two-sided tail."""
    n = 12
    weights = [(-arb(q)*x*x/2).exp() for x in range(1, n)]
    raw = []
    for i in range(order+1):
        v = arb(i == 0) + 2*sum(w*x**(2*i) for x, w in enumerate(weights, 1))
        lead = 2*n**(2*i)*(-arb(q)*n*n/2).exp()
        ratio = (1+arb(1)/n)**(2*i)*(-arb(q)*(2*n+1)/2).exp()
        assert ratio < 1
        raw.append(v + arb(0, lead/(1-ratio)))
    variance = raw[1]/raw[0]
    return [v/raw[0]/variance**i for i, v in enumerate(raw)]


def run():
    for d in range(2, 6):
        caps = list(range(2, d+2))
        excess = [c*c - 3 for c in caps]
        ok, rejected = graphs(d)
        print(d, "vertices,", len(ok), "admitted,", len(rejected), "excluded.")
        for j in range(5):
            r = [[0]*d for _ in range(d)]
            for a, b in combinations(range(d), 2):
                v = [1, 1 + a*d + b, (-1)**((a+1)*b)*(b-a),
                     int(b-a == 1), int(b-a in (1, d-1))][j]
                r[a][b] = r[b][a] = v
            vals = full_support(caps, r, 2*d)
            assert all(v == 0 for v in vals[:-1])
            assert vals[-1] == leading(r, excess)
    print("20 exact polynomial comparisons passed.")
    for d in (2, 3, 4, 5):
        m = [lattice_moments(q, 2*d) for q in range(4, 4+d)]
        r = [[(i+j+1) if i != j else 0 for j in range(d)] for i in range(d)]
        vals = full_support([None]*d, r, 2*d, m)
        pred = leading(r, [w[2]-3 for w in m])
        assert pred > 0
        for u in vals[2:-1]+[vals[-1]-pred]:
            assert u.contains(0) and abs(u) < arb("1e-75"), u
        print("Lattice degree", 2*d, "full-support coefficient", vals[-1].str(13))


if __name__ == "__main__":
    run()
