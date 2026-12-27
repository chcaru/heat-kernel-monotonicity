"""Check samples of the persistence calculation in short-rises, Section 6.

Run python verify/check_edge_persistence.py. The signs and derivatives
at the listed rational points include Gaussian tail bounds. They are
examples only. The theorem and its time ranges are proved analytically.
"""

from itertools import combinations

from flint import arb, ctx, fmpq as Q

from check_heat_normalization import gaussian
from check_short_rises import rational_below

EDGES = ((4, 1), (6, 1), (6, 2), (8, 3))
SCALES = (100, 500, 2500)
WINDOW = 8
ERROR = 15


def slope_and_derivative(turns, j, r, t):
    """Compute f' and the t derivative of t^2 f' at fixed radius and ray."""
    T = arb.pi()**2/t
    # Shift the j lower entries, using the compensating winding -j.
    y = [r*a + (i < j) for i, a in enumerate(turns)]
    n = len(y)
    assert sum(y) == j and all(abs(a) < 1 for a in y)
    groups = {}
    for i, a in enumerate(y):
        groups.setdefault(a, []).append(i)
    assert len(groups) == (2 if r == 1 else 3)
    v = [Q(0)]*n
    for group in groups.values():
        avg = sum(turns[i] for i in group)/len(group)
        for i in group:
            v[i] = avg
    assert sum(v) == 0
    target = (-n*T).exp()*arb("1e-100")

    def pair(advance):
        # Radial derivative with the sine denominator held fixed.
        def term(i):
            return gaussian(y, -j, T, advance=advance, column_deriv=i, target=target)[0]

        return term(None), sum(v[g[0]]*term(g[0]) for g in groups.values())

    f, g = pair(None)
    assert f > 0
    slope = g/f
    for i, k in combinations(range(n), 2):
        if y[i] != y[k]:
            a = arb(y[i]-y[k])
            assert not a.sin_pi().contains(0)
            slope -= arb.pi()*(v[i]-v[k])*a.cos_pi()/a.sin_pi()
    # -d/dT raises one power by two. All but the two highest rows
    # then give duplicate rows, also in the radial derivative.
    f0, g0 = pair(0)
    f1, g1 = pair(1)
    # The log derivative of the sine denominator is independent of T.
    minus_mixed = ((g0+g1) - (g/f)*(f0+f1))/f
    return slope, 2*t*slope + arb.pi()**2*minus_mixed


def check(n, j, k):
    m = n-1
    assert 0 < 2*j < m
    x = Q(j, m)
    pi = arb.pi()
    h = pi*(pi*x).cot() - 1/x + 1/(1-x)
    d = Q(1, k)
    # Round only the middle turn, keeping sum zero and spread one.
    middle = rational_below(d*m*h/(4*pi**2))
    a = (j-middle)/m
    turns = [a-1]*j + [a]*(m-j) + [middle]
    assert sum(turns) == 0 and a-1 < middle < a
    b = n*m*h**2/(4*pi**2)
    kappa = 4*pi**4*(j*(m-j))**2/(m*m*(m*m-1))
    w = rational_below(d**3*b/(2*kappa))
    assert 0 < w < Q(1, 10)
    # Compare times against d/2, and test the same interior point
    # before and after the predicted onset of the endpoint rise.
    e = WINDOW*d
    assert e < Q(1, 5)
    left, right = d*(1-e)/2, d*(1+e)/2
    endpoint = []
    changes = []
    for t in (left, right):
        slope, change = slope_and_derivative(turns, j, Q(1), t)
        endpoint.append(slope/(d*b))
        changes.append(change/(d**2*b))
    assert endpoint[0] < 0 < endpoint[1], (n, j, k, endpoint)
    interior = []
    for t in (d/2, d, 2*d):
        slope, change = slope_and_derivative(turns, j, 1-w/2, t)
        interior.append(slope/(d*b))
        changes.append(change/(d**2*b))
    # At a fixed v = w/2 the leading predictions are
    # f'/(db) = 1 - d/(2t) - d^2/(4t^2) and
    # (t^2 f')_t/(d^2 b) = 2t/d - 1/2.
    assert interior[0] < 0 < interior[1] < interior[2], (n, j, k, interior)
    assert all(z > 0 for z in changes)
    expected = (Q(-1), Q(1, 4), Q(11, 16))
    predicted = (Q(1, 2)-e, Q(1, 2)+e, Q(1, 2), Q(3, 2), Q(7, 2))
    errors = [abs(a-z) for a, z in zip(interior+changes, expected+predicted, strict=True)]
    assert all(z < ERROR*d for z in errors)
    print(n, j, k, "endpoint", *(x.str(7) for x in endpoint),
          "interior", *(x.str(7) for x in interior),
          "positive time derivatives", *(z.str(6) for z in changes),
          f"all prediction errors below {ERROR}d", flush=True)


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    ctx.prec = 1024
    count = 0
    for n, j in EDGES:
        for k in SCALES:
            check(n, j, k)
            count += 1
    print(count, "endpoint sign changes and", 5*count,
          "positive time derivatives of the scaled slope, including both tails")


if __name__ == "__main__":
    main()
