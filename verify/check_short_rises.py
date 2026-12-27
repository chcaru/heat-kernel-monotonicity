"""Enclose actual short-time rises at singular endpoints of SU(n).

Run python verify/check_short_rises.py from the repository root.
This tests rational rays extremely close to the asymptotic construction
of short-rises. Every reported inequality includes the Gaussian tails.
Signs at two interior radii imply existence of an intervening stationary
point, without claiming uniqueness at the tested times.
"""
from itertools import combinations

from flint import arb, ctx, fmpq as Q

from check_heat_normalization import gaussian


def rational_below(x):
    """Choose an exact rational slightly below a positive ball."""
    d = 10**60
    i = (x*d).floor().unique_fmpz()
    if i is None:
        raise ArithmeticError("increase precision to round the construction")
    q = Q(i, d)
    assert 0 < x-q < arb("1e-60")
    return q


def value_and_slope(turns, m, r, T):
    """Log of a common multiple of the heat and its derivative in r.

    Add a turn to the lower extreme so the winding is -1. Keep the
    column clusters exactly coincident. On the wall the gradient is
    permutation invariant within each cluster, so the projected velocity
    gives the same derivative, including for the splitting direction.
    """
    y = [r*x for x in turns]
    y[m-1] += 1
    assert sum(y) == 1
    groups = {}
    for i, a in enumerate(y):
        groups.setdefault(a, []).append(i)
    assert len(groups) == (2 if r == 1 else 3)
    v = [Q(0)]*len(y)
    for g in groups.values():
        average = sum(turns[i] for i in g)/len(g)
        for i in g:
            v[i] = average
    assert sum(v) == 0
    # The Gaussian is exponentially small. Bound the error in the
    # coefficient itself before any division by a small ball.
    target = (-2*T).exp()*arb("1e-90")
    f, _ = gaussian(y, -1, T, target=target)
    assert f > 0
    # The derivative of every column except the first in a cluster
    # duplicates a column of the same determinant of sums.
    df = arb(0)
    for g in groups.values():
        i = g[0]
        df += v[i]*gaussian(y, -1, T, column_deriv=i, target=target)[0]
    slope = df/f
    for i, j in combinations(range(len(y)), 2):
        if y[i] != y[j]:
            z = arb(y[i]-y[j])
            slope -= arb.pi()*(v[i]-v[j])*z.cos_pi()/z.sin_pi()
    return f.log(), slope


def check(n, m, invtime):
    t = Q(1, invtime)
    pi = arb.pi()
    T = pi**2/t
    h = pi*(pi/m).cot() - m + Q(m, m-1)
    b = t*m*h/(4*pi**2)
    middle = rational_below(b)
    top = (1-(n-m)*middle)/m
    turns = [top]*(m-1)+[top-1]+[middle]*(n-m)
    assert sum(turns) == 0 and top-1 < middle < top
    slope = n*m*(n-m)*h**2/(8*pi**2)
    kappa = 4*pi**4*(m-1)**2/(m*m*(m*m-1))
    width = slope*t**3/kappa
    gain = slope**2*t**4/(2*kappa)
    w = rational_below(width)
    assert 0 < w < Q(1, 10)
    val, d = value_and_slope(turns, m, Q(1), T)
    # Two rational points either side of the predicted minimum.
    e = Q(6, invtime)
    left, right = 1-w*(1+e), 1-w*(1-e)
    a, da = value_and_slope(turns, m, left, T)
    c, dc = value_and_slope(turns, m, right, T)
    assert 0 < left < right < 1 and da < 0 < dc < d
    assert val > a and val > c
    relative_slope = d/(t*slope)
    sampled_gain = (val-c)/gain
    assert abs(relative_slope-1) < 2*t
    assert abs(sampled_gain-1) < 6*t
    print(n, m, invtime, "endpoint slope / prediction", relative_slope.str(12),
          "sampled gain / prediction", sampled_gain.str(12),
          "interior slopes", da.str(5), dc.str(5))


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    ctx.prec = 1024
    count = 0
    for n, m in [(4, 3), (6, 3), (6, 5), (8, 4), (8, 6)]:
        for invtime in (100, 500, 2500):
            check(n, m, invtime)
            count += 1
    print(count, "stationary-point brackets and positive rises with both tails")


if __name__ == "__main__":
    main()
