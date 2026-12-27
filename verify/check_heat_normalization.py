"""Compare the absolute Gaussian and Haar heat formulas in su-projections.

Run python verify/check_heat_normalization.py. Requires python-flint and
the dependencies of check_radial_values.py. The two series are enclosed
separately, including both infinite tails. No fit of a scale factor,
comparison with a value at the origin or numerical differentiation.
"""
from collections import defaultdict
from math import factorial, prod

from flint import arb, ctx, fmpq as Q

from check_radial_values import characters, spectral_turns


def gamma(n, T):
    """Covolume, Gaussian transform, Weyl denominator and spectral shift."""
    pi = arb.pi()
    N = n*(n-1)//2
    return ((pi/T).sqrt()**(n-1) * (2*pi/T)**N *
            prod(factorial(k) for k in range(n)) / arb(n).sqrt() *
            (-pi**2*n*(n*n-1)/(12*T)).exp())


def derivative(p, r, T):
    """Polynomial multiplying exp(-T*x^2) in derivative r of x^p exp(-T*x^2)."""
    a = [arb(0)]*p + [arb(1)]
    for _ in range(r):
        b = [arb(0)]*(len(a)+1)
        for i, v in enumerate(a):
            if i:
                b[i-1] += i*v
            b[i+1] -= 2*T*v
        a = b
    return a


def column(y, r, powers, T, M):
    """Tabulate one column and bounds for the sums of its maximum norm."""
    a = [derivative(p, r, T) for p in powers]
    tab = {}
    finite = arb(0)
    for k in range(-M, M+1):
        x = arb(y+k)
        w = (-T*x*x).exp()
        row = []
        for poly in a:
            v = arb(0)
            for z in reversed(poly):
                v = v*x+z
            row.append(w*v)
        tab[k] = row
        # A sum also bounds the max. This avoids ordering overlapping balls.
        finite += sum(abs(v) for v in row)
    # For |k| = q > M >= |y|, each entry is bounded by
    # C (1+q+|y|)^d exp(-T(q-|y|)^2). Successive ratios decrease.
    c = sum(abs(v) for poly in a for v in poly)
    d = max(powers)+r
    b = arb(abs(y))
    q = M+1
    assert M >= abs(y)
    ratio = ((2+q+b)/(1+q+b))**d * (-T*(2*(q-b)+1)).exp()
    assert ratio < 1
    tail = 2*c*(1+q+b)**d * (-T*(q-b)**2).exp()/(1-ratio)
    return tab, finite+tail, tail


def gaussian(y, winding, T, *, mark=False, advance=None, column_deriv=None,
             target="1e-62", max_cut=24):
    """Coefficient of P_y. Descending powers and differences as in Appendix C.

    Optionally differentiate a single column, mark the last distinct
    point, or raise a row power by two. These operations keep the
    denominator fixed. For a whole cluster moving together, only its
    highest derivative column contributes to the numerator derivative.
    """
    n = len(y)
    powers = list(reversed(range(n)))
    if advance is not None:
        assert advance in (0, 1)
        powers[advance] += 2
    denominator = arb(1)
    orders = []
    for j, u in enumerate(y):
        r = 0
        for v in y[j+1:]:
            a = u-v
            if a.denom() == 1:
                r += 1
                denominator *= arb.pi()*(-1 if int(a.numer()) % 2 else 1)
            else:
                denominator *= arb(a).sin_pi()
        denominator *= factorial(r)
        orders.append(r)
    assert not denominator.contains(0)
    if mark:
        assert column_deriv is None
        assert all((u-y[-1]).denom() != 1 for u in y[:-1])
        column_deriv = n-1
    if column_deriv is not None:
        assert 0 <= column_deriv < n
        orders[column_deriv] += 1
    scale = (-1)**((n-1)*abs(winding))/denominator
    # Bound the union of the n omitted tails by the Leibniz expansion.
    # Dropping the total-winding constraint here only enlarges the bound.
    for M in range(5, max_cut+1):
        data = [column(v, r, powers, T, M) for v, r in zip(y, orders)]
        tail = factorial(n)*sum(
            a[2]*prod(b[1] for j, b in enumerate(data) if i != j)
            for i, a in enumerate(data)
        )
        if abs(scale)*tail < arb(target):
            break
    else:
        raise ArithmeticError("Gaussian tail")
    # Expand the determinant one column at a time. A state records the
    # selected rows and the sum of lift indices. Count inversions as rows
    # are appended, with row zero carrying the highest power.
    states = {(0, 0): arb(1)}
    for j, (tab, _, _) in enumerate(data):
        next_states = defaultdict(arb)
        budget = (n-1-j)*M
        for (mask, h), val in states.items():
            for k, entries in tab.items():
                if abs(h+k-winding) > budget:
                    continue
                for i, z in enumerate(entries):
                    if mask & (1 << i):
                        continue
                    parity = (mask >> (i+1)).bit_count() % 2
                    next_states[mask | (1 << i), h+k] += val*(-z if parity else z)
        states = next_states
    total = states[(1 << n)-1, winding]
    return scale*(total + arb(0, tail)), M


def compare(y, k, T, cut):
    n = len(y)
    center = (sum(y)+k)/n
    turns = [arb(v-center+(k if i == 0 else 0)) for i, v in enumerate(y)]
    a, M = gaussian(y, k, T)
    heat = spectral_turns(cut, turns)
    from_lifts = a*(T*n*arb(center)**2).exp()/gamma(n, T)
    assert heat > 0 and from_lifts > 0
    residual = from_lifts-heat
    assert residual.contains(0) and abs(residual) < arb("1e-35"), (y, k, heat, from_lifts)
    print(f"n={n} k={k:2} M={M:2} value={heat.str(16)} difference={residual.str(3)}")
    return from_lifts


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    ctx.prec = 384
    cases = 0
    for n, t_inv in ((2, 2), (3, 4), (4, 6), (5, 8), (6, 10)):
        T = arb(t_inv)
        cut = characters(n, arb.pi()**2/T, arb("1e-47"))
        z = [Q(0)]*n
        checks = [
            (z, 0), (z, 1), (z, -1),
            ([Q(i, n+3) for i in range(n)], 0),
            ([Q(1), Q(-1)]+z[2:], 0),
            ([Q((i % 2), 3) for i in range(n)], -1),
        ]
        # Include all the inner projections and the middle equality case.
        checks += [(z[1:]+[Q(j, n-1)], j) for j in range(1, n-1)]
        for y, k in checks:
            compare(y, k, T, cut)
            cases += 1
    # Two points on the same strict interior ray. Their common scalar has
    # already been fixed by the Poisson formula.
    T = 2*arb.pi()**2/3
    cut = characters(4, arb(3)/2, arb("1e-65"))
    values = [compare([s*Q(i, 16) for i in (-1, 11, -5, -5)], 0, T, cut)
              for s in (Q(199, 200), Q(999, 1000))]
    assert 0 < values[0] < values[1]
    print(f"{cases+2} absolute comparisons with both tails, including the SU(4) rise")


if __name__ == "__main__":
    main()
