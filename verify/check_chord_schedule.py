"""Check endpoint comparisons by direct subtraction of heat-kernel values.

Run python verify/check_chord_schedule.py. The Gaussian determinant is
evaluated twice, with different collision patterns. Both evaluations
use the same overall normalization and include their own tail bounds.
No radial derivative is used to infer an endpoint comparison.
"""

from flint import arb, ctx, fmpq as Q

from check_heat_normalization import gaussian
from check_ray_schedule import EDGES, POWERS, SCALES, data
from check_short_rises import rational_below


def gain(turns, j, v, t):
    """Log of the ratio between the endpoint and the earlier radius."""
    T = arb.pi()**2/t
    target = (-len(turns)*T).exp()*arb("1e-115")

    def value(r):
        y = [x*r + (i < j) for i, x in enumerate(turns)]
        assert sum(y) == j and all(abs(a) < 1 for a in y)
        assert len(set(y)) == (2 if r == 1 else 3)
        f, _ = gaussian(y, -j, T, target=target)
        assert f > 0
        return f

    assert 0 < v < 1
    return (value(Q(1))/value(1-v)).log()


def check(n, j, den):
    p, a, b, alpha, kappa, S0, S1 = data(n, j)
    u = Q(1, den)
    D = p-u
    z = (j+D)/n
    turns = [z-1]*j + [z]*(n-1-j) + [z-D]
    assert 0 < D < 1 and sum(turns) == 0 and max(turns)-min(turns) == 1
    for power in POWERS:
        v = u**power
        base = alpha*u/2
        T = (base + (base**2 + 2*kappa*v/(a*u)).sqrt())/2
        R = base/T
        phi = ((1-R)*S0 + R*S1)/(2-R)
        L = T-phi*T**2
        lo = gain(turns, j, v, L-2*T**3)/(a*u*v)
        hi = gain(turns, j, v, L+2*T**3)/(a*u*v)
        assert 0 < L-2*T**3 < L+2*T**3 < T
        assert lo < 0 < hi, (n, j, den, power, lo, hi)
        print(n, j, den, power, "sigma", T.str(10), "normalized gains",
              lo.str(7), hi.str(7), flush=True)
    t = alpha*u
    w = b*t**3/kappa
    short, long = (rational_below(w*(1+(S0+S1)*t+sgn*8*t**2)) for sgn in (-1, 1))
    assert 0 < short < long < 1
    near = gain(turns, j, short, t)
    far = gain(turns, j, long, t)
    assert far < 0 < near, (n, j, den, far, near)
    print(n, j, den, "t", t.str(10), "width gains", far.str(7), near.str(7), flush=True)


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    ctx.prec = 1792
    count = 0
    for n, j in EDGES:
        for den in SCALES:
            check(n, j, den)
            count += 1
    print(count*len(POWERS), "onset and", count,
          "width sign changes by endpoint comparison, including both tails")


if __name__ == "__main__":
    main()
