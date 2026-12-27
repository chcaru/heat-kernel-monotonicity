"""A two-term test of the onset and width formulas in short-rises.

Run python verify/check_ray_schedule.py from the repository root.
The finite signs use the Gaussian determinant and a bound on all
omitted terms. No asymptotic remainder is used in the numerical test.
"""
from flint import arb, ctx, fmpq as Q

from check_edge_persistence import slope_and_derivative
from check_short_rises import rational_below

EDGES = ((4, 1), (5, 1), (6, 2), (8, 3))
SCALES = (10000, 1000000)
POWERS = (2, 3, 4)


def data(n, j):
    m = n - 1
    assert 0 < 2*j < m
    p = Q(j, m)
    pi = arb.pi()
    h = pi*(pi*p).cot() - 1/p + 1/(1-p)
    a = m*h
    b = n*m*h*h/(4*pi**2)
    alpha = a/b
    ell = j*(m-j)
    kappa = 4*pi**4*ell**2/(m*m*(m*m-1))
    L = m*pi**2/(pi*p).sin()**2 - (m-j)/p**2 - j/(1-p)**2
    G = ell*(1/(1-p)**2-1/p**2)/(2*pi**2*a)
    S0 = G + m*(n*n-2+2*ell)/(2*pi**2*ell)
    S1 = G + 2*L/(alpha*a)
    assert S0 > 0 and S1 > 0
    return p, a, b, alpha, kappa, S0, S1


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
        T = (base + (base**2 + 4*kappa*v/(a*u)).sqrt())/2
        R = base/T
        phi = ((1-R)*S0 + R*S1)/(2-R)
        left = T-phi*T**2
        right = left+2*T**3
        assert 0 < R < 1 and 0 < left < right < T
        lo, dl = slope_and_derivative(turns, j, 1-v, left)
        hi, dh = slope_and_derivative(turns, j, 1-v, right)
        assert lo < 0 < hi and dl > 0 and dh > 0, (n, j, den, power, lo, hi)
        print(n, j, den, power, "T", T.str(10), "Phi", phi.str(9),
              "onset signs", lo.str(7), hi.str(7), flush=True)
    # The leading optimizer is d=t. Test the width on that particular ray,
    # without optimizing over directions or assuming a unique minimum.
    t = alpha*u
    w = b*t**3/(2*kappa)
    v0, v1 = (rational_below(w*(1+(S0+S1)*t+sgn*8*t**2)) for sgn in (-1, 1))
    assert 0 < v0 < v1 < 1
    far = slope_and_derivative(turns, j, 1-v1, t)[0]
    near = slope_and_derivative(turns, j, 1-v0, t)[0]
    assert far < 0 < near, (n, j, den, far, near)
    print(n, j, den, "t", t.str(10), "width signs", far.str(7), near.str(7), flush=True)


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    ctx.prec = 1792
    count = 0
    for n, j in EDGES:
        for den in SCALES:
            check(n, j, den)
            count += 1
    print(count*len(POWERS), "onset sign changes and", count,
          "width sign changes, including Gaussian tails")


if __name__ == "__main__":
    main()
