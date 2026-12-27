"""Enclose the value and both first derivatives at the flat-surface test points.

Run python verify/audit_flat_surfaces.py with python-flint 0.9.0. Direct
and reciprocal sums are evaluated separately with infinite shell bounds.
These finite tests check the analytic proof but are not inputs to it.
"""
from flint import arb, ctx, fmpq as Q


def truncate(t, b, dual):
    """For shell k=max(|i|,|j|) there are 8k vectors. Here |a|<=1/2
    and 4/5<=b<=3/2. The image displacement at 0<=x<=1/2,
    0<=y<=b/2 has max norm between (k-1)/2 and 2(k+1).
    The dual vector (i,(j-ai)/b) has max norm between k/3 and 2k.
    Include the first derivative factors and the density normalization.
    """
    pi = arb.pi()

    def bound(k):
        if dual:
            return 8*k*(1+4*pi*k)/b * (-4*pi*pi*t*k*k/9).exp()
        return 8*k*(1+(k+1)/t)/(4*pi*t) * (-(k-1)**2/(16*t)).exp()

    for k in range(2, 201):
        v = bound(k)
        ratio = bound(k+1)/v
        if ratio < 1 and v/(1-ratio) < arb("1e-58"):
            return range(1-k, k), arb(0, v/(1-ratio))
    raise ArithmeticError("shell bound")


def compute(a, b, x, y, t, dual):
    pi = arb.pi()
    indices, error = truncate(t, b, dual)
    if dual:
        scale = 1/b
    else:
        scale = 1/(4*pi*t)
    f = dx = dy = arb(0)
    for j in indices:
        for i in indices:
            if dual:
                u, v = i, (j-a*i)/b
                c = (-4*pi**2*t*(u**2+v**2)).exp()
                p = 2*(u*x+v*y)
                s = c*p.cos_pi()
                z = -2*pi*c*p.sin_pi()
            else:
                u, v = x-i-a*j, y-b*j
                s = (-(u**2+v**2)/(4*t)).exp()
                z = -s/(2*t)
            f += s
            dx += u*z
            dy += v*z
    return [scale*z+error for z in (f, dx, dy)]


def check():
    half = Q(1, 2)
    eps = Q(1, 10**18)
    strict = symmetric = endpoints = 0
    for shift in (0, eps, Q(27, 100), half-eps, half):
        a = arb(shift)
        b0 = (1-a*a).sqrt()
        for i, b in enumerate((b0, b0+arb(eps), arb(137)/100)):
            assert arb(4)/5 < b < arb(3)/2
            y = b/2 - a*(1-a)/(2*b)
            for t in (arb(12)/1000, b*b/12, arb(44)/100):
                for axis in (0, half):
                    x = arb(axis)
                    direct = compute(a, b, x, y, t, False)
                    dual = compute(a, b, x, y, t, True)
                    for u, v in zip(direct, dual):
                        assert (u-v).contains(0) and abs(u-v) < arb("1e-52")
                    f, dx, dy = direct
                    assert f > 0
                    if 0 < shift < half:
                        assert (dx if axis == 0 else -dx) > 0
                    elif shift == half and axis == half and i > 0:
                        assert dy < 0 and dx.contains(0)
                    else:
                        assert dx.contains(0)
                        if axis == half:
                            assert dy.contains(0)
                        symmetric += 1
                        continue
                    strict += 1
                    if axis == half:
                        radii = [(x, y), (x-1, y), (x-a, y-b)]
                        assert any(u*dx+v*dy > 0 for u, v in radii)
                        endpoints += 1
    assert (strict, symmetric, endpoints) == (60, 30, 33)
    print(strict, "strict signs,", symmetric, "symmetry tests,", endpoints,
          "positive endpoint derivatives. All 270 enclosures agree to 1e-52.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    ctx.prec = 320
    check()
