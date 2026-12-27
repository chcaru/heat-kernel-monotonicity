"""Half-period relations on round spheres in isolated.tex.

Use the spectral expansion only at fixed time endpoints and compare
two decreasing functions of time. The proof in the text covers short
times, late times and the unbounded dimension range analytically.
"""
from fractions import Fraction as F
from functools import cache
from math import comb

from flint import arb, ctx

CUT = 160


def value(x):
    return arb(x.numerator)/x.denominator


@cache
def basis(m, point):
    """Dimension times normalized zonal polynomial at point."""
    point = (value(point)*arb.pi()/2).sin()
    a, b = arb(1), point
    row = []
    for j in range(CUT):
        dim = comb(j+m, m) - (comb(j+m-2, m) if j >= 2 else 0)
        row.append(dim*a)
        a, b = b, ((2*j+m+1)*point*b - (j+1)*a)/(j+m)
    return row


def parts(m, time, point):
    q = (-value(time)).exp()
    weight = arb(1)
    step, q2 = q**m, q*q
    A = B = arb(0)
    for j, c in enumerate(basis(m, point)):
        if j % 2:
            B += weight*c
        else:
            A += weight*c
        weight *= step
        step *= q2
    # |zonal| <= 1. The dimension ratio from CUT is < 3.
    dim = comb(CUT+m, m)-comb(CUT+m-2, m)
    assert CUT >= 2*m and 3*step < arb(1)/2
    err = arb(0, (2*dim*weight).abs_upper())
    return A+err, B+err


def parity(m, s):
    # tanh(z/2) is the odd series divided by the even series.
    def ratio(j, v):
        a, b = parts(j, s/m, v)
        assert a > b > 0, (m, s, v, a, b)
        return b/a
    return tuple((ratio(m, v), ratio(m+2, v)) for v in angles(m))


def angles(m):
    n = 4 if m == 2 else 1
    return [F(1, 3)+F(j, 15*n) for j in range(n+1)]


def signs(m, lo, hi):
    V = angles(m)
    if not hi[0][1] > lo[0][0]**2:
        return False
    for i in range(len(V)-1):
        # On each angular strip take both slopes at its upper endpoint
        # for the difference, using the time ordering separately.
        a, b = V[i:i+2]
        c = (arb.pi()*value(a)/2).sin()
        d = (arb.pi()*value(b)/2).sin()
        B = lo[i+1][0]
        U = hi[i+1][1]
        if U*(1+B**4) > 2*B**3:
            continue
        D = (B-U)/(1-B*U)
        T = hi[i][0]
        if not D*c*(1+T*T) < 2*d*value(a)*T:
            return False
    return True


def compact(m, last=F(5)):
    first = F(1, 2)
    early = 0
    while first < 3:
        nxt = first+F(1, 20)
        if not (-2*(m+1)*(-value(nxt)).exp()).exp() < value(first)/80:
            break
        first = nxt
        early += 1
    stack = [(first, last, parity(m, first), parity(m, last), 0)]
    num = depth = 0
    while stack:
        a, b, lo, hi, level = stack.pop()
        if signs(m, lo, hi):
            num += 1
            depth = max(depth, level)
            continue
        assert level < 25, (m, a, b, lo, hi)
        c = (a+b)/2
        mid = parity(m, c)
        stack.extend(((a, c, lo, mid, level+1), (c, b, mid, hi, level+1)))
    return early, num, depth


def equator(j, t):
    p = parts(j, t, F(0))[0]
    r = parts(j+2, t, F(0))[0]
    return (j+1)*(-j*value(t)).exp()*r/p


def circle():
    data = [[equator(j, F(i, 1000)) for j in range(1, 5)]
            for i in range(400, 601)]
    for (_, p, _, q), (a, r, b, _) in zip(data, data[1:]):
        assert p*(p+q) < a*b+a*r*r.tanh()


def constants():
    pi = arb.pi()
    z = (-2*pi**2).exp()
    assert pi/4-pi*z/(1-z)**2 > arb(".78")
    assert arb(".78")-1/(2*pi) > arb(".62")
    # With h = (m-1)t/(24+6(m-1)t), check .84*pi^2*h/8 divided by s.
    c = arb(21)*pi**2/200
    assert c/51 > arb(1)/60
    assert arb("-4.96").exp() < arb(1)/120
    assert c/66 > arb(1)/80
    assert 47*c/(48*24+47*21) > arb(1)/45
    for a, b in [(".5", "2"), ("2", "3"), ("3", "3.5")]:
        assert (-98*(-arb(b)).exp()).exp() < arb(a)/45
    assert (pi/5).sin() < arb(".59")
    # Moment bound for m >= 48 and s >= 7/2, b >= .8.
    s = arb(7)/2
    b = 49*(-s).exp()
    assert 2*b < 48
    upper = ((s/12).exp()-1)*b/(2*(1-b/24))
    assert upper < arb(".27")
    assert arb(".27")*3/(2*arb(".65")) < arb(".8").tanh()
    # Late range b=(m+1) exp(-s), c=(m+3) exp(-(m+2)s/m).
    assert 49*F(4, 5)**23 < F(".96")**24
    assert F(".96")*F("2.8") < 4*F(29, 30)**2
    assert 2*F(".96")*F(".8")*F("2.8")*(F(".59")*30/29)**3 < 1
    for m in range(2, 48):
        b = (m+1)*arb(-5).exp()
        c = (m+3)*(-arb(5)*(m+2)/m).exp()
        assert 2*b < m and b*b/c*(2+c) < 4*(1-2*b/m)**2
        assert 2*b**3/c*(2+c)*arb(".59")**3 < (1-2*b/m)**3
    # A pair of distinct singleton times with y/x < 2.
    for m in range(2, 7):
        s = arb(2) if m < 6 else arb(9)/4
        B = arb(".93") if m < 6 else arb(".75")
        L = 2*(1-(-s/2).exp())+(m+1)*s/(3*m)
        assert L*B**2*(m+3)*((m-2)*s/m).exp() > (m+1)**2
    assert (2*(1-arb("-1.125").exp())+arb(".75"))*arb(".75")*5/4*(
        -arb(9)/14).exp() > 1
    assert 2*(1-(-arb(7)/6).exp()) > arb("1.37")
    assert 5*arb(".75")/4*(arb("1.37")+arb(8)/9)*(-arb(2)/3).exp() > arb("1.08")
    assert 8*(-arb(7)/3).exp()/arb(".75") < arb("1.04")
    print("Concavity, moment, late-time and unequal singleton estimates verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions for this certificate")
    ctx.prec = 384
    constants()
    circle()
    print("Circle comparison: 200 equatorial intervals")
    early, nums, depths = zip(*(compact(m) for m in range(2, 48)))
    print("Early intervals by dimension:", *early)
    print("Spectral intervals by dimension:", *nums)
    print(f"Early steps: {sum(early)}; spectral steps: {sum(nums)}, maximum depth {max(depths)}")
