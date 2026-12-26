"""Check the signed contour margin and equal-length arcs of SU(n) zeros.

From the repository root run python verify/check_phase_margin.py.
Requires python-flint and SymPy as in check_zero_gaps.py.
"""
from math import comb

from flint import arb, ctx
from sympy import Rational, Symbol, expand, factorial

from check_zero_gaps import row


def constants():
    """Check the rational slack and elementary bounds in the proof."""
    k = Symbol("k")
    r = k*(k-1)*(k-2)*(k-3) - 60*k*(k-1) + 360*k - 720
    assert expand(r-(k-6)*(k-5)*(k-3)*(k+8)) == 0
    c = [720, -360, 60, 0, -1]
    assert all(sum(c[j] / factorial(i-j) for j in range(min(i, 5)))
               == (720 if i == 1 else 0) for i in range(1, 7))
    a = Rational(12, 5)
    assert Rational(1, 12)-a**2/720 > Rational(3, 40)
    assert 4*a*(Rational(11, 144)+Rational(1, 11*120)) < Rational(3, 4)
    assert 3*6**2 > Rational(51, 5)**2 and 12*16 > Rational(69, 5)**2
    assert Rational(207, 200)*a**2-a-Rational(39, 10) < 0
    assert Rational(39, 10)/a-Rational(69, 10)+Rational(207, 200)*a+Rational(14, 5) > 0
    assert 1+Rational(16, 54)/(1-Rational(1, 54)**2)/(1-Rational(1, 54))**2 < Rational(4, 3)
    assert Rational(2, 3)*Rational(21, 5)*Rational(4, 3) < Rational(19, 5) < 4*(1-Rational(2, 54))
    ctx.prec = 120
    assert 11 < (arb(12)/5).exp() < arb(56)/5
    assert arb(4).exp() > 54
    assert 4*arb(12)/5 < arb.pi()**2 < arb(99)/10
    assert (arb(14)/5).exp() < arb(84)/5


def primitive(m, y):
    """Integral of (1+cosh x)^(-m) from 0 to x, given y=tanh(x/2)."""
    return arb(2)**(1-m)*sum((-1)**k*comb(m-1, k)*y**(2*k+1)/(2*k+1)
                         for k in range(m))


def logistic(x):
    return 1/(1+(-x).exp())


def moments(x, q, t, degree):
    # For i>=0 the two endpoints of the i-th interval are positive.
    # All intervals on the negative half-line are their reflections.
    n = len(x)
    periods = 1
    while not (2*periods-1)*t > 170:
        periods += 1
    z = (-2*t).exp()
    tail = ((1-2*periods)*t).exp()/(1-z)
    # Tails follow from 0 < X_i < 2T, |q| < T and
    # logistic(-x) <= exp(-x), (1+cosh x)^(-m) <= 2 exp(-x).
    assert abs(q) < t
    h = arb(0, (2*n*tail).upper())
    mass = [primitive(m, arb(1)) + arb(0, (2*n*tail).upper())
            for m in range(1, degree+1)]
    end = [arb(0, (4*z**periods*(-t).exp()/(1-z)).upper()) for _ in range(degree)]
    for k in range(periods):
        kernel = 1/(1+((2*k+1)*t).cosh())
        for m in range(1, degree+1):
            end[m-1] += 2*kernel**m
        for i in range(n):
            a, b = x[i]-q+2*k*t, q-x[n-1-i]+2*(k+1)*t
            assert a > 0 and b > 0
            h += logistic(-a)-logistic(-b)
            ya, yb = (a/2).tanh(), (b/2).tanh()
            for m in range(1, degree+1):
                mass[m-1] -= primitive(m, yb)-primitive(m, ya)
    assert (mass[0]-(1-2*h)).contains(0)
    return h, mass, end


def arc_order(x, t):
    n = len(x)
    xx = list(x) + [a+2*t for a in x]
    checks = 0
    for length in range(1, n):
        widths = [xx[i+length]-xx[i] for i in range(n)]
        for k in range(n):
            for i in range(k):
                s = 1 if (i+k+length+1) % (2*n) < n else -1
                assert s*(widths[i]-widths[k]) > 0, (n, t, length, i, k)
                checks += 1
    return checks


def check(n, t, d, degree=5):
    x, v, g = row(n, t, d)
    q = (x[n-1]-2*t+x[0])/2
    dq = (v[n-1]-2+v[0])/2
    rho = (-4*arb(3*n).sqrt()/(t.exp()-1)).exp()
    h, mass, end = moments(x, q, t, degree)
    assert 2*h < arb(1)/4
    # A partial sum at zero is enough for this upper comparison.
    assert 2*h < (n-2)*d*rho*t*(2*sum(
        1/(1+(2*k*t).cosh()) for k in range(1, 8)) + arb(1)/2)
    assert abs(g[-1]-(n-1)-arb(1)/2) < arb(1)/8 and abs(g[0]-arb(1)/2) < arb(1)/8
    assert q/t < dq < d
    count = 0
    for j in range(1, (n-2)//2+1):
        if d > arb(j)/(n-1):
            continue
        b = (2*j-1+2*d)*t-n*q
        assert 2*j-1-(n-2)*d < b/t < 2*j-1
        z = [(mass[m-1]+2*(j-1)*primitive(m, arb(1)))/end[m-1]
             for m in range(1, degree+1)]
        assert z[0] > (2*j-1)*t
        assert all(a < c for a, c in zip(z, z[1:]))
        count += 1
    assert count
    return count, arc_order(x, t)


def main():
    constants()
    rows = splits = arcs = 0
    for n in (4, 5, 6, 7, 8, 9, 12, 15, 20):
        for u, w in ((n, 5), (12, 5), (n, 2), (n, 1), (2*n, 1)):
            ctx.prec = 920 + 4*n*u//w + 8*n*n*w//u
            t = arb(u)/w
            for a, b in sorted({(1, 50), (1, n-1), ((n-2)//2, n-1)}):
                num, rank = check(n, t, arb(a)/b)
                rows += 1
                splits += num
                arcs += rank
        print(f"n={n} passed", flush=True)
    print(f"{rows} determinant rows, {splits} sharp bounds, "
          f"{4*splits} strict moment comparisons, {arcs} arc comparisons")


if __name__ == "__main__":
    main()
