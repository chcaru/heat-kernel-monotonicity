"""Check the algebra and strict numerical endpoints in su-feet.tex.

The symbolic identities use SymPy 1.14.0 over Q. Strict inequalities at
the endpoints use Arb via python-flint 0.9.0 with outward rounding.
The checks supplement the analytic proof, including the estimates on the
entire real ray of degrees. They are not a discretization of time.
"""
import sympy as sp
from flint import arb, ctx

ctx.prec = 240
x, v, t = sp.symbols("x v t", positive=True)


def exact(a, b):
    assert sp.cancel(a-b) == 0


def algebra():
    # Three-term lower bound for the integrated force. Differentiate
    # the geometric series before subtracting the k=1,2 corrections.
    r = x/(1-x)
    for _ in range(2):
        r = x*sp.diff(r, x)
    polynomial = (3*r-2*x-4*x**2)*(1-x)**4/x
    exact(polynomial-1-2*x, x*(1-2*x)*(2+5*x-6*x**2+2*x**3))
    sharp = sp.cancel((1+t)**5*(polynomial-1-7*x/2).subs(x, 1/(6*(1+t))))
    assert all(c > 0 for c in sp.Poly(sharp, t).all_coeffs())

    # Ordinary kernel drop and the coefficient after the block bound.
    def k(u):
        return 2*u/(1+u)**2

    ratio = k(v*x)/(k(v)-k(v*x))
    exact(ratio, x*(1+v)**2/((1-x)*(1-v**2*x)))
    exact((ratio/2)**2*(1-x)**4/(x*(1+2*x)),
          (1+v)**4*x*(1-x)**2/(4*(1-v**2*x)**2*(1+2*x)))

    # Check the derivative on [3/20,1). After the indicated substitution
    # every nonzero coefficient of both numerator and denominator is positive.
    c = x/(1-x)**2
    p = x/(1-x)
    a = (1+x)**2
    B = [(s+c)*(1+a*p)+a*c
         for s in (sp.Rational(3, 2), 2+5*(1+x)/(6*(1-x)))]
    polynomials = [
        42*x-3-4*x**2+155*x**3+307*x**4-290*x**5+36*x**6+165*x**7-24*x**8,
        240*x-17+46*x**2+571*x**3+1433*x**4-1084*x**5-406*x**6+425*x**7-56*x**8,
        9*x-4*x**2-1,
    ]
    for b, expected in zip([x*j**2/(1+2*x) for j in B]+[(c+p)**2], polynomials):
        derivative = sp.cancel(16-(1-x)**2*sp.diff(b, x)/b)
        for value in [derivative, expected, sp.cancel(derivative/expected)]:
            parts = sp.fraction(sp.cancel(value.subs(x, (sp.Rational(3, 20)+t)/(1+t))))
            for part in parts:
                assert all(coef > 0 for coef in sp.Poly(part, t).all_coeffs())
    print("Integrated force, kernel ratios and three rational derivative tests passed")


def endpoints():
    def r(a, b=1):
        return arb(a)/b

    log2 = r(2).log()
    assert 24*log2**3 > r(79, 10) and log2 < r(7, 10)
    assert r(79, 10)*r(11, 48)/r(7, 10)**2 > 3
    assert r(79, 10)*r(33, 16) > 16
    assert r(5).log() < r(5, 3)
    # Two-frequency estimate uniformly in N <= exp(-4), n >= 4.
    N = r(-4).exp()
    assert 2/(1-N.root(3))/(1-N) < r(278, 100)
    assert 2/(1-(N/16)**2) < r(2001, 1000)
    assert r(2001, 1000)*r(278, 100)/(1-N*r(278, 100))+2*N/(256-N**2) < 6
    assert (arb.pi()*N).sin() > 3*N
    for n, gamma in [(4, 14), (6, 16)]:
        assert (1-2*r(-5).exp())*2*arb.pi()**2*(n-1)/n > gamma
    assert 4*arb.pi()**2/6/(1-2*r(-5).exp()) < 7
    assert r(1).exp()+r(7, 14) < 4
    A = 2*r(4).log()+5
    assert 16*A*4*(-A).exp()*(1+4*A/14) < r(7, 10)

    def q(n):
        return (-(14 if n < 6 else 16)/(2*r(n).log()+5)).exp()

    assert q(4) < r(1, 6) and q(5) < r(1, 5)
    assert q(6) > r(3, 20) and q(6) < r(156, 1000)
    assert q(11) < r(1, 5) and q(12) < r(202, 1000)
    assert 4*r(3).sqrt()*(r(1, 6)/(1+r(7, 12))).sqrt()*(r(3, 2)+r(6, 25)) < 4
    assert r(2).sqrt()*r(3, 2)**2*(2+r(5, 16))/r(7).sqrt() < 5
    for degree, Q, a, nu, limit in [
            (6, r(156, 1000), r(3, 2), 3, r(583, 100)),
            (12, r(202, 1000), None, 2, r(1146, 100))]:
        p = Q/(1-Q)
        c = Q/(1-Q)**2
        if a is None:
            a = 2+5*(1+Q)/(6*(1-Q))
            assert c+p < r(58, 100) and r(58, 100) < 3*r(degree)/50
        j = (a+c)*(1+(1+Q)**2*p)+(1+Q)**2*c
        assert 4*(nu*Q/(1+2*Q)).sqrt()*j < limit and limit < degree
    for factor, extra in [(r(2, 3), r(3, 50)), (r(2, 7), r(9, 96))]:
        assert factor.sqrt()*r(6, 5)**4*r(25, 24)*(r(1, 2)+extra) < 1
    print("All strict endpoint inequalities passed at", ctx.prec, "bits")


if __name__ == "__main__":
    algebra()
    endpoints()
