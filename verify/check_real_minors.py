"""Separate spectral diagnostic for Theorem 6.1 of heat-profiles.tex.

On Gr_2(R^4), u=theta_1+theta_2 and v=theta_1-theta_2 give J=sin u sin v.
The generator is twice the sum of two Legendre operators in polar angles.
Folding the square by the swap and simultaneous reflection gives the
chamber 0<=v<=u, u+v<=pi. The orbital kernel is the four-image average.
Only mpmath is needed. Finite truncations here do not enter the proof.
"""
from mpmath import mp


def polar(x):
    return x[0]+x[1], x[0]-x[1]


def spectra(x, N):
    def values(a):
        z = mp.cos(a)
        p = [mp.mpf(1), z]
        for k in range(1, N):
            p.append(((2*k+1)*z*p[-1]-k*p[-2])/(k+1))
        return p
    return [values(a) for a in polar(x)]


def kernel(X,Y,t,N):
    w = [(2*k+1)*mp.exp(-2*t*k*(k+1)) for k in range(N+1)]
    def sphere(a,b,sign):
        return mp.fsum(w[k]*a[k]*b[k]*sign**(k%2) for k in range(N+1))
    return mp.fsum(sphere(X[0],Y[i],s)*sphere(X[1],Y[1-i],s)
                   for i in (0,1) for s in (-1,1))/4


def average(x,y):
    # Integral of U=-1-(csc^2 u+csc^2 v)/2 along the straight line.
    def g(a,b):
        if abs(a-b) < mp.eps*100:
            return 1/mp.sin(a)**2
        return (mp.cot(a)-mp.cot(b))/(b-a)
    return -1-mp.fsum(g(a,b) for a,b in zip(polar(x),polar(y)))/2


def test():
    x = mp.mpf("1.05"), mp.mpf("0.38")
    h = mp.mpf("0.05")
    r = (x[0]+h, x[1])
    c = (x[0], x[1]+h)
    limit = average(r,c)+average(x,x)-average(r,x)-average(x,c)
    print("Predicted limit of -log(cross ratio)/time:",mp.nstr(limit,13))
    X,R,C = [spectra(z,580) for z in (x,r,c)]
    prev = mp.inf
    for t in map(mp.mpf,["0.005","0.002","0.001","0.0005","0.0002"]):
        def observed(N):
            def p(a,b):
                return kernel(a,b,t,N)
            return -mp.log(p(X,X)*p(R,C)/(p(X,C)*p(R,X)))/t
        a,b = observed(450),observed(580)
        e = abs(b/limit-1)
        print("  t =",mp.nstr(t,6)," observed =",mp.nstr(b,13),
              " relative difference =",mp.nstr(e,6))
        if min(a,b,limit)<=0 or abs(a/b-1)>mp.mpf("1e-19") or e>=prev:
            raise ArithmeticError("inspect truncation, expansion or sign")
        prev=e
    if prev>mp.mpf("0.02"):
        raise ArithmeticError("inspect short time limit")


if __name__=="__main__":
    with mp.workdps(75):
        test()
