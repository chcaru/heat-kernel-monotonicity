"""Numerical check of the unscaled edge derivative in the overlap of the estimates.

This comparison of truncated sums does not enter the proof.
"""
from mpmath import mp
from check_higher import B, V, spectrum, shells, triple


def compare(n):
    m=n-1
    d=m*(m-1)//2
    p=n*m//2
    L,J=triple(n)
    X,Y,_=spectrum(n,J)
    rows,_=shells(n,L)
    t=mp.mpf(2)/5
    T=mp.pi**2/t
    q=mp.exp(-t/n)
    P=m*n*mp.pi*mp.cot(mp.pi/m)
    phi=(mp.sqrt(5)-1)/2
    spectral=-2*mp.pi*mp.sin(2*mp.pi/m)*mp.fsum(
        (x+phi*y)*q**(i+n*n-1) for i,(x,y) in enumerate(zip(X,Y)))
    W=V([m-1-2*i for i in range(m)])
    factor=mp.sqrt(n)*mp.exp(t*n*(n*n-1)/12)*(mp.pi/t)**(p+mp.mpf(m)/2)
    factor/=2**p*B(n)*mp.pi**d*W*mp.sin(mp.pi/m)**m
    def num(x):
        return mp.mpf(x.numerator)/x.denominator
    wrapped=-factor*mp.fsum(mp.exp(-T*(m-1+2*ell)/m)*
        mp.fsum(T**i*(num(v)-P*num(u)) for i,(u,v) in enumerate(zip(a,b)))
        for ell,(a,b) in enumerate(rows))
    rel=abs(wrapped/spectral-1)
    print(f"SU({n}) t=0.4, F' from the wrapped and spectral sums:",
          mp.nstr(wrapped,14),mp.nstr(spectral,14),"relative difference",mp.nstr(rel,4))
    if rel>=mp.mpf("1e-14") or spectral>=0:
        raise ArithmeticError("check agreement and orientation")


if __name__=="__main__":
    with mp.workdps(100):
        for n in (5,6,7):
            compare(n)
