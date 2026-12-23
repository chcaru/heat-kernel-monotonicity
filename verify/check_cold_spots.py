"""Exact certificate for the cold-spot transition in cold-spots.tex.

Python 3.10+, standard library only. Reuse integer interval primitives
from check_reversal, but both ratios now use antipodes. The determinant,
derivative interval and small-time test are specific to this theorem.
"""
from fractions import Fraction as F
from functools import lru_cache
from check_reversal import add, scale, mul, spectral, ratio, require

Q, N = 1 << 192, 72
L, R = F(268738483723,10**12), F(268738483724,10**12)


def moments(a,b,m):
    require(F(1,16)<=a<=b<=2, "time range")
    # For both the density and its first t derivative the omitted
    # terms have magnitude at most 8(n+1)^5 exp(-n^2/16) apiece.
    # Their majorant ratio is <1/2. Use exp(-x)<=2^(-floor(x)).
    k = N*N//16
    rem = (16*(N+1)**5*Q + (1<<k)-1) >> k
    p = q = dp = dq = (-rem,rem)
    c = F(4,3) if m==2 else F(1)
    for n,w in enumerate(spectral(a*c,b*c,m,N,Q)):
        mult = 2*n+1 if m==2 else (2*n+3)*(n+1)*(n+2)//6
        coeff = mult*n*(n+m-1)*c
        require(coeff.denominator==1, "integral differentiated coefficient")
        p = add(p,scale(w,mult))
        q = add(q,scale(w,mult*(-1)**n))
        dp = add(dp,scale(w,-int(coeff)))
        dq = add(dq,scale(w,-int(coeff)*(-1)**n))
    return p,q,dp,dq


@lru_cache(None)
def endpoints(t):
    p,q,_,_=moments(t,t,2)
    a,b,_,_=moments(t,t,4)
    return ratio(q,p),ratio(b,a)


def cover(left,right,which):
    # Compare the larger ratio at the left endpoint against the
    # smaller one at the right endpoint using strict time increase.
    count = depth = 0
    stack = [(left,right,0)]
    while stack:
        a,b,d = stack.pop()
        if endpoints(a)[which][0]>endpoints(b)[1-which][1]:
            count += 1
            depth = max(depth,d)
        else:
            require(d<75,("unseparated endpoints",a,b))
            stack.extend(((a,(a+b)/2,d+1),((a+b)/2,b,d+1)))
    print("A>C" if which==0 else "A<C", count,"intervals, depth",depth)


if __name__=="__main__":
    require(endpoints(F(1,16))[1][1]<F(1,10**14), "short time")
    require(F(11,4)**30 < 10**14,"exponential bound")
    cover(F(1,16),L,0)
    cover(R,F(2),1)
    p,q,dp,dq=moments(L,R,2)
    a,b,da,db=moments(L,R,4)
    detp=add(add(mul(dq,a,Q),mul(q,da,Q)),
             scale(add(mul(dp,b,Q),mul(p,db,Q)),-1))
    print("Upper bound for determinant derivative, in millionths:",
          -((-detp[1]*10**6)//Q))
    require(10*detp[1]<-Q,"simple root")
    print("Unique crossing in",L,R)
