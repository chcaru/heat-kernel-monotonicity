"""Arithmetic checks for the higher-rank note. Requires Python 3.10+.

All comparisons deciding the proof use integers or fractions. Decimal
approximations in printed progress messages have no role in any check.
"""
from fractions import Fraction as Q
from math import factorial, prod, isqrt, comb
from itertools import combinations
from functools import lru_cache


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def V(x):
    return prod(u-v for u,v in combinations(x,2))


def B(n):
    return prod(factorial(i) for i in range(1,n))


def sine_pair(m, k):
    """sin(2 pi k /m) / sin(2 pi /m) in the basis 1, (sqrt5-1)/2."""
    seq = {4:(0,1,0,-1), 5:(0,1,0,0,-1), 6:(0,1,1,0,-1,-1)}
    return seq[m][k%m], ((k%5==2)-(k%5==3)) if m==5 else 0


def positive(x,y):
    # Twice (x + y*(sqrt(5)-1)/2) is (2x-y)+y*sqrt(5).
    u = 2*x-y
    if y < 0:
        return u > 0 and u*u > 5*y*y
    if y > 0:
        return u >= 0 or 5*y*y > u*u
    return u > 0


def triple(n):
    return {5:(6,1200),6:(10,1900),7:(16,2850)}[n]


def spectrum(n, J):
    """Use an alternant with m=n-1 equal variables and one different."""
    m = n-1
    shift = n*n*(n*n-1)//12
    max_x = isqrt(2*(J+shift)//n)
    X,Y = [0]*(J+1),[0]*(J+1)
    den, sub = B(n),B(m)

    @lru_cache(None)
    def term(size, width, r):
        a=b=0
        for i in range(r,width+1):
            k=size-n*i
            u,v=sine_pair(m,k)
            t=k*comb(i-r+m-1,m-1)
            a += t*u
            b += t*v
        return a,b

    count=0
    for raw in combinations(range(1,max_x+1),m):
        x = raw[::-1]+(0,)
        S=sum(x)
        j = n*sum(i*i for i in x)-S*S-shift
        if j>J:
            continue
        count+=1
        size=S-n*m//2
        width=x[0]-m
        vand=V(x)
        d,rem=divmod(vand,den)
        require(j>=0 and rem==0, "Weyl dimension")
        a=b=0
        for i,r in enumerate(x):
            if r>width:
                continue
            # (-1)^(n+i+1) times the Vandermonde omitting coordinate i.
            vf=(-1)**(n+i+1)*V(x[:i]+x[i+1:])
            h,rem=divmod(vf,sub)
            require(rem==0, "confluent coefficient")
            t,w=term(size,width,r)
            a += h*t
            b += h*w
        X[j]+=d*a
        Y[j]+=d*b
    j0=n*n-1
    require(not any(X[:j0]+Y[:j0]) and (X[j0],Y[j0])==(2*n*m,0), "leading term")
    return X[j0:],Y[j0:],count


def transform(row, top, bot, scale, sub):
    N = len(row)-1
    a=[0]*(N+1)
    for i,v in enumerate(row):
        if v:
            a[i]=scale*v*top**i*bot**(N-i)
    a[0]-=sub*bot**N
    for j in range(N):
        for i in range(j,-1,-1):
            a[i+1]+=a[i]
    return a


def large(n):
    m=n-1
    _,J=triple(n)
    q=Q(5*n,5*n+2)
    c=n*n*(n*n-1)//12
    j0=n*n-1
    a=(n*n+1)//2
    j=J+1
    r=q*(1+Q(1,j+c))**a
    first=Q(2*m,factorial(m)*B(n)**2)*Q(2*(j+c),n)**a*q**(j-j0)
    scale=10**6
    require(r<1 and first*scale<1-r, "spectral tail")
    X,Y,count=spectrum(n,J)
    p=transform(X,q.numerator,q.denominator,scale,1)
    z=transform(Y,q.numerator,q.denominator,scale,0) if any(Y) else Y
    bad=[i for i,(u,v) in enumerate(zip(p,z)) if not positive(u,v)]
    print(f"  SU({n}) large: {count} labels, {len(p)} transformed coefficients,"
          f" {len(bad)} failed, tail <= {float(first/(1-r)):.3g}")
    require(not bad, f"transform failed at {bad[:3]}")


def lifts(n,L):
    """All k with ell<L, using m^2 times the squared norm."""
    m=n-1
    cap=m*(m-1+2*(L-1))

    def visit(x,rem):
        if len(x)==m:
            last=-1-sum(x)
            if (m*last)**2 <= rem:
                k=(*x,last)
                ell=m*((sum(v*v for v in k)-1)//2)-last
                require(0<=ell<L,"shell index")
                yield ell,k
            return
        low=(-isqrt(rem)-1+m-1)//m
        hi=(isqrt(rem)-1)//m
        for v in range(low,hi+1):
            yield from visit((*x,v),rem-(m*v+1)**2)

    yield from visit((),cap)


def shells(n,L):
    """Return (-1)^(m+1) C, (-1)^(m+1) (C' + 2 n T k_n C), as T polynomials."""
    m=n-1
    d=m*(m-1)//2
    p=m*n//2
    w=[m-1-2*j for j in range(m)]+[0]
    a=[[0]*(d+2) for _ in range(L)]
    b=[[0]*(d+2) for _ in range(L)]
    counts=[0]*L
    for ell,k in lifts(n,L):
        counts[ell]+=1
        x=[1+m*v for v in k[:-1]]+[m*k[-1]]
        f=[1]+[0]*d
        g=[0]*(d+1)
        for i,j in combinations(range(n),2):
            v=x[i]-x[j]
            h=m*(w[i]-w[j])
            du=m*n if j==m else 0
            for r in range(d,-1,-1):
                g[r]=v*g[r]+du*f[r]+(h*g[r-1] if r else 0)
                f[r]=v*f[r]+(h*f[r-1] if r else 0)
        z=-2*sum(i*j for i,j in zip(w,k))
        for r in range(d+1):
            factor=(-1)**(m+1)*z**r
            a[ell][r]+=factor*f[d-r]
            b[ell][r]+=factor*g[d-r]
            b[ell][r+1]+=factor*f[d-r]*2*n*k[-1]*(r+1)
    result=[([Q(v,m**p*factorial(i)) for i,v in enumerate(row)] for row in pair)
            for pair in zip(a,b)]
    return [tuple(pair) for pair in result],counts


def pi_bounds(m):
    # The classical bounds 3.14159 < pi < 3.14160. The rational brackets
    # for the cotangent follow by squaring, since all quantities are positive.
    if m==4:
        low=high=Q(1)
    elif m==5:
        low,high=Q(137638,100000),Q(137639,100000)
        require(5*(low**2-1)**2<4<5*(high**2-1)**2, "cot pi/5")
    else:
        require(m==6, "unsupported m")
        low,high=Q(173205,100000),Q(173206,100000)
        require(low**2<3<high**2,"cot pi/6")
    return m*(m+1)*Q(314159,100000)*low, m*(m+1)*Q(314160,100000)*high


def small(n):
    m=n-1
    d=m*(m-1)//2
    p=m*n//2
    L,_=triple(n)
    T0=24
    lo,hi=pi_bounds(m)
    require(hi<n*m*m,"P bound")
    E=sum(Q(48,m)**j/factorial(j) for j in range(41))
    rows,counts=shells(n,L)
    # Lower polynomial for the first shell, after translating T=T0+x.
    a,b=rows[0]
    require(counts[0]==m and all(not v for v in a[m:]+b[m:]),"nearest degree")
    lead=[min(sum((b[j]-P*a[j])*comb(j,i)*T0**(j-i)
                  for j in range(i,m)) for P in (lo,hi)) for i in range(m)]
    lower=min(lead[i]/(comb(m-1,i)*T0**(m-1-i)) for i in range(m))
    require(lower>0,"nearest sign")
    # Bound all other finite shells, divided by T^(m-1).
    near=Q(0)
    for ell,(a,b) in enumerate(rows[1:],1):
        for i,(u,v) in enumerate(zip(a,b)):
            if u or v:
                require((i-m+1)*m<=2*ell*T0,"monotone finite majorant")
                near+=max(abs(v-P*u) for P in (lo,hi))*Q(T0)**(i-m+1)/E**ell
    # Cauchy estimate for remaining shells.
    W=isqrt(sum((m-1-2*j)**2 for j in range(m)))+1
    require(L>=m-1 and (d+2-m)*m<=2*L*T0,"tail hypotheses")
    ratio=(1+Q(2,m-1+2*L))**(p+1)/E
    require(ratio<1,"tail ratio")
    tail=(32*n*3**m*W**d*T0**(d+2-m)*Q(m-1+2*L,m)**(p+1)
          / E**L / (1-ratio))
    print(f"  SU({n}) small: {sum(counts)} lifts, nearest >= {float(lower):.6g},"
          f" other <= {float(near):.4g}, tail <= {float(tail):.4g}")
    lmin,vmax,zmax={5:(33,Q(1,1000),Q(1,10**10)),
                    6:(670,Q(6,100),Q(1,10**7)),
                    7:(64000,64,Q(1,1000))}[n]
    require(lower>lmin and near<vmax and tail<zmax,"outward table bounds")
    require(lower>near+tail,"wrapped sign")
    return lower,near,tail


if __name__=="__main__":
    for n in (5,6,7):
        small(n)
        large(n)
    print("All exact tests passed.")
