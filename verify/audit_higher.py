"""Separate arithmetic paths for the SU(5), SU(6), SU(7) addendum.

This is a slower optional audit. Run after check_higher.py. Standard library.
"""
from itertools import product, combinations
from fractions import Fraction as Q
from math import prod, factorial, comb
from functools import lru_cache
import check_higher as main


def check(ok,text):
    if not ok:
        raise ArithmeticError(text)


def labels(n,cap):
    # Dynkin labels. n*C = a^T (n*inverse Cartan) (a+2).
    m=n-1
    M=[[min(i,j)*(n-max(i,j)) for j in range(1,n)] for i in range(1,n)]
    def visit(a,j):
        f=len(a)
        if f==m:
            yield a,j
            return
        delta=2*(sum(M[f])+sum(i*k for i,k in zip(a,M[f])))
        k=0
        while j+delta*k+M[f][f]*k*k<=cap:
            yield from visit(a+(k,),j+delta*k+M[f][f]*k*k)
            k+=1
    yield from visit((),0)


def branch(n,J):
    """Direct interlacing, including a dimension sum for every representation."""
    m=n-1
    B=prod(factorial(i) for i in range(1,m))
    @lru_cache(None)
    def data(y):
        d=prod(a-b for a,b in combinations(y,2))//B
        size=sum(y)-m*(m-1)//2
        r=size%m
        sign = 1 if 0<2*r<m else -1 if 2*r>m else 0
        return d,n*size,sign*d,(m==5 and r in (2,3))

    X,Y=[0]*(J+1),[0]*(J+1)
    count=total=0
    for a,j in labels(n,J):
        count+=1
        l=tuple(sum(a[i:]) for i in range(n))
        r=tuple(k+m-i for i,k in enumerate(l))
        D=prod(Q(r[i]-r[k],k-i) for i,k in combinations(range(n),2))
        check(D.denominator==1,"dimension")
        shift=m*sum(l)
        x=y=dim=0
        for h in product(*(range(v,u) for u,v in zip(r,r[1:]))):
            d,k,w,irr=data(h)
            dim+=d
            b=w*(k-shift)
            if irr:
                y+=b
            else:
                x+=b
            total+=1
        check(dim==D,"dimension sum")
        X[j]+=dim*x
        Y[j]+=dim*y
    data.cache_clear()
    print(f"  {count} representations, {total} interlacing summands",flush=True)
    return X[n*n-1:],Y[n*n-1:],count


def direct(X,Y,n):
    """Evaluate the binomial transform by direct sums with rational sine bounds."""
    from math import isqrt
    root=isqrt(5*10**100)
    low=root-10**50
    denom=2*10**50
    # Every coefficient of this rational lower polynomial is <= its target.
    row=[denom*x+(low if y>=0 else low+1)*y for x,y in zip(X,Y)]
    q=Q(5*n,5*n+2)
    N=len(row)-1
    v=[(j,t*q.numerator**j*q.denominator**(N-j)) for j,t in enumerate(row) if t]
    # Coefficient k in (1+x)^N p(q*x/(1+x)).
    # Update binom(N-j,k-j) for each original monomial as k increases.
    terms=[0]*(N+1)
    for j,c in v:
        weight=1
        for k in range(j,N+1):
            terms[k]+=c*weight
            weight=weight*(N-k)//(k-j+1)
    base=denom*q.denominator**N
    for k,t in enumerate(terms):
        check(t*10**6>base*comb(N,k),"binomial inequality")



def wrapped(n,L):
    # Independent lifts enumeration, with the squared shift as the index.
    # For |k|^2>=9, m*(|k|^2-1)/2-sqrt(|k|^2) >= 4*m-3 >= L.
    # Bound uses m=4,5,6 and L=6,10,16 respectively.
    m=n-1
    check(4*m-3>=L,"range")
    keys=set()
    for k in product(range(-2,3),repeat=n):
        if sum(k)!=-1:
            continue
        u=sum(x*x for x in k)
        ell=m*(u-1)//2-k[-1]
        if ell<L:
            keys.add((ell,k))
    check(keys==set(main.lifts(n,L)) and len(keys)==len(list(main.lifts(n,L))),"lifts")
    # Regard the scaled Vandermonde as a bivariate polynomial in h and
    # v=u-1/m. Evaluate it directly on an integer grid and interpolate.
    p,d=n*m//2,m*(m-1)//2
    def interpolation(r):
        basis=[]
        for a in range(r+1):
            c=[Q(1)]
            for b in range(r+1):
                if b==a:
                    continue
                c=[((c[i-1] if i else 0)-(b*c[i] if i<len(c) else 0))/(a-b)
                   for i in range(len(c)+1)]
            basis.append(c)
        return basis

    U,H=interpolation(m),interpolation(p)
    W=[m*j*j-sum(i*i for i in range(m)) for j in reversed(range(m))]+[0]
    vratio=Q(prod(a-b for a,b in combinations(W[:-1],2)),
             2**d*prod(factorial(i) for i in range(1,m)))
    rows=[[[0]*(d+2) for b in range(2)] for ell in range(L)]
    for ell,k in keys:
        x=[1+m*t for t in k[:m]]+[m*k[m]]
        deriv=[0]*(p+1)
        value=[0]*(p+1)
        for h in range(p+1):
            base=[x[i]+m*h*W[i] for i in range(m)]
            v=prod(a-b for a,b in combinations(base,2))
            for u in range(m+1):
                y=v*prod(a-x[m]+u*m*n for a in base)
                if u==0:
                    value[h]=y
                deriv[h]+=U[u][1]*y
        z=-2*sum(i*j for i,j in zip(k,W))
        for i in range(d+1):
            factor=Q((-1)**n*z**i,m**p*factorial(i))/vratio
            a=factor*sum(H[h][d-i]*value[h] for h in range(p+1))
            b=factor*sum(H[h][d-i]*deriv[h] for h in range(p+1))
            rows[ell][0][i]+=a
            rows[ell][1][i]+=b
            rows[ell][1][i+1]+=a*(2*n*k[m])
    target,_=main.shells(n,L)
    check([tuple(r) for r in rows]==target,"interpolated shell polynomials")
    print(f"  {len(keys)} lifts and all shell coefficients confirmed",flush=True)


if __name__=="__main__":
    for n in (5,6,7):
        L,J=main.triple(n)
        print("Audit SU",n,flush=True)
        wrapped(n,L)
        X,Y,count=branch(n,J)
        check((X,Y,count)==main.spectrum(n,J),"different series")
        direct(X,Y,n)
        print("  every spectral coefficient and inequality confirmed",flush=True)
