"""Exact checks for Appendix B of the classical-groups paper, Python 3.10+.

All endpoints are rational. Computation of the spectral polynomial uses a
confluent alternant and rational lower bounds on the sine quotients.
Printed decimals summarize results only. Run with no arguments for all ranks.
"""
from fractions import Fraction as Q
from math import comb, factorial, isqrt, prod
from functools import lru_cache
import sys
from check_higher import B,V,require,shells,transform

# t split, T floor, L, J, lower U, upper V and upper Z.
TABLE = {
    5:(Q(2,5),24,6,1200,33,Q(1,1000),Q(1,10**10)),
    6:(Q(2,5),24,10,1900,670,Q(6,100),Q(1,10**7)),
    7:(Q(2,5),24,16,2850,64000,64,Q(1,1000)),
    8:(Q(2,5),24,24,2500,42*10**6,52*10**4,10**4),
    9:(Q(2,5),24,37,3300,19*10**10,48*10**9,42*10**7),
    10:(Q(1,3),29,45,5350,43*10**15,37*10**14,21*10**13),
}
BASE = 10**60


def floor(x):
    return Q(x//1)


def arctan(x):
    low = sum((-1)**l*x**(2*l+1)/(2*l+1) for l in range(60))
    return low,low+x**121/121


def pi_bounds():
    a,b=arctan(Q(1,5))
    u,v=arctan(Q(1,239))
    lo,hi=16*a-4*v,16*b-4*u
    k=floor(lo*BASE)
    require(hi*BASE<k+1 and 3*BASE<k<4*BASE,"Machin bracket")
    return k/BASE,(k+1)/BASE


@lru_cache(None)
def trig(mult,cosine=False):
    # Enclose sin or cos of mult*pi by a Taylor polynomial at a rational
    # point, the Lagrange error, and the 1-Lipschitz bound.
    low,high=pi_bounds()
    x=mult*low
    require(0<=x<=7,"Taylor range")
    a=0 if cosine else 1
    p=sum((-1)**j*x**(2*j+a)/factorial(2*j+a) for j in range(60))
    err=x**120/factorial(120)+mult*(high-low)
    return (floor((p-err)*BASE)/BASE,(floor((p+err)*BASE)+1)/BASE)


def corners(q,r):
    require(r[0]>0,"denominator")
    vals=[a/b for a in q for b in r]
    return min(vals),max(vals)


def intervals(n):
    m=n-1
    a,b=pi_bounds()
    c,d=corners(trig(Q(1,m),True),trig(Q(1,m)))
    require(c>0 and b*d<m,"cotangent")
    P=(m*n*a*c,m*n*b*d)
    S=[corners(trig(Q(2*k,m)),trig(Q(2,m))) for k in range(m)]
    require(all(-2<lo<=hi<2 and hi-lo<Q(1,10**50) for lo,hi in S),"sine ratios")
    return P,S


def small(n):
    split,T,L,_,lmin,vmax,zmax=TABLE[n]
    m=n-1
    d=m*(m-1)//2
    p=m*n//2
    P,_=intervals(n)
    require(pi_bounds()[0]**2>=T*split and T>=24,"join")
    E=sum(Q(2*T,m)**j/factorial(j) for j in range(41))
    rows,counts=shells(n,L)
    a,b=rows[0]
    require(counts[0]==m and not any(a[m:]+b[m:]),"nearest degree")
    U=min(sum((b[j]-u*a[j])*comb(j,i)*T**(j-i) for j in range(i,m))
          /(comb(m-1,i)*T**(m-1-i)) for u in P for i in range(m))
    Vsum=Q(0)
    for ell,(a,b) in enumerate(rows[1:],1):
        for i,(x,y) in enumerate(zip(a,b)):
            if x or y:
                require((i-m+1)*m<=2*ell*T,"finite majorant")
                Vsum+=max(abs(y-u*x) for u in P)*Q(T)**(i-m+1)/E**ell
    W=isqrt(sum((m-1-2*j)**2 for j in range(m)))+1
    r2=Q(m-1+2*L,m)
    require(r2>=Q(9,4) and m**4<=T*T*r2 and (d+2-m)*m<=2*L*T,"tail hypotheses")
    R=(1+Q(2,m-1+2*L))**(p+1)/E
    require(R<1,"tail ratio")
    Z=32*n*3**m*W**d*T**(d+2-m)*r2**(p+1)/E**L/(1-R)
    require(U>lmin and Vsum<vmax and Z<zmax and lmin>vmax+zmax,"wrapped sign")
    print(n, "wrapped",sum(counts),"lifts. U, V, Z:",*(float(x) for x in (U,Vsum,Z)),flush=True)
    return rows

def labels(n,J):
    # Nonnegative Dynkin coordinates a_i. The increment for a new k in
    # position i is i*(n-i)*k^2 + (n-i)*(i*n+2*sum_{h<i} h*a_h)*k.
    def visit(i,prev,s,j):
        if i==n:
            x=[0]*n
            for h in range(n-2,-1,-1):
                x[h]=x[h+1]+prev[h]+1
            yield tuple(x),s,j
            return
        k=0
        while True:
            new=j+(n-i)*k*(i*k+i*n+2*s)
            if new>J:
                return
            yield from visit(i+1,prev+(k,),s+i*k,new)
            k+=1
    yield from visit(1,(),0,0)


def spectrum(n,J):
    m=n-1
    den=B(n)
    fact=factorial(m)
    row=[[0]*m for j in range(J+1)]
    count=0

    @lru_cache(None)
    def term(size,width,h):
        v=[0]*m
        for i in range(h,width+1):
            k=size-n*i
            v[k%m]+=k*comb(i-h+m-1,m-1)
        return tuple((k,b) for k,b in enumerate(v) if b)

    for x,size,j in labels(n,J):
        count+=1
        width=x[0]-m
        dim,r=divmod(V(x),den)
        require(r==0 and dim>0,"Weyl dimension")
        v=row[j]
        for i in range(m,-1,-1):
            h=x[i]
            if h>width:
                break
            minor,r=divmod(dim*fact,prod(abs(u-h) for u in x if u!=h))
            require(r==0,"minor")
            c=(-1)**(m-i)*dim*minor
            for k,b in term(size,width,h):
                v[k]+=b*c
    return row,count


def large(n):
    t,_,_,J,_,_,_=TABLE[n]
    m=n-1
    q=1/(1+t/n)
    j0=n*n-1
    c=n*n*j0//12
    p=n*m//2
    j=J+1
    a=(n+1)//2
    r=q*(1+Q(1,j+c))**(a+p)
    H=Q(2*m,factorial(m)*B(n)**2)*Q(2*(j+c),n)**a*Q(j+c,p)**p
    require(r<1 and H*q**(j-j0)*10**6<1-r,"spectral tail")
    rows,count=spectrum(n,J)
    _,S=intervals(n)
    grid=10**44
    lo=[int(x*grid//1) for x,y in S]
    hi=[int(y*grid//1+1) for x,y in S]
    lower=[sum(v*(x if v>=0 else y) for v,x,y in zip(row,lo,hi))
           for row in rows]
    require(all(not any(row) for row in rows[:j0]),"leading gap")
    require((2*n*m-1)*grid<lower[j0]<=2*n*m*grid,"leading term")
    values=transform(lower[j0:],q.numerator,q.denominator,10**6,grid)
    bad=[i for i,v in enumerate(values) if v<=0]
    print(n,"spectral",count,"labels,",len(values),"coefficients,",len(bad),
          "failed. Tail <=",float(H*q**(j-j0)/(1-r)),flush=True)
    require(not bad,f"polynomial transform at {bad[:3]}")
    return rows


if __name__=="__main__":
    for n in (list(map(int,sys.argv[1:])) or TABLE):
        small(n)
        large(n)
    print("Exact Appendix B tests passed.")
