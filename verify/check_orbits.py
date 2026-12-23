"""Independent angular derivative checks for cold-spots.tex. Requires mpmath.

Use the ordinary zonal expansion, with first two derivatives obtained
by differentiating its three-term recurrence. No product over zeros,
dimension-shift formula or matrix inertia formula is used to evaluate
the gradient or Hessian. Finite-precision diagnostics only.
"""
from functools import lru_cache
from math import comb, prod
from mpmath import mp


def check(ok,where):
    if not ok:
        raise ArithmeticError(where)


def zonal_jet(m,t,z):
    # Derivatives in z, for sphere dimension m and time t.
    x,y = mp.mpf(1),z
    u,v = mp.mpf(0),mp.mpf(1)
    p,q = mp.mpf(0),mp.mpf(0)
    value,first,second = x,u,p
    for n in range(1,46):
        b=(comb(n+m,m)-comb(n+m-2,m))*mp.exp(-t*n*(n+m-1))
        value += b*y
        first += b*v
        second += b*q
        a,c=2*n+m-1,n+m-1
        p,q = q,(a*(2*v+z*q)-n*p)/c
        u,v = v,(a*(y+z*v)-n*u)/c
        x,y = y,(a*z*y-n*x)/c
    return value,first,second


def direct(factors):
    # Assemble the full Hessian in meridian angles by differentiating
    # each product. A pole direction is repeated m times by isotropy.
    n=len(factors)
    grad,mat = mp.matrix(n,1),mp.matrix(n)
    mass=0
    for sign in (1,-1):
        z=[sign*v for m,t,v in factors]
        data=[zonal_jet(m,t,x) for (m,t,v),x in zip(factors,z)]
        val=prod(row[0] for row in data)
        mass+=val
        for i,(f,g,h) in enumerate(data):
            s=-sign*mp.sqrt(1-z[i]**2)
            grad[i]+=val*g*s/f
            mat[i,i]+=val*(s*s*h-z[i]*g)/f
            for j in range(i):
                r,u,_=data[j]
                mat[i,j]+=val*g*s*u*(-sign)*mp.sqrt(1-z[j]**2)/(f*r)
                mat[j,i]=mat[i,j]
    return mass,grad/mass,mat/mass


def positions(m,t,k,L):
    if k==0:
        return mp.mpf(0)
    @lru_cache(None)
    def evaluate(z):
        return zonal_jet(m,t,z)[:2]
    top=evaluate(mp.mpf(1))[0]/evaluate(mp.mpf(-1))[0]
    def f(z):
        a,b=evaluate(z)
        c,d=evaluate(-z)
        return (L-1)*mp.log(a/c)+mp.log(b/d)-k*mp.log(top)
    return mp.findroot(f,(0,1),solver="bisect",tol=mp.mpf("1e-52"),maxsteps=200)


def test_orbits():
    counts=0
    for m in (1,2,5):
        for t in map(mp.mpf,[".23",".72"]):
            table={(k,L):positions(m,t,k,L) for L in range(1,7)
                   for k in range(min(L,7-L))}
            for n in range(1,7):
                for a in range(n+1):
                    for b in range(a,n-a+1):
                        L=n-a-b
                        if L and b-a>=L:
                            continue
                        z=table[b-a,L] if L else 0
                        vals=[mp.mpf(1)]*a+[mp.mpf(-1)]*b+[z]*L
                        _,grad,H=direct([(m,t,x) for x in vals])
                        check(mp.norm(grad)<mp.mpf("1e-40"),"critical")
                        eigen=mp.eigsy(H,eigvals_only=True)
                        check(min(map(abs,eigen))>mp.mpf("1e-24"),"nondegenerate")
                        index=sum(v<0 for v in eigen)
                        index+=(m-1)*sum(H[i,i]<0 for i in range(n-L))
                        target=L-1 if L else b*m if b>a else 0
                        check(index==target,("index",m,t,a,b,L))
                        counts+=1
            if m==1:
                check(abs(table[1,3]-mp.mpf(".5"))<mp.mpf("1e-43"),"fixed saddle")
            # The logarithmic Hessian of the opposed corner vanishes
            # in the entire m-dimensional block when the gap is two.
            def corner(s):
                return direct([(m,t,mp.cos(s)),(m+2,t,mp.mpf(-1))])
            mass,_,h=corner(0)
            check(abs(h[0,0])<mp.mpf("1e-43") and h[1,1]>0,"zero block")
            s=mp.mpf("1e-6")
            first=corner(s)[0]-mass
            second=corner(s/2)[0]-mass
            check(second>0 and abs(first/second-16)<mp.mpf("1e-8"),"quartic growth")
    print(counts,"stationary orbit tests and six quartic growth tests.")


def torus(n):
    # All ordered triples, quotient by simultaneous inversion.
    counts=[0]*(n+1)
    for a in range(n+1):
        for b in range(n-a+1):
            L=n-a-b
            if not L or abs(a-b)<L:
                index=L-1 if L else max(a,b) if a!=b else 0
                counts[index]+=comb(n,a)*comb(n-a,b)*2**L
    check(all(c%2==0 for c in counts),"free action")
    counts=[c//2 for c in counts]
    check(sum((-1)**i*c for i,c in enumerate(counts))==0,"Euler characteristic")
    if n==4:
        check(counts==[3,24,32,12,1],"four-torus independent count")
    return counts


if __name__=="__main__":
    with mp.workdps(83):
        test_orbits()
        for n in range(1,51):
            torus(n)
        print("Euler characteristic through dimension 50. T4 by index:",torus(4))
