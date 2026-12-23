"""Optional, finite spectral checks for Gr_2(F^4) and SU(3). Requires mpmath.

The inequalities in heat-profiles.tex do not depend on this program.
The real Grassmannian two-time comparison is exploratory in rank two.
"""
from fractions import Fraction as Q
from collections import defaultdict
from functools import lru_cache
import mpmath as mp


def generator(d,a,b):
    """Coefficients of Delta/4 on S^a P^b, S=z1+z2, P=z1*z2, zi=cos^2(theta_i)."""
    lam = a*(a-1)+2*a*b+2*b*(b-1)+2*d*a+3*d*b
    return lam,{idx:c for idx,c in {
        (a-2,b+1): 2*a*(a-1),
        (a-1,b): a*(a-1+4*b+2*d),
        (a+1,b-1): b*(b-1+Q(d,2)),
    }.items() if c}


def num(r):
    return mp.mpf(r.numerator)/r.denominator


def grass(d,N,times):
    @lru_cache(None)
    def moment(a,b):
        if a==b==0:
            return Q(1)
        lam,lower=generator(d,a,b)
        return sum(v*moment(*k) for k,v in lower.items())/lam

    @lru_cache(None)
    def evolution(a,b):
        # E[S^a P^b] from S=2,P=1 as coefficients of exp(-4*lambda*t).
        lam,lower=generator(d,a,b)
        data=defaultdict(Q)
        for k,v in lower.items():
            for r,x in evolution(*k).items():
                data[r]+=v*x
        data={r:x/Q(lam-r) for r,x in data.items() if x}
        data[lam]=Q(2**a)-sum(data.values())
        if data.get(0)!=moment(a,b):
            raise ArithmeticError("stationary moment mismatch")
        return data

    idx=[(k-2*b,b) for k in range(N+1) for b in range(k//2+1)]
    G=mp.matrix([[num(moment(a+c,b+e)) for c,e in idx] for a,b in idx])
    Y=mp.matrix([[sum(num(x)*mp.exp(-4*r*t) for r,x in evolution(*k).items())
                  for t in times] for k in idx])
    # Project the kernel onto the invariant polynomial space of degree <= N.
    coefficients=mp.inverse(G)*Y
    result={}
    for r in range(9):
        for s in range(r+1):
            z,w=mp.mpf(s)/8,mp.mpf(r)/8
            v=mp.matrix([[(z+w)**a*(z*w)**b for a,b in idx]])*coefficients
            result[(r,s)]=[v[0,j] for j in range(len(times))]
    return result


def su3(N,times):
    coeff=[]
    for p in range(N+1):
        for q in range(p+1):
            C=mp.mpf(2)*(p*p+p*q+q*q+3*p+3*q)/3
            D=(p+1)*(q+1)*(p+q+2)//2
            coeff.append((p,q,[(1 if p==q else 2)*D*mp.exp(-C*t) for t in times]))
    result={}
    for r in range(9):
        for s in range(r+1):
            # Reversed grid. Larger grid indices mean closer to the pole.
            a=mp.pi*(8-s)/8
            b=mp.pi*(8-r)/24
            z=2*mp.exp(1j*b)*mp.cos(a)+mp.exp(-2j*b)
            h=[0,0,1]
            for i in range(N):
                h.append(z*h[-1]-z.conjugate()*h[-2]+h[-3])
            u=[mp.mpf(0)]*len(times)
            for p,q,terms in coeff:
                chi=(h[p+2]*h[q+2].conjugate()-h[p+1]*h[q+1].conjugate()).real
                for k,c in enumerate(terms):
                    u[k]+=c*chi
            result[r,s]=u
    return result


def report(name,lo,hi):
    if min(v for row in hi.values() for v in row)<=0:
        raise ArithmeticError("nonpositive truncated value")
    rel=max(abs(x/y-1) for k in lo for x,y in zip(lo[k],hi[k]))
    drops=[]
    ratios=[]
    for (r,s),v in hi.items():
        for k in ((r+1,s),(r,s+1)):
            if k not in hi:
                continue
            z=[a/b for a,b in zip(v,hi[k])]
            drops.extend(1-q for q in z)
            ratios.extend(b-a for a,b in zip(z,z[1:]))
    print(f"{name}: {len(drops)} spatial, {len(ratios)} two-time comparisons")
    print("  smallest spatial and two-time gaps:",mp.nstr(min(drops),6),mp.nstr(min(ratios),6))
    print("  largest relative change after raising cutoff:",mp.nstr(rel,6))
    if min(drops)<=0 or min(ratios)<=0 or rel>=mp.mpf("1e-12"):
        raise ArithmeticError("inspect signs or convergence")


if __name__=="__main__":
    with mp.workdps(115):
        times=list(map(mp.mpf,["0.1","0.15","0.25","0.45","0.7"]))
        for d in (1,2,4):
            report("Gr_2, d="+str(d),grass(d,16,times),grass(d,20,times))
        report("SU(3)",su3(44,times),su3(55,times))
