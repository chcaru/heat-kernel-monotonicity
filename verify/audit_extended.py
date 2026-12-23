"""Alternative finite calculations for Appendix B. Standard library, Python 3.10+.

This audit is slower than check_extended.py. It recomputes both coefficient
tables, compares them with the main check, and uses integrality of the
signed power-series coefficient sums. It does not verify the analytic proof.
"""
import sys
from math import prod, factorial, isqrt, comb
from fractions import Fraction as Q
from itertools import combinations
from check_extended import TABLE, small, large


def check(test,why):
    if not test:
        raise ArithmeticError(why)


def vectors(n,L):
    # Sum to -1. If ell<L and M=norm^2 then m*(M-1)/2-sqrt(M)<L.
    # Bound M without using the scaled-coordinate recursion in the main test.
    m=n-1
    cap=1
    while m*(cap-1)//2-isqrt(cap)<L:
        cap+=2
    cap-=2
    def visit(a,s,left):
        if len(a)==m:
            v=-1-s
            if v*v<=left:
                ell=m*(cap-left+v*v-1)//2-v
                if ell<L:
                    yield ell,a+(v,)
            return
        r=isqrt(left)
        for v in range(-r,r+1):
            if (1+s+v)**2<=(left-v*v)*(m-len(a)):
                yield from visit(a+(v,),s+v,left-v*v)
    yield from visit((),0,cap)


def unpack(n,L,primary):
    # Use a different zero-sum direction and substitute a large integer
    # for h. Balanced digits are the exact polynomial coefficients.
    m=n-1
    p,d=m*n//2,m*(m-1)//2
    w=[m-1-2*i for i in range(m)]+[0]
    w[0]+=2
    w[m-1]-=2
    scale=Q(prod(x-y for x,y in combinations(w[:-1],2)),
            prod(factorial(i)*2**i for i in range(1,m)))
    out=[[[0]*(d+2) for j in range(2)] for ell in range(L)]
    seen=0
    for ell,k in vectors(n,L):
        seen+=1
        check(ell>=0,"negative shell")
        x=[m*b+1 for b in k[:-1]]+[m*k[-1]]
        # Each linear factor has coefficient sum at most bound. The
        # derivative replaces one of m factors by mn and sums the results.
        bound=max(x)-min(x)+m*(max(w)-min(w))
        bits=(2*(1+m*m*n)*bound**p).bit_length()
        base=1<<bits
        z=[v+base*h*m for v,h in zip(x,w)]
        head=prod(a-b for a,b in combinations(z[:-1],2))
        tail=1
        slope=0
        for a in z[:-1]:
            slope=slope*(a-z[-1])+tail
            tail*=a-z[-1]
        f,g=head*tail,head*slope*m*n
        u=-2*sum(a*b for a,b in zip(w,k))
        A,B=out[ell]
        for i in range(d,-1,-1):
            f,cf=divmod(f+(base>>1),base)
            g,cg=divmod(g+(base>>1),base)
            cf-=base>>1
            cg-=base>>1
            c=(-1)**n*u**i
            A[i]+=c*cf
            B[i]+=c*cg
            B[i+1]+=c*cf*(2*n*k[-1])*(i+1)
    for pair1,pair2 in zip(primary,out):
        for t,row in enumerate(pair2):
            test=[Q(x,factorial(i)*m**p)/scale for i,x in enumerate(row)]
            check(test==pair1[t],"wrapped coefficients")
    print("  Alternate direction and integer substitution:",seen,"lifts",flush=True)


def weights(n,J):
    # Build the shifted highest weight from its smallest entry, pruning
    # by completion with consecutive integers. Widening a gap only increases
    # the sum of squared pairwise differences.
    cap=J+n*n*(n*n-1)//12
    def rec(seq,s,ss):
        missing=n-len(seq)-1
        u=missing*(missing+1)//2
        v=missing*(missing+1)*(2*missing+1)//6
        a=seq[-1]+1
        while True:
            S=s+(missing+1)*a+u
            R=ss+(missing+1)*a*a+2*a*u+v
            j=n*R-S*S
            if j>cap:
                return
            if not missing:
                yield (seq+(a,))[::-1],S-n*(n-1)//2,j-cap+J
            else:
                yield from rec(seq+(a,),s+a,ss+a*a)
            a+=1
    yield from rec((0,),0,0)

def folded(n,J,rows):
    # Differentiate the Weyl quotient before reducing powers modulo m.
    # After multiplying by (1-z^(-n))^(m+1) the numerator is a two-term
    # expression per omitted coordinate. This needs no series division.
    m=n-1
    bm=prod(factorial(i) for i in range(1,m))
    bn=bm*factorial(m)
    result=[[0]*m for j in range(J+1)]
    count=0
    for x,size,j in weights(n,J):
        count+=1
        sign=(-1)**m
        v=result[j]
        vand=prod(a-b for a,b in combinations(x,2))
        den=bn*bm
        for a in x:
            k=size-n*a
            divisor=prod(a-b for b in x if a!=b)
            c,rem=divmod(sign*vand*vand,den*divisor)
            check(not rem,"minor")
            v[k%m]+=k*c
            v[(k-n)%m]-=(k+m*n)*c
    for v,w in zip(rows,result):
        expected=v[:]
        for i in range(m+1):
            expected=[x-y for x,y in zip(expected,expected[1:]+expected[:1])]
        check(expected==w and sum(v)==0,"folded character derivative")
    print("  Differentiated quotient confirmed:",count,"representations",flush=True)


if __name__=="__main__":
    for n in (list(map(int,sys.argv[1:])) or TABLE):
        t,T,L,J,*_=TABLE[n]
        unpack(n,L,small(n))
        folded(n,J,large(n))
    print("All alternate coefficient checks passed.")
