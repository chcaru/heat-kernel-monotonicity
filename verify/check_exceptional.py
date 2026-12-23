"""Exact root checks and numerical diagnostics for exceptional.tex.

Python 3.10+ with mpmath. Run from the repository root. Nothing here is
required by the analytic proofs. Coordinates of roots are first expressed
in the orthogonal (unnormalized) frame, so all root evaluations are rational.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from mpmath import mp
from check_moving_zeros import zonal


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def scale(c, a):
    return tuple(c*x for x in a)


def add(a, b):
    return tuple(x+y for x,y in zip(a,b))


def model(r):
    if r == 2:
        # Coordinates x = (z1,sqrt(3)*z2). The root (0,2/sqrt(3))
        # is the covector (0,2) in z. The squared lengths of the
        # coordinate vectors are 1 and 3.
        return ((1,3), (F(1), F(1,3)),
                [(0,2), (1,1), (1,-1)],
                [(2,0), (1,3), (1,-3)])
    frame = [(1,0,0,0), (0,1,1,1), (0,1,1,-2), (0,1,-1,0)]
    def dual(a):
        return tuple(dot(v, a) for v in frame)
    e = [tuple(int(i==j) for j in range(4)) for i in range(4)]
    short = [dual(add(e[i],scale(c,e[j])))
             for i,j in combinations(range(4),2) for c in (-1,1)]
    long = [dual(scale(2,v)) for v in e]
    long.extend(dual((1,*s)) for s in product((1,-1),repeat=3))
    return ((1,3,6,2), (F(1), F(1,3), F(1,6), F(1,2)), short, long)


def audit(r):
    lengths, a, short, long = model(r)
    positive = short+long
    roots = set(positive+[scale(-1,v) for v in positive])
    check(len(roots)==(12 if r==2 else 48), "repeated or missing root")
    def inner(v,w):
        return sum(F(x*y,h) for x,y,h in zip(v,w,lengths))
    for v in roots:
        for w in roots:
            k = 2*inner(v,w)/inner(v,v)
            check(k.denominator==1 and add(w,scale(-k,v)) in roots,
                  "reflection or crystallographic condition")
    # Exactly one root vanishes modulo 2*pi on the interior of each face.
    vertices = [a[:j]+(F(0),)*(r-j) for j in range(r+1)]
    for v in positive:
        vals = [dot(v,x) for x in vertices]
        check(0<=min(vals)<max(vals)<=2,"alcove")
    for j in range(r+1):
        vals = [v for v in positive
                if len(set(dot(v,x) for i,x in enumerate(vertices) if i!=j))==1
                and dot(v,vertices[(j+1)%(r+1)]) in (0,2)]
        check(len(vals)==1,"ambiguous face")
        v = vals[0]
        check([i for i,x in enumerate(v) if x]==list(range(max(0,j-1),min(r,j+1))),
              "wrong face normal")
    expected = {2:[(0,0,3,3),(1,0,0,1),(3,0,0,0)],
                4:[(0,0,12,12),(1,0,3,6),(3,0,0,3),(6,0,0,1),(12,4,0,0)]}
    for j,x in enumerate(vertices):
        counts = [0]*4
        for v in positive:
            if dot(v,x) in (0,2):
                left,right = any(v[:j]),any(v[j:])
                check(left!=right,"root straddles Hessian blocks")
                counts[2*int(right)+int(v in short)] += 1
        check(tuple(counts)==expected[r][j],"slice counts")
    print(len(roots),"roots,",r+1,"walls and vertex counts verified exactly.")


def mixed(r):
    _,a,short,long=model(r)
    grid, n = range(1,11), 0
    for u in combinations(grid,r):
        x=[mp.pi*k*b.numerator/(11*b.denominator) for k,b in zip(reversed(u),a)]
        for subset in (short,long):
            weights = [mp.sin(dot(v,x)/2)**-2 for v in subset]
            for i,j in combinations(range(r),2):
                val = -mp.fsum(w*v[i]*v[j] for v,w in zip(subset,weights))
                check(val>0, ("mixed Hessian",r,u,i,j))
                n+=1
    print(n,"mixed logarithmic derivative signs in rank",r)


def d4():
    # Two circle products, differentiated directly in the four frame directions.
    _,a,_,_=model(4)
    n = 0
    for t in map(mp.mpf,[".19",".64","1.6"]):
        for u in combinations(range(1,9),4):
            p,q,r,s = [mp.pi*k*b.numerator/(9*b.denominator)
                       for k,b in zip(reversed(u),a)]
            x = (p,q+r+s,q+r-s,q-2*r)
            grad = [mp.mpf(0)]*4
            for sign in (1,-1):
                data = [zonal(1,t,sign*mp.cos(y),32)[:2] for y in x]
                value = prod(f for f,g in data)
                for i,(f,g) in enumerate(data):
                    grad[i] -= value*sign*mp.sin(x[i])*g/f
            a1,b,c,d = grad
            check(max(a1,b+c+d,b+c-2*d,b-c)<0,"D4 spatial derivative")
            n+=4
    print(n,"direct Fourier derivative signs on the four-torus.")


def cuts():
    n=0
    for d,t in product([1,2,3,6,11],map(mp.mpf,[".13",".31",".6","1.3"])):
        def logs(u):
            x=mp.sin(mp.pi*u/2)
            p,a,*_ = zonal(d,t,x,42)
            q,b,*_ = zonal(d,t,-x,42)
            return mp.log(p/q),mp.log(a/b)
        Z,_=logs(1)
        prev=mp.inf
        for ell in range(2,13):
            z,z2=logs(1/mp.mpf(ell))
            g = Z-(ell-1)*z-z2
            check(prev>g,"ordering of the two-lift tests")
            if d==1:
                if ell==3:
                    check(abs(g)<mp.mpf("1e-57"),"diagonal reflection")
                else:
                    check((3-ell)*g>0,"circle cut")
            prev=g
            n+=1
    print(n,"cut tests including four forced equalities.")


if __name__=="__main__":
    with mp.workdps(88):
        for r in [2,4]:
            audit(r)
            mixed(r)
        d4()
        cuts()
