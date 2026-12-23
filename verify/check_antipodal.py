"""Exact finite tests of the coset lemma and numerical quotient diagnostics.

Uses mpmath and the pole expansions of check_rank_one.py. The general
proofs in antipodal.tex and rank-one.tex require no computation.
"""
from itertools import product
from math import prod
from mpmath import mp
from check_rank_one import prepare, check


def subspaces(n):
    # Grow all binary subgroups from the trivial one, discarding duplicates.
    groups = {frozenset({0})}
    for a in range(1,2**n):
        groups.update([H.union(x^a for x in H) for H in groups])
    return groups


def exact(n):
    groups = subspaces(n)
    N = 2**n
    count = 0
    for numerators in product((1,2,3),repeat=n):
        # Each coordinate has denominator 3. The integer weights have
        # common multiplier 3^n. The value 3 includes neutral coordinates.
        w = [prod(v if (x>>i)&1 else 3 for i,v in enumerate(numerators))
             for x in range(N)]
        for H in groups:
            Z = [sum(w[x^a] for a in H) for x in range(N)]
            for x in range(N):
                check(0<Z[x]<=Z[0], "coset ordering")
                diffs = [Z[0]*Z[x^(1<<i)]-Z[x]*Z[1<<i] for i in range(n)]
                check(min(diffs)>=0, "partial sign")
                if Z[x]<Z[0]:
                    check(max(diffs)>0, "strict partial")
                if 3 not in numerators and x not in H:
                    check(Z[x]<Z[0], "nontrivial coset")
                count+=1
    print("binary dimension",n,len(groups),"subgroups,",count,"comparisons")


def radial(d,u,t):
    # The reference series has diameter pi/2. The actual squared radius
    # u changes time by 1/(4u), and the arc in central angles by 1/2.
    return prepare(mp.mpf(d-1),mp.mpf(d-1),60,[t/(4*u)])


def quotient(dims,u,angles,t,subgroup):
    data = []
    for d,l,r in zip(dims,u,angles):
        f = radial(d,l,t)
        data.append([next(f(x/2))[0] for x in (r,mp.pi-r)])
    return mp.fsum(prod(row[(a>>i)&1] for i,row in enumerate(data)) for a in subgroup)


def example(dims,u,angles):
    H = (0,2**len(u)-1)
    ts = list(map(mp.mpf,["0.24","0.4","0.72","1.2"]))
    eps = mp.mpf("1e-13")
    prior = mp.inf
    rises = []
    for t in ts:
        def val(s):
            return quotient(dims,u,[s*r for r in angles],t,H)
        f = val(1)
        slope = (1-val(1-eps)/f)/eps
        cost = t*mp.log(val(0)/f)
        check(0<cost<prior and slope>0,"scaled ratio or first lift")
        prior = cost
        rises.append(slope)
    print(dims,u,"smallest endpoint log derivative",mp.nstr(min(rises),8))


def pair_of_spheres(m, d, u, expected):
    """Check the dimension shift and both slopes by separate methods."""
    u = mp.mpf(u)
    r = mp.pi*(1-u)/2
    eps = mp.mpf("1e-28")
    signs = []
    for t in map(mp.mpf, ("0.06", "0.08", "0.2", "0.35", "0.6", "1", "2")):
        left = radial(m, u, t)
        right = radial(d, 1, t)
        higher = radial(d+2, 1, t)
        a = next(left(mp.pi/2))[0]/next(left(0))[0]
        b = next(higher((mp.pi-r)/2))[0]/next(higher(r/2))[0]
        k, w, *_ = next(right(r/2))
        f, g, *_ = next(right((mp.pi-r)/2))
        check(abs(f*g/(k*w*b)-1) < mp.mpf("1e-52"), "dimension shift")
        signs.append(int(mp.sign(a-b)))

        def kernel(x, y):
            return (next(left(x/2))[0]*next(right(y/2))[0] +
                    next(left((mp.pi-x)/2))[0]*next(right((mp.pi-y)/2))[0])

        for x, y, sign in ((mp.pi, r, -1), (0, mp.pi-r, 1)):
            ratio = (kernel(x, y)-kernel((1-eps)*x, (1-eps)*y))/eps
            pred = next(left(0))[0]*(-k*w/2)*y*sign*(a-b)
            check(abs(ratio/pred-1) < mp.mpf("1e-17"), "terminal slope")
    check((signs[0], signs[-1]) == expected, ("early and late signs", signs))
    if u*(d+1) <= m-1:
        check(min(signs) == 1, "all-time example")
    print("two factors", m, d, mp.nstr(u, 6), "signs", signs)


if __name__=="__main__":
    for n in range(1,5):
        exact(n)
    with mp.workdps(116):
        example([2,3,2],[1,1,1],[mp.pi,0,mp.pi/2])
        for d in [1,2,4]:
            example([d]*4,[2,1,1,1],[mp.pi,0,0,mp.pi/2])
        # Two independent generators with an overlapping coordinate.
        H = [0,3,6,5]
        vals = [quotient([2,3,2],[1,2,1],[mp.pi,mp.pi/5,0],t,H)/
                quotient([2,3,2],[1,2,1],[0,0,0],t,H)
                for t in map(mp.mpf,["0.24","0.45","0.8","1.1"])]
        check(all(0<a<b<1 for a,b in zip(vals,vals[1:])), "overlapping flips")
        times = list(map(mp.mpf,["0.24","0.45","0.8","1.1"]))
        scaled = [t*mp.log(v) for t,v in zip(times,vals)]
        check(all(a<b<0 for a,b in zip(scaled,scaled[1:])), "scaled overlapping flips")
        print("overlapping flips: normalized ratios", [mp.nstr(v,6) for v in vals])
    # The metric concavity check built into prepare() cancels to fourth
    # order at a pole, so the tiny finite-difference angles need extra digits.
    with mp.workdps(180):
        pair_of_spheres(2, 2, "0.25", (1, 1))
        pair_of_spheres(2, 2, "0.5", (1, 1))
        pair_of_spheres(2, 2, "0.75", (1, -1))
