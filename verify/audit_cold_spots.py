"""Second sign check by a Taylor expansion of one exponential sum.

Python 3.10+ and python-flint 0.9. Unlike check_cold_spots.py this
test uses no monotonicity to enclose the determinant on subintervals.
"""
from fractions import Fraction as F
from math import comb
from flint import arb, ctx


def value(a):
    return arb(a.numerator)/a.denominator


def check(test,label):
    if not test:
        raise ArithmeticError(label)


def coefficients():
    # D = K_2(-) K_4(+) - K_2(+) K_4(-), in powers of exp(-t/3).
    # Enumerate by binomial multiplicities, collecting equal frequencies.
    c={}
    for n in range(64):
        for k in range(1-n%2,64,2):
            p=4*n*(n+1)+3*k*(k+3)
            m=comb(n+2,2)-comb(n,2)
            h=comb(k+4,4)-comb(k+2,4)
            c[p]=c.get(p,0)+2*(-1)**n*m*h
    return [(arb(p)/3,arb(v)) for p,v in c.items() if v]


def cover(terms,a,b,sign,tail):
    stack=[(a,b)]
    count=0
    while stack:
        left,right=stack.pop()
        mid=(left+right)/2
        # exp(-x) x^p/p! <= 1 for x>=0. With h=(right-left)/2
        # and h/left<=1/12, the order-40 remainder is bounded by
        # sum |c| / 12^40 on the entire interval.
        if 6*(right-left)<=left:
            m,h=value(mid),value((right-left)/2)
            sums=[arb(0)]*40
            for beta,c in terms:
                w=c*(-beta*m).exp()
                r=beta*h
                for k in range(40):
                    sums[k]+=w
                    w=w*r/(k+1)
            width=sum(abs(s) for s in sums[1:])
            remainder=sum(abs(c) for beta,c in terms)/12**40
            if sign*sums[0]>width+remainder+tail:
                count+=1
                continue
        check(right-left>F(1,10**19),"failed to separate signs")
        stack.extend(((left,mid),(mid,right)))
    print("Taylor cover",sign,count,"intervals")


if __name__=="__main__":
    ctx.prec=212
    terms=coefficients()
    # The omitted terms, including the first derivative, are bounded
    # by 32*(n+1)^5*(k+1)^5*exp(-(n^2+k^2)/16). Sum the two strips.
    series_tail=2*65**5*arb(-256).exp()
    tail=64*series_tail*(64**6+series_tail)
    check(tail<arb("1e-84"),"tail")
    L,R=F(268738483723,10**12),F(268738483724,10**12)
    bracket=arb(value((L+R)/2),value((R-L)/2).upper())
    derivative=sum(-b*c*(-b*bracket).exp() for b,c in terms)
    check(derivative+tail<arb("-0.5"),"derivative")
    print(len(terms),"frequencies. Derivative",derivative)
    cover(terms,F(1,16),L,1,tail)
    cover(terms,R,F(2),-1,tail)
