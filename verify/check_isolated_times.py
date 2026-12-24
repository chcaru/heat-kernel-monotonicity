"""Time-axis checks for the three-sphere-product theorem.

Python 3.10+ with python-flint 0.9.0. The inputs to endpoint comparisons
are Fractions. Arb radii enclose the Fourier tails and arithmetic errors.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb

from flint import arb, ctx

from check_isolated import LEFT, TICKS, require, span, symmetric


def ball(t):
    return arb(t.numerator)/t.denominator


@lru_cache(None)
def zonal(m, n):
    # P_j(1/sqrt(2))=u_j / sqrt(2)^j, where P_j(1)=1.
    # Instead of multiplying by the dimension inside the recurrence,
    # return the dimension and the scaled integer/rational numerator.
    a, b = Q(1), Q(1)
    out = []
    for j in range(n):
        d = comb(j+m, m) - comb(j+m-2, m)
        y = a * d / (1 << (j//2))
        out.append((d, y.numerator, y.denominator))
        a, b = b, ((2*j+m+1)*b - 2*(j+1)*a)/(j+m)
    return out


def densities(m, t, n):
    q = (-ball(t)).exp()
    step = q**m
    q2 = q*q
    value = arb(1)
    h = arb(1)/arb(2).sqrt()
    top = bottom = left = right = arb(0)
    for j, (dim, num, den) in enumerate(zonal(m, n)):
        p = dim*value
        a = (num*value)/den
        if j % 2:
            a *= h
        top += p
        bottom += (-p if j % 2 else p)
        left += a
        right += (-a if j % 2 else a)
        value *= step
        step *= q2
    dim = comb(n+m, m) - comb(n+m-2, m)
    require(n >= 2*m and 3*step < arb(1)/2, ("tail", m, t, n))
    tail = symmetric(2*dim*value)
    return top+tail, bottom+tail, left+tail, right+tail


def endpoint(m, t):
    k = (t.denominator+t.numerator-1)//t.numerator
    bits = 100 + 5*k + 2*m
    n = ((k+40+3*m+31)//32)*32
    for _ in range(5):
        with ctx.workprec(bits):
            p, q, a, b = densities(m, t, n)
            _, _, c, d = densities(m+2, t, n)
            if all(x > 0 for x in (p, q, a, b, c, d)):
                first, second = p/q, (a/b)*(c/d)
                if min(first.rel_accuracy_bits(), second.rel_accuracy_bits()) >= 70:
                    return first, second
        n *= 2
        bits *= 2
    raise ArithmeticError(("precision", m, t))


def cover_times(m, lo, hi):
    stack = [(lo, hi, endpoint(m, lo), endpoint(m, hi), 0)]
    count = depth = 0
    while stack:
        a, b, u, v, lev = stack.pop()
        if u[0] < v[1]:
            count += 1
            depth = max(depth, lev)
            continue
        require(lev < 40, ("time", m, a, b))
        c = (a+b)/2
        h = endpoint(m, c)
        stack.extend(((a, c, u, h, lev+1), (c, b, h, v, lev+1)))
    return count, depth


LATE = 20


def late_jet(m, q):
    """Return normalized scalar T and its derivative in q for q<=0.68."""
    rows = []
    for dim, at_one in ((m, True), (m, False), (m+2, False)):
        row = [[arb(0), arb(0)], [arb(0), arb(0)]]
        for j, (d, num, den) in enumerate(zonal(dim, LATE)):
            c = arb(d) if at_one else arb(num)/den
            if j % 2:
                if not at_one:
                    c /= arb(2).sqrt()
                c /= m+1
            k = j*(j+dim-1) - (j % 2)*m
            row[j % 2][0] += c*q**k
            if k:
                row[j % 2][1] += c*k*q**(k-1)
        for v in row:
            for i in (0, 1):
                v[i] += symmetric(arb(1)/10**18)
        rows.append(row)
    (a,b), (c,d), (e,f) = rows
    w = ((m+1)**2*q**(2*m), 2*m*(m+1)**2*q**(2*m-1))
    def term(u, v, *more):
        y = u[0]*v[0], u[0]*v[1]+u[1]*v[0]
        return term(y, *more) if more else y
    minus, plus, other, last = term(b,c,e), term(a,d,e), term(a,c,f), term(w,b,d,f)
    return tuple(-minus[k]+plus[k]+other[k]-last[k] for k in (0, 1))


def late(m):
    # Bind T to its unique zero in the previously verified bracket.
    left = (-arb(LEFT[m-2]+1)/TICKS).exp()
    right = (-arb(LEFT[m-2])/TICKS).exp()
    stack = [(Q(0), Q(17, 25), 0)]
    count = depth = 0
    while stack:
        lo, hi, lev = stack.pop()
        f, df = late_jet(m, span(ball(lo), ball(hi)))
        if (df > 0 or (f < 0 and ball(hi) < left) or
                      (f > 0 and ball(lo) > right)):
            count += 1
            depth = max(depth, lev)
            continue
        require(lev < 40, ("late time", m, lo, hi))
        middle = (lo+hi)/2
        stack.extend(((lo, middle, lev+1), (middle, hi, lev+1)))
    return count, depth


def middle():
    # Rational subdivision in s=m*t for all m>=256.
    e = [12, 13, 14, 16, 20, 24, 32, 64]
    for lo, hi in zip(e, e[1:]):
        a, b = arb(lo)/4, arb(hi)/4
        r = ((a/64).exp()-1)*257*(-a).exp()/(2*(1-257*(-a).exp()/128))
        R = ((b/64).exp()-1)/2
        U = arb.pi()**2*b.exp()/(4*b*b)
        require(arb(2).sqrt()*r < 1 and U > 1, ("domain", lo, hi))
        loss = r*(1+(U-1)/(2*r)).log()
        cost = 2*R*(arb(2).sqrt()*r).atanh()/r
        room = 2*arb(2).sqrt()-2-loss-cost
        require(room > arb(2)/100, ("middle", lo, hi, room))
    print("Uniform bounds for 3 <= mt <= 16 verified")


@lru_cache(None)
def half_coefficients(dim):
    # Zonal coefficients at z = 1/2.
    a, b = Q(1), Q(1, 2)
    out = []
    for j in range(LATE):
        d = comb(j+dim, dim)-comb(j+dim-2, dim)
        out.append((d, d*a))
        a, b = b, ((2*j+dim+1)*b/2-(j+1)*a)/(j+dim)
    return out


def four_test(m, q):
    # Isolate the first two coefficients of the even/odd parts and
    # divide the remaining series by q^2 before interval evaluation.
    def pair(dim, at_one):
        x = y = arb(0)
        for j, (d, u) in enumerate(half_coefficients(dim)):
            if j == 0 or (dim == m and j == 1):
                continue
            a = arb(d) if at_one else ball(u)
            k = j*(j+dim-1)-2
            if j % 2:
                y += (a/(m+1))*q**(k-m)
            else:
                x += a*q**k
        err = symmetric(arb(1)/10**18)
        return x+err, y+err
    x1, y1 = pair(m, True)
    xc, yc = pair(m, False)
    xd, yd = pair(m+2, False)
    q2 = q*q
    e1, o1 = 1+q2*x1, 1+q2*y1
    ec, oc = 1+q2*xc, arb(1)/2+q2*yc
    ed, od = 1+q2*xd, q2*yd
    return (ed*ec*(2*yc*e1+x1-y1*ec-xc) + e1*ec*ec*yd
            + (m+1)**2*q**(2*m-2)*(e1*oc*oc*od-o1*oc*oc*ed-2*o1*ec*oc*od))


def four():
    count = depth = 0
    for m in range(2, 25):
        stack = [(Q(0), Q(17, 25), 0)]
        while stack:
            a, b, k = stack.pop()
            if four_test(m, span(ball(a), ball(b))) > 0:
                count += 1
                depth = max(depth, k)
                continue
            require(k < 45, ("four", m, a, b))
            h = (a+b)/2
            stack.extend(((a,h,k+1), (h,b,k+1)))
    print("Four-factor late intervals:", count, "maximum depth", depth)


def constants():
    # Endpoints of scalar estimates used outside the finite covers.
    q = arb(17)/25
    require((-arb(2)/5).exp() < q, "late range")
    require(2*27**20*20*45*q**397 < arb(1)/10**18, "degree 20")
    x = (-25*arb.pi()**2/2).exp()
    require(arb.pi()/4-arb.pi()*x/(1-x)**2 > arb(78)/100, "circle slope")
    for num in (25*(arb(38)/100)**2, (arb(26)**2/25)*(arb(4)/5)**2*(-arb(8)/5).exp()):
        require(num/(arb.pi()**2/4+arb(1)/2) > arb(3).log(), "mt<=1")
    require(256*9*(-arb(6)).exp()/(arb.pi()**2/4+arb(3)/2) > arb(3).log(), "mt<=3")
    eta = arb(14)/1000
    require(258*(-arb(10)).exp() < eta and 259*(-arb(16)).exp() < eta,
            "late envelope")
    rho = arb(2).sqrt()-1
    require(44*eta**2+rho < arb(435)/1000, "first localization")
    require(200*25*28**2*(arb(435)/1000)**25 < arb(1)/100, "time derivative")
    require(44*28**2*(arb(435)/1000)**25+rho < arb(416)/1000,
            "second localization")
    require(120*28**2*(arb(416)/1000)**25 < arb(1)/(27*28), "gap")
    require(50*(28*q**24)**2 < arb(1)/2, "four-factor remainder")
    print("Scalar envelope checks passed")


def main():
    ctx.prec = 128
    constants()
    middle()
    four()
    total = late_total = depth = late_depth = 0
    for m in range(2, 256):
        if m < 25:
            # Elementary early-time bound after taking exp. For m>2
            # the factor 1.25 works through dimension 24.
            k = 512 if m == 2 else 256
            coeff = arb(13)/10 if m == 2 else arb(5)/4
            require(coeff*arb(k).sqrt()*(arb(k)/m)**(arb(m-2)/2) >
                    3**(2*(m//2)+1)*(arb(2)/100).exp(), ("early", m))
            start = Q(1, 512 if m == 2 else 256)
            stop = Q(2, 5)
            count, level = late(m)
            late_total += count
            late_depth = max(late_depth, level)
        else:
            start, stop = Q(1, m), Q(10, m)
        count, level = cover_times(m, start, stop)
        total += count
        depth = max(depth, level)
        zonal.cache_clear()
        if m in (2, 24, 64, 128, 192, 255):
            print("Through m =", m, "time intervals", total, flush=True)
    print("Endpoint comparisons:", total, "maximum depth", depth)
    print("Late intervals:", late_total, "maximum depth", late_depth)


if __name__ == "__main__":
    main()
