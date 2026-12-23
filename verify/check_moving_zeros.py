"""Spectral diagnostics for moving-zeros.tex. Python 3.10+ and mpmath.

The proofs are analytic. This uses shifted Jacobi expansions and, for
the two-angle test, a separate expansion in elementary zonal polynomials.
All finite sums, signs and comparisons below are diagnostic only.
"""
from math import comb
from mpmath import mp


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)


def series(p, q, t, N):
    # H at 1 against the beta law. Expand the polynomial at x=0.
    c, d = [mp.mpf(0)]*(N+1), [mp.mpf(0)]*(N+1)
    c[0] = mp.mpf(1)
    for n in range(1, N+1):
        eig = n*(n+p+q-1)
        a = (-1)**n*(2*n+p+q-1)*mp.rf(p+q, n-1)*mp.exp(-t*eig)/mp.factorial(n)
        for i in range(n+1):
            c[i] += a
            d[i] -= a*eig
            a *= (i-n)*(i+n+p+q-1)/((p+i)*(i+1))
    return (c[::-1], d[::-1])


def jet(poly, x, n):
    # Taylor coefficients, through order n.
    out = [mp.mpf(0)]*(n+1)
    for v in poly:
        for i in range(n, 0, -1):
            out[i] = out[i]*x+out[i-1]
        out[0] = out[0]*x+v
    return out


def quotient(a, b):
    out = []
    for n in range(len(a)):
        out.append((a[n]-mp.fsum(b[n-j]*q for j,q in enumerate(out)))/b[0])
    return out


def hierarchy(p,q,t,N):
    poly,vel = series(p,q,t,N)
    out = []
    for x in map(mp.mpf, ["0", ".06", ".4", ".95", "1", "1.2"]):
        f,g = jet(poly,x,9),jet(vel,x,9)
        logd = quotient([(k+1)*f[k+1] for k in range(9)],f)
        score = quotient(g,f)
        for k in range(1,10):
            a,b = (-1)**(k-1)*logd[k-1], (-1)**k*score[k]
            check(min(a,b)>0,("derivative signs",p,q,t,x,k))
            out.extend((a,b))
    return out


def roots(p,q,t):
    poly, vel = series(p,q,t,48)
    above, _ = series(p+1,q+1,t,48)
    circle = [mp.sinh((j+mp.mpf("0.5"))*t)**2 for j in range(6)]
    data = []
    for j in range(5):
        if p==q==mp.mpf("0.5"):
            s = circle[j]
        else:
            fun = lambda v: mp.polyval(poly,-v)
            s = mp.findroot(fun, (circle[j],circle[j+1]), solver="bisect",
                            maxsteps=190, tol=mp.mpf("1e-50"))
            check(circle[j]<s<circle[j+1],"circle bounds")
        f,dx = mp.polyval(poly,-s,derivative=True)
        v = mp.polyval(vel,-s)/dx
        check(abs(f/dx)<mp.mpf("1e-44") and v>0,"simple moving zero")
        expected = (p+q)*(p+q+1)/p*mp.exp(-t*(p+q))*mp.polyval(above,-s)
        check(abs(dx/expected-1)<mp.mpf("1e-50"), "dimension shift factor")
        data.append(s)
    return data


def zonal(m, t, z, N):
    # z=cos(angle). Evaluate the zonal mode and its first z derivative,
    # including the Chebyshev recurrence for dimension one.
    a,b = mp.mpf(1),z
    da,db = mp.mpf(0),mp.mpf(1)
    f,g,h,l = a,da,da,da
    for n in range(1,N+1):
        eig = n*(n+m-1)
        mult = (comb(n+m,m)-comb(n+m-2,m))
        w = mult*mp.exp(-t*eig)
        f += w*b
        g += w*db
        h -= eig*w*b
        l -= eig*w*db
        c = 2*n+m-1
        a,b,da,db = b,(c*z*b-n*a)/(n+m-1),db,(c*(b+z*db)-n*da)/(n+m-1)
    return f,g,h,l


def angles(m,t,N):
    # Direct product plus reflected product. Work in radians and
    # differentiate analytically before changing to squared cosine.
    grid = list(map(mp.mpf,["1e-7",".035",".14",".29",".5",".68",".93",".9999999"]))
    grid = [x*mp.pi/2 for x in grid]
    out = []
    for i,a in enumerate(grid):
        for b in grid[:i+1]:
            r,s = a+b,a-b
            x,y = mp.cos(r),mp.cos(s)
            k,kt,kr,ks,ktr,kts = [mp.mpf(0)]*6
            for sign in (1,-1):
                f,g,h,l = zonal(m,t,sign*x,N)
                u,v,w,z = zonal(m,t,sign*y,N)
                k += f*u
                kt += h*u+f*w
                kr -= sign*mp.sin(r)*g*u
                ks -= sign*mp.sin(s)*f*v
                ktr -= sign*mp.sin(r)*(l*u+g*w)
                kts -= sign*mp.sin(s)*(h*v+f*z)
            ar = (ktr-kt*kr/k)/k
            bs = (kts-kt*ks/k)/k
            dx,dy = (ar+bs)/mp.sin(2*a),(ar-bs)/mp.sin(2*b)
            check(min(dx,dy)>0, ("ordered slopes",m,t,a,b))
            out.extend((dx,dy))
    return out


def distant():
    # Use the unscaled Jacobi sum, evaluating at an argument near the
    # predicted zero. Divide by the nth power to stabilize the solve.
    checks = 0
    largest = mp.mpf(0)
    for p,q in ((".25",".1"),("1","1"),("2.25","1.5")):
        p,q = mp.mpf(p),mp.mpf(q)
        for t in map(mp.mpf,[".41",".82"]):
            poly,vel = series(p,q,t,82)
            for n in (12,24,48):
                ell = 2*n+p+q-2
                main = mp.exp(ell*t)/4
                R = main*4*n*(n+p-1)/(ell*(ell+1))
                norm = R*mp.polyval(poly,-R,derivative=True)[1]
                fun = lambda z: mp.polyval(poly,-R*z)/(z**n*norm)
                z = mp.findroot(fun, ("0.99","1.01"),tol=mp.mpf("1e-60"))
                s = R*z
                dx = mp.polyval(poly,-s,derivative=True)[1]
                speed = mp.polyval(vel,-s)/(dx*s)
                a = n*n*abs(s/main-1-(mp.mpf(".5")-q)/n)
                b = n*n*abs(speed-ell)
                largest = max(largest,a,b)
                check(abs(z-1)<mp.mpf(".01") and max(a,b)<8, "distant zero sample")
                checks += 1
    print(checks, "distant zeros. Maximum n^2 times observed error:",mp.nstr(largest,7))


def error(a,b):
    return max(abs(x/y-1) for x,y in zip(a,b))


if __name__=="__main__":
    with mp.workdps(115):
        distant()
        times = list(map(mp.mpf,[".14",".41",".9"]))
        count = pairs = 0
        worst = mp.mpf(0)
        for t in times:
            last = None
            for p,q in [(".5",".5"),(".6",".55"),("1","1"),("1.3","1.15")]:
                now = roots(mp.mpf(p),mp.mpf(q),t)
                if last:
                    check(all(x<y for x,y in zip(last,now)), "parameter comparison")
                last = now
            for p,q in [(".15",".25"),(".21","1.4"),(".5",".5"),("1","1"),("2","4"),("7.2","2.1")]:
                p,q = mp.mpf(p),mp.mpf(q)
                a,b = [hierarchy(p,q,t,N) for N in (37,53)]
                count += len(a)
                worst = max(worst,error(a,b))
            for m in (1,2,3,5,8):
                a,b = [angles(m,t,N) for N in (37,53)]
                pairs += len(a)
                worst = max(worst,error(a,b))
        check(worst<mp.mpf("1e-40"), "spectral convergence")
        print("60 zero speeds and shift identities,",count,"log derivative signs,")
        print(pairs,"angle derivatives. Worst change across cutoffs:",mp.nstr(worst,7))
