"""Spectral diagnostics for rank-one.tex, with diameter pi/2.

Run with Python 3.10+ and mpmath. A pole expansion in Jacobi polynomials
is differentiated before taking logs. These finite tests do not prove
the maximum principle, the global inequalities or bounds on truncation.
"""
from mpmath import mp


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def basis(nmax, a, b, z):
    # Classical Jacobi polynomials P_n^(a,b)(z).
    h = a+b
    p = [mp.mpf(1), (a-b+(h+2)*z)/2]
    for n in range(2, nmax+1):
        s = 2*n+h
        p.append(((s-1)*(s*(s-2)*z+a*a-b*b)*p[-1]
                  -2*(n+a-1)*(n+b-1)*s*p[-2])/(2*n*(n+h)*(s-2)))
    return p


def prepare(A,B,N,times):
    a,b = (A-1)/2,(B-1)/2
    h = a+b+1
    at_one = basis(N,a,b,mp.mpf(1))
    # P_n(1)^2 / ||P_n||^2 for probability measure.
    mass = [mp.mpf(1)]+[(2*n+h)*mp.rf(h+1,n-1)*mp.rf(a+1,n)/
                         (mp.factorial(n)*mp.rf(b+1,n)) for n in range(1,N+1)]
    eig = [4*n*(n+h) for n in range(N+1)]
    weights = [[c*mp.exp(-t*e) for c,e in zip(mass,eig)] for t in times]
    def at(r):
        z = mp.cos(2*r)
        c = [z,-2*mp.sin(2*r),-4*z,8*mp.sin(2*r)]
        columns = []
        for j in range(4):
            v = basis(N-j,a+j,b+j,z)
            columns.append([mp.mpf(0)]*j + [mp.rf(n+h,j)*v[n-j]/(2**j*at_one[n])
                                             for n in range(j,N+1)])
        for t,w in zip(times,weights):
            f,g,l,p = [mp.fdot(w,y) for y in columns]
            k1 = c[1]*g/f
            k2 = (c[2]*g+c[1]**2*l)/f
            k3 = (c[3]*g+3*c[1]*c[2]*l+c[1]**3*p)/f
            second = k2-k1*k1
            third = k3-3*k1*k2+2*k1**3
            if not r:
                lam = mp.fdot(w,eig)/mp.fsum(w)/(A+1)
                check(0<lam<1/(2*t), "diagonal constant")
                check(abs(second+lam)<mp.mpf("1e-65"), "heat trace")
                fourth = (16*g+48*l)/f-3*k2**2
                slope = -(mp.fdot(w,[e*e for e in eig])/f-((A+1)*lam)**2)/(A+1)
                rhs = -(1+A/3)*fourth-2*lam**2-2*(A/3+B)*lam
                check(abs(slope-rhs)<mp.mpf("1e-62"), "pole evolution")
            elif r<mp.pi/2:
                dt = -mp.fdot(w,[x*y for x,y in zip(eig,columns[0])])/f
                dr = second+k1*k1+(A*mp.cot(r)-B*mp.tan(r))*k1
                check(abs(dt-dr)<mp.mpf("1e-59"), "radial heat equation")
                drdt = -mp.fdot(w,[x*y for x,y in zip(eig,columns[1])])*c[1]/f
                check(k1+t*(drdt-k1*dt)>0, "scaled logarithmic slope")
                cost = mp.log(mp.fsum(w)/f)
                check(2*cost*second+k1**2>0, "strict metric concavity")
            yield f,k1,second,third
    return at


def sample(A,B,N):
    times = list(map(mp.mpf,["0.035","0.08","0.17","0.36"]))
    at = prepare(mp.mpf(A),mp.mpf(B),N,times)
    grid = 20
    D = mp.pi/2
    data = [list(at(D*j/grid)) for j in range(grid+1)]
    gaps,thirds = [],[]
    for i,t in enumerate(times):
        f = lambda j: data[j][i][0]
        pole = data[0][i][2]
        for j in range(1,grid):
            v,g,l,q = data[j][i]
            check(v>0 and g<0 and l>g/(D*j/grid)>pole and q>0,
                  "derivative inequalities")
            thirds.append(q)
        for j in range(1,grid+1):
            for k in range(1,j+1):
                # c and its image lie on a geodesic through a and b.
                u = min(j+k,2*grid-j-k)
                gap = mp.log(f(u)*f(j-k)*f(0)**2/(f(j)*f(k))**2)
                gaps.append(gap)
        if not A and not B:
            for j in range(grid+1):
                r = D*j/grid
                wrap = mp.pi/mp.sqrt(4*mp.pi*t)*mp.fsum(
                    mp.exp(-(r+n*mp.pi)**2/(4*t)) for n in range(-15,16))
                check(abs(f(j)/wrap-1)<mp.mpf("1e-55"), "circle images")
    check(min(gaps)>0, "geodesic four-factor inequality")
    return thirds,gaps


def parameters():
    times = list(map(mp.mpf,["0.04","0.13","0.3"]))
    cases = [(0,0),(1,0),(1,1),(3,1),(7,3),(15,7)]
    kernels = [prepare(mp.mpf(a),mp.mpf(b),48,times) for a,b in cases]
    for j in range(1,20):
        r = mp.pi*j/40
        data = [list(at(r)) for at in kernels]
        for a,b in zip(data,data[1:]):
            for u,v in zip(a,b):
                check(u[1]<v[1], "Jacobi parameter order")
    print("Parameter comparisons passed.")


if __name__=="__main__":
    with mp.workdps(90):
        parameters()
        for name,A,B in [("circle",0,0),("S2",1,1),("RP2",1,0),("CP2",3,1),
                         ("HP2",7,3),("Cayley",15,7),("Jacobi","0.3","2.7")]:
            a,b = sample(A,B,38)
            c,d = sample(A,B,55)
            err = max(abs(x/y-1) for x,y in zip(a+b,c+d))
            check(err<mp.mpf("1e-40"), "compare truncations")
            print(name,len(c),"third derivatives, min",mp.nstr(min(c),6),
                  len(d),"log gaps, min",mp.nstr(min(d),6),
                  "max relative change",mp.nstr(err,4))
