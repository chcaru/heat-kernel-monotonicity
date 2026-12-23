"""Finite Jacobi zeros, Theorem 4.2. Python 3.10+ with mpmath.

Solve the finite monomial system starting at x^N. This calculation
does not use the infinite-product expression for the multipliers.
Compare to the endpoint kernel computed by a zonal expansion.
"""
from mpmath import mp
from check_moving_zeros import check, series, jet


def finite(p,q,t,N):
    eig=[k*(k-1+p+q) for k in range(N+1)]
    factors=[mp.exp(-t*c) for c in eig]
    # Row k contains the exponents l in the coefficient of x^k.
    # Integrate c_k'+lambda_k c_k=(k+1)(k+p)c_{k+1}, c_k(0)=0.
    rows,deriv=[],[]
    row=[mp.mpf(1)]
    for k in range(N,-1,-1):
        if k<N:
            off=[(k+1)*(k+p)*v/(eig[k]-eig[l]) for l,v in enumerate(row,k+1)]
            row=[-mp.fsum(off)]+off
        terms=[v*factors[l] for l,v in enumerate(row,k)]
        rows.append(mp.fsum(terms))
        deriv.append(-mp.fsum(eig[l]*v for l,v in enumerate(terms,k)))
    scale=mp.rf(p+q,N)/mp.rf(p,N)
    return [v*scale for v in rows],[v*scale for v in deriv]


def shifts(p,q,N):
    a=p+q-1
    if a==0:
        return mp.zeta(2,N+1),mp.zeta(4,N+1)
    S=(mp.digamma(N+1+a)-mp.digamma(N+1))/a
    V=(mp.psi(1,N+1)+mp.psi(1,N+1+a)-2*S)/(a*a)
    return S,V


def root(poly,s):
    return mp.findroot(lambda y:mp.polyval(poly,-y),(s,s*mp.mpf("1.001")),
                       tol=mp.mpf("1e-90"),maxsteps=70)


def experiment(p,q,t):
    poly,vel=series(p,q,t,52)
    positions=[]
    for j in range(3):
        a=mp.sinh((j+mp.mpf(".5"))*t)**2
        b=mp.sinh((j+mp.mpf("1.5"))*t)**2
        if p==q==mp.mpf(".5"):
            s=a
        else:
            s=mp.findroot(lambda y:mp.polyval(poly,-y),(a,b),solver="bisect",
                          tol=mp.mpf("1e-75"),maxsteps=265)
        positions.append(s)
    history=[]
    for N in (24,48,96,192,384):
        S,V=shifts(p,q,N)
        H,Ht=series(p,q,t+S,52)
        P,Pt=finite(p,q,t,N)
        B,_=finite(p,q,t,N+1)
        for x in [mp.mpf(".07"),mp.mpf(".86")]:
            lhs=mp.polyval(P,x)
            q1,d1=jet(B,x,1)
            _,_,d2=jet(B,x,2)
            rhs=q1+(2*x*(1-x)*d2+(p-(p+q)*x)*d1)/((N+1)*(N+p+q))
            check(abs(lhs-rhs)<mp.mpf("1e-85"),"degree identity")
        errors=[]
        for j,s in enumerate(positions):
            w=root(H,s)
            u=root(P,w)
            left=root(B,w)
            check(s<left<u and (j==0 or last<left),"degree interlacing")
            last=u
            _,dx=jet(H,-w,1)
            _,tx,txx=jet(Ht,-w,2)
            tt=-2*w*(1+w)*txx+(p+(p+q)*w)*tx
            approx=w-V*tt/(2*dx)
            check(mp.polyval(Pt,-u)/jet(P,-u,1)[1]>0,"strict finite velocity")
            speed=mp.polyval(vel,-s)/jet(poly,-s,1)[1]
            errors.append((abs(u-s),abs(u-w),abs(u-approx)))
            if N==384:
                check(abs(N*(u-s)/speed-1)<mp.mpf(".09"),"leading position correction")
        history.append([max(err[i] for err in errors) for i in range(3)])
    # In the second example cancellation near degree 48 temporarily
    # depresses the corrected error. Keep all five degrees visible.
    print("N^5 times max corrected error at 24,48,96,192,384:",
          *(mp.nstr(row[2]*N**5,6) for row,N in zip(history,(24,48,96,192,384))))
    orders=[mp.log(x/y,2) for x,y in zip(history[-2],history[-1])]
    print("p,q,t",*(mp.nstr(x,4) for x in (p,q,t)),
          "last doubling orders",*(mp.nstr(x,5) for x in orders))
    check(all(abs(x-y)<mp.mpf(".45") for x,y in zip(orders,(1,3,5))),
          "finite approximation diagnostic")


if __name__=="__main__":
    with mp.workdps(440):
        for pars in [(".5",".5",".43"),(".8","1.25",".68"),("1.4",".6",".36")]:
            experiment(*map(mp.mpf,pars))
