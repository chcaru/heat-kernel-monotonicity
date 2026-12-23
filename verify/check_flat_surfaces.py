"""Independent image and Fourier checks for flat-surfaces.tex.

Uses mpmath. These finite tests probe the sign, the reflection axes,
the endpoints of the shape range and the join of the two analytic
estimates. They do not supply bounds on the omitted series.
"""
from mpmath import mp


def gaussian(a,b,x,y,t,N):
    # Lattice basis (1,0),(a,b), area b.
    h = 1/(4*t)
    val = dx = dy = mp.mpf(0)
    for j in range(-N,N+1):
        s = y-b*j
        weight = mp.exp(-h*s*s)/(4*mp.pi*t)
        offset = x-a*j
        offset -= mp.nint(offset)
        u = [offset-i for i in range(-N,N+1)]
        w = [mp.exp(-h*r*r)*weight for r in u]
        z = mp.fsum(w)
        val += z
        dx -= 2*h*mp.fdot(w,u)
        dy -= 2*h*s*z
    return val,dx,dy


def harmonic(a,b,x,y,t,N):
    # Fourier wave vectors are (m,(n-ma)/b). Pair opposite frequencies.
    p = 2*mp.pi
    val = 1/b
    dx = dy = mp.mpf(0)
    for m in range(N+1):
        for n in range(1 if m==0 else -N,N+1):
            q = (n-a*m)/b
            c = 2*mp.exp(-p*p*t*(m*m+q*q))/b
            if c < mp.mpf("1e-95"):
                continue
            cosine,sine = mp.cos_sin(p*(m*x+q*y))
            val += c*cosine
            dx -= p*m*c*sine
            dy -= p*q*c*sine
    return val,dx,dy


def test():
    half = mp.mpf("0.5")
    eps = mp.mpf("0.0000001")
    count = 0
    worst = 0
    least = mp.inf
    for a in [mp.mpf(0),eps,mp.mpf("0.27"),half-eps,half]:
        b0 = mp.sqrt(1-a*a)
        for b in [b0,b0+eps,mp.mpf("1.37")]:
            y = b/2-a*(1-a)/(2*b)
            for t in [mp.mpf("0.012"),b*b/12,mp.mpf("0.44")]:
                for x in [mp.mpf(0),half]:
                    v,dx,dy = gaussian(a,b,x,y,t,23)
                    freq = harmonic(a,b,x,y,t,36)
                    err = max(abs(u-z)/v for u,z in zip((v,dx,dy),freq))
                    worst = max(worst,err)
                    if err>mp.mpf("1e-56"):
                        raise ArithmeticError(("check the lattice normalizations",a,b,x,y,t,err))
                    if 0<a<half:
                        signed = (dx if x==0 else -dx)/v
                    elif a==half and x==half and b>b0:
                        signed = -dy/v
                    else:
                        if abs(dx/v)>mp.mpf("1e-64"):
                            raise ArithmeticError("reflection")
                        if x==half and abs(dy/v)>mp.mpf("1e-64"):
                            raise ArithmeticError("rectangular or triangular symmetry")
                        continue
                    if signed <= 0:
                        raise ArithmeticError("wrong component sign")
                    least = min(least,signed)
                    if x==half and max(dx*half+dy*y,-dx*half+dy*y,
                                       dx*(half-a)+dy*(y-b))<=0:
                        raise ArithmeticError("no positive endpoint derivative")
                    count+=1
    print(count,"strict signs. Smallest signed log derivative:",mp.nstr(least,6))
    print("Largest image/Fourier difference divided by kernel:",mp.nstr(worst,6))


if __name__=="__main__":
    with mp.workdps(90):
        test()
