"""Compare the winding mean from its CDF with two mixed derivatives.

Run python verify/check_projection_mean.py with python-flint 0.9.0.
The CDF calculation uses the proved indexing, quasi-periodicity and
diagonal cancellation of su-projections, but neither the mean identity
nor the sign theorem. It sums both infinite tails with rigorous error
bounds. Point checks are separate from the proof for all times.
"""
from flint import arb, ctx, fmpq as Q

from check_heat_normalization import gaussian
from check_su_feet_characters import cutoff, evaluate, levels, spectrum


def coefficient(y, k, T, **opts):
    return gaussian(y, k, T, target="1e-110", **opts)[0]


def periodic(y, T, marked):
    """One centered period of G_k = exp(T(k+D)^2/n) A_k and its D derivative.

    A common sine denominator is held fixed. The missing common log
    derivative cancels in all probability ratios. For H set D=0.
    """
    n, D = len(y), arb(y[-1])
    table = {}
    for k in range(-(n//2), n-n//2):
        u = coefficient(y, k, T)
        assert u > 0
        slope = coefficient(y, k, T, mark=True)/u + 2*T*(k+D)/n if marked else arb(0)
        table[k % n] = u*(T*(k+D)**2/n).exp(), slope
    return table


def tilted(table, T, D):
    """Prepare series for H or A at log radii Y in [0,2T].

    The bound covers the series, its first k moment, and both D
    derivatives. For |k|=q the exponential is bounded by
    exp(-T(q-1)^2/n + 2Tq). Consecutive ratios decrease.
    """
    n = len(table)
    assert 0 <= D <= 1
    C = sum(abs(a)*(1+abs(b)+2*T/n) for a, b in table.values())

    def bound(q):
        return C*(q+1)**2 * (-T*(q-1)**2/n + 2*T*q).exp()

    for L in range(2*n+2, 200):
        ratio = bound(L+1)/bound(L)
        if ratio < 1:
            error = 2*bound(L)/(1-ratio)
            if error < arb("1e-95"):
                break
    else:
        raise ArithmeticError("tilted series")
    terms = []
    for k in range(1-L, L):
        a, b = table[k % n]
        terms.append((k, a*(-T*(k+D)**2/n).exp(), b-2*T*(k+D)/n))
    return terms, arb(0, error)


def zeros(m, T):
    """Prove m disjoint sign brackets in (0,2T) with the paper's labels."""
    H = periodic([Q(0)]*m, T, False)
    terms, error = tilted(H, T, arb(0))

    def sign(y):
        # Laurent evaluation at -exp(y) by Horner's method.
        z = -y.exp()
        v = arb(0)
        for _, a, _ in reversed(terms):
            v = v*z + a
        v = v*z**terms[0][0] + error
        return 1 if v > 0 else (-1 if v < 0 else 0)

    # Odd grid size avoids the symmetry point when m is odd.
    steps = 64*m+1
    grid = [2*T*i/steps for i in range(steps+1)]
    signs = [sign(y) for y in grid]
    assert all(signs)
    roots = []
    for i in range(steps):
        if signs[i] == signs[i+1]:
            continue
        a, b = grid[i], grid[i+1]
        while not b-a < arb("1e-65"):
            c = (a+b)/2
            sc = sign(c)
            if not sc:  # e.g. the exact central root T
                c = (2*a+b)/3
                sc = sign(c)
            assert sc
            if sc == signs[i]:
                a = c
            else:
                b = c
        roots.append(a + arb(0, b-a))
    assert len(roots) == m and all(0 < y < 2*T for y in roots)
    assert all(a < b for a, b in zip(roots, roots[1:]))
    # Shifting the indexing by one changes the sum by 2T.
    diff = sum(roots)-m*T
    assert diff.contains(0) and abs(diff) < T
    return roots


def moments(data, y):
    """h_A(y) and d_D h_A(y) with y fixed. Use the quotient rule."""
    terms, error = data
    p = q = dp = dq = arb(0)
    for k, a, b in terms:
        v = a*(k*y).exp()
        p += v
        q += k*v
        dp += b*v
        dq += k*b*v
    p, q, dp, dq = (u+error for u in (p, q, dp, dq))
    assert p > 0
    h = q/p
    dh = (dq-h*dp)/p
    # The Jacobi identity implies exact cancellation of the diagonal
    # in 1+d_D tau_i for i>=0. Also check it by actual differentiation.
    assert (dh+1).contains(0) and abs(dh+1) < arb("1e-45")
    return h, dh


def half_sum(sign, j, T, D, A, y, h, dh):
    """One residue class of indices, one half-line of CDF terms.

    sign=-1 uses k=j-l and i>=0. sign=+1 uses k=j+l and i<0.
    For q>=0 shift y by -sign*2Tq and h by -sign*nq. The factor
    multiplying exp(-2Tlq) is affine in q, summed exactly below.
    """
    n = len(A)
    if sign == 1:
        y, h = y-2*T, h-n
    assert sign*y < 0
    a, b = A[j % n]
    c = j+D
    # For l>|c| bound the ratio by C exp(-T(l-|c|)^2/n) before
    # using exp(sign*l*y) <= 1. Its log derivative is at most
    # B*(1+l). Use d for both geometric denominators.
    C = sum(v for v, _ in A.values()) * (T*c*c/n).exp()/a
    B = 2*sum(abs(z) for _, z in A.values()) + 2*T/n
    d = 1-(-2*T).exp()
    C *= (abs(dh) + B*(abs(h-j)+1+n/d))/d

    def bound(ell):
        return C*(1+ell)**2*(-T*(ell-abs(c))**2/n).exp()

    total = arb(0)
    for ell in range(1, 200):
        if ell > abs(c):
            ratio = bound(ell+1)/bound(ell)
            if ratio < 1 and bound(ell)/(1-ratio) < arb("1e-60"):
                return total + arb(0, bound(ell)/(1-ratio))
        k = j+sign*ell
        u, v = A[k % n]
        f = u/a * (-T*((k+D)**2-c*c)/n + sign*ell*y).exp()
        log_deriv = v-b-2*T*sign*ell/n
        r = (-2*T*ell).exp()
        term = dh+(h-k-sign*n*r/(1-r))*log_deriv
        total -= sign*f*term/(1-r)
    raise ArithmeticError("winding mean")


def from_cdf(j, T, y, roots):
    """Sum 1_{i>=0} - Pr(L_j<=i), starting with the differentiated tails."""
    D = arb(y[-1])
    A = periodic(y, T, True)
    data = tilted(A, T, D)
    total = arb(0)
    for root in roots:
        h, dh = moments(data, root)
        for sign in (-1, 1):
            part = half_sum(sign, j, T, D, A, root, h, dh)
            assert sign*part < 0
            total += part
    return total


def from_lifts(j, T, y):
    """Direct D and T,D derivatives, without using the CDF or its zeros.

    Applying d_T to a row replaces x^p by -x^(p+2) before confluence.
    All replacements except the highest two produce a repeated row.
    The D derivative of the common denominator cancels in d_T d_D log.
    """
    n, D = len(y), arb(y[-1])
    a = coefficient(y, j, T)
    b = coefficient(y, j, T, mark=True)
    c = -sum(coefficient(y, j, T, advance=i) for i in (0, 1))
    d = -sum(coefficient(y, j, T, advance=i, mark=True) for i in (0, 1))
    sine = (n-1)*arb.pi()*D.cos_pi()/D.sin_pi()
    return b/a - sine + 2*T*(j+D)/n, (d-b*c/a)/a + 2*(j+D)/n


def check(n, time, points):
    T = arb(time)
    m = n-1
    roots = zeros(m, T)
    L, remainder = cutoff(n, T, arb("1e-37"))
    series = levels(n, T, spectrum(n, L))
    for j, p, q in points:
        y = [Q(0)]*m+[Q(p, q)]
        D = arb(y[-1])
        mean = from_cdf(j, T, y, roots)
        slope, mixed = from_lifts(j, T, y)
        a, b = evaluate(n, j, D, series, remainder)
        errors = [slope-a, mixed-b, mean-(m*(j+D)/n+b/2),
                  mean-(m*(j+D)/n+mixed/2)]
        assert all(e.contains(0) and abs(e) < arb("1e-28") for e in errors), errors
        if 0 < 2*j < m and m*p <= j*q:
            assert mean < j
        if m < 2*j < 2*m and m*p >= j*q:
            assert mean > j
        if m*p == j*q:
            if 2*j != m:
                assert (2*j-m)*slope > 0 and (2*j-m)*mixed > 0
            else:
                assert (mean-j).contains(0) and slope.contains(0) and mixed.contains(0)
        worst = sum(abs(e) for e in errors)
        print(f"n={n} T={time} j={j} D={p}/{q} E={mean.str(20)}",
              f"mixed={mixed.str(14)} residual<={worst.upper().str(4)}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    ctx.prec = 512
    check(4, 2, [(1, 1, 3)])
    check(4, 7, [(1, 1, 3), (1, 1, 4), (2, 2, 3), (2, 3, 4)])
    check(4, 10, [(1, 1, 3), (-1, 1, 3), (5, 1, 3)])
    check(5, 8, [(j, j, 4) for j in range(1, 4)])
    check(6, 12, [(j, j, 5) for j in range(1, 5)] + [(2, 1, 5)])
