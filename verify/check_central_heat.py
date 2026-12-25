"""Ball checks for central-heat.tex. Requires python-flint 0.9.0.

All Gaussian sums include tail bounds. Rates and probabilities are
computed by interval linear solves, without using the asserted signs.
For SU(n) compare the character sum, the Gaussian determinant, and
the flat torus at bracketed zeros of the determinant.
"""
from collections import Counter
from fractions import Fraction as Q

from flint import acb, acb_mat, arb, arb_mat, arb_poly, ctx

from check_radial_values import characters
from check_zero_contraction import ball, brackets, minor


M = 26


def gaussian(u, T):
    """Finite Laurent coefficients and T derivative, offset by M."""
    assert abs(u) <= 1
    squares = [(k+u)*(k+u) for k in range(-M, M+1)]
    a = [(-T*v).exp() for v in squares]
    return arb_poly(a), arb_poly([-v*w for v, w in zip(squares, a)])


def error(n, T):
    # Absolute l1 bounds for each omitted tail and each full factor
    # including the possible derivative. The shift satisfies |u| <= 1.
    ratio = 4*(-T*(2*M+1)).exp()
    assert ratio < 1
    tail = 2*(M+2)**2*(-T*M*M).exp()/(1-ratio)
    B = (2*M+1)*(M+1)**2+tail
    # At most n products each with n possible omitted factors.
    return arb(0, n*n*tail*B**(n-1))


def type_a(y, T):
    n = len(y)
    assert sum(y).contains(0)
    total, deriv = arb_poly([1]), arb_poly([])
    for v in y:
        a, da = gaussian(v, T)
        deriv = deriv*a+total*da
        total *= a
    err = error(n, T)
    p, dp = [], []
    for j in range(n):
        k = j if 2*j <= n else j-n
        s = arb(k*k)/n
        w = (T*s).exp()
        c = total[n*M+k]+err
        p.append(w*c)
        dp.append(w*(deriv[n*M+k]+err+s*c))
    return p, dp


def type_d(y, T):
    # D_n = integral vectors of even sum. Labels 0,e,h,h+e with
    # e a unit vector and h = (1/2,...,1/2). Thus 2h = n e mod D_n.
    err = error(len(y), T)
    p, dp = [], []
    for shift in (0, arb(1)/2):
        total, deriv = arb_poly([1]), arb_poly([])
        for v in y:
            a, da = gaussian(v-shift, T)
            deriv = deriv*a+total*da
            total *= a
        for j in range(2):
            p.append(sum(total[k] for k in range(j, len(total), 2))+err)
            dp.append(sum(deriv[k] for k in range(j, len(deriv), 2))+err)
    return p, dp


def normalize(p, dp):
    z = sum(p)
    assert all(x > 0 for x in p)
    v = [x/z for x in p]
    return v, [(dx-x*sum(dp))/z for x, dx in zip(v, dp)]


def quotient(p, q, kind, n):
    def difference(i, j):
        if kind == 'A':
            return (i-j) % n
        b, a = divmod(i//2-j//2, 2)
        return 2*a+(i-j+b*n) % 2

    m = len(p)
    mat = arb_mat([[p[difference(i, j)] for j in range(m)] for i in range(m)])
    return [x[0] for x in mat.solve(arb_mat([[x] for x in q])).tolist()]


def test_flat(count):
    for kind, start, sample in [('A', 2, type_a), ('D', 4, type_d)]:
        for n in range(start, 13):
            last = None
            for r in (24, 12, 6, 3, 1):
                T = arb(r)
                t = arb.pi()**2/T
                p, dp = normalize(*sample([arb(0)]*n, T))
                rates = quotient(p, [-T/t*x for x in dp], kind, n)
                assert sum(rates).contains(0) and rates[0] < 0
                assert all(v > 0 for v in rates[1:]), (kind, n, r, rates)
                count[kind+' rates'] += len(p)-1
                if last is not None:
                    h = quotient(last, p, kind, n)
                    assert sum(h).contains(1) and all(v > 0 for v in h)
                    count[kind+' time steps'] += 1
                last = p
                for scale in (2*n, 2**32):
                    y = [arb(i)/scale for i in range(n)]
                    if kind == 'A':
                        y = [v-sum(y)/n for v in y]
                    q, _ = normalize(*sample(y, T))
                    h = quotient(p, q, kind, n)
                    assert sum(h).contains(1) and all(v > 0 for v in h)
                    count[kind+' interpolations'] += 1


def spectral(y, T):
    n = len(y)
    L, terms, tail = characters(n, arb.pi()**2/T, arb('1e-52'))
    h = [acb(1)]+[acb(0)]*(L+n)
    for v in y:
        z = acb(2*v).exp_pi_i()
        for j in range(1, len(h)):
            h[j] += z*h[j-1]
    coeff = [acb(0)]*n
    for indices, factor in terms:
        j = sum(k+i for i, k in enumerate(indices)) % n
        rows = [[h[k+r] if k+r >= 0 else 0 for r in range(len(indices))]
                for k in indices]
        d = acb_mat(rows).det() if rows else acb(1)
        if not (abs(d.real.rad())+abs(d.imag.rad()) < arb("1e-90")):
            d = minor(rows)
        coeff[j] += factor*d
    result = []
    for j in range(n):
        z = acb(arb(-2*j)/n).exp_pi_i()
        v = sum(c*z**k for k, c in enumerate(coeff))
        assert v.imag.contains(0)
        result.append(v.real+arb(0, tail))
    return result


def folded(y, T):
    # Discrete Fourier transform on n roots of unity. This folds
    # all coefficients in one congruence class. Divide out the
    # exact folded scalar Gaussian, including its turn derivative.
    n = len(y)
    R = 35
    # First omitted term for moments of degree at most n:
    # |k+v|^b <= (|k|+1)^n and |k+v| >= |k|-1. At v=0 the same
    # majorant works for the scalar Gaussian with parameter T/n.
    def tail(a):
        ratio = 2**n*(-a*(2*R+1)).exp()
        assert ratio < 1
        return arb(0, 2*(R+2)**n*(-a*R*R).exp()/(1-ratio))

    err = acb(tail(T), tail(T))
    B = [[arb(0)]*n for _ in range(n+1)]
    assert sum(y).contains(0) and all(abs(x) < 1 for x in y)
    for s in range(n):
        w = acb(arb(2*s)/n).exp_pi_i()
        p = (-1)**(n-1)*w
        rows, raised = [], []
        for x in y:
            h = [err]*(n+1)
            for k in range(-R, R+1):
                u = k+x
                a = p**k*(-T*u*u).exp()
                for l in range(n+1):
                    h[l] += a
                    a *= u
            rows.append(h[:-1])
            raised.append([l*h[l-1]-2*T*h[l+1] for l in range(n)])
        for i in range(n+1):
            a = rows.copy()
            if i < n:
                a[i] = raised[i]
            d = acb_mat(a).det()
            for j in range(n):
                B[i][j] += (w**(-j)*d).real/n

    value, logs = [], []
    for j, v in enumerate(B[n]):
        c = tail(T/n)
        dc = tail(T/n)*2*T/n
        for k in range(-R, R+1):
            if k % n == j:
                u = (-T*k*k/n).exp()
                c += u
                dc -= u*2*T*k/n
        value.append(v/c)
        logs.append([B[i][j]/v-dc/c for i in range(n)])
    D = [[arb(1)/n-(logs[(j+1) % n][i]-logs[j][i])/(2*T)
          for i in range(n)] for j in range(n)]
    return value, D


def test_group(count):
    for n in range(2, 7):
        turns = [Q(3*(2*i+1-n), 8*n) for i in range(n)]
        turns[-1] += Q(1, 20)
        turns[-2] -= Q(1, 20)
        y = list(map(ball, turns))
        for r in (2, 4):
            T = arb(r)
            eig = spectral(y, T)
            values, D = folded(y, T)
            # Direct negative real root brackets of the raw series.
            v = brackets(turns, T)
            assert (sum(v)-arb(n)/2).contains(0)
            flat, _ = type_a([x-arb(1)/2 for x in v], T)
            base, _ = normalize(*type_a([arb(0)]*n, T))
            q = [x/sum(eig) for x in eig]
            weights = quotient(base, q, 'A', n)
            assert all(w > 0 for w in weights)
            rho = (-2*arb(3*n).sqrt()*(2/(T.exp()-1))).exp()
            for j in range(n):
                for b in [flat, values]:
                    err = q[j]-b[j]/sum(b)
                    assert err.contains(0) and abs(err) < arb('1e-48')
                count['central probabilities'] += 1
                assert sum(D[j]).contains(1)
                assert sum(row[j] for row in D).contains(1)
                assert all(d > (1-rho)/n for d in D[j])
                count['matrix entries'] += n
            for k in range(1, n):
                assert (q[k]*q[-k]).sqrt()*base[0] > q[0]*base[k]
                assert abs((q[k]/q[0]).log()) < rho*T*k*(n-k)/n
                a = [sum(row[i] for row in D[:k])-arb(k)/n for i in range(n)]
                assert sum(x*x for x in a) < rho*rho*k*(n-k)/n
                count['shift comparisons'] += 1


if __name__ == "__main__":
    ctx.prec = 640
    counts = Counter()
    test_flat(counts)
    test_group(counts)
    print(dict(counts))
