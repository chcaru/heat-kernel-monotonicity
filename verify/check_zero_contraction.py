"""Independent ball checks for the circle zero trajectories.

The classification predicts an exponentially small displacement whose
coefficient is fixed by a fundamental character. Check the prediction
in the original, untransformed Gaussian determinant. Bound the infinite
tails of every matrix entry before taking determinants.

Requires python-flint 0.9.0. Newton iteration only proposes intervals.
The sign checks use the original series at both ends.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import comb
from flint import acb, arb, arb_mat, ctx


def ball(x):
    return arb(x.numerator)/x.denominator


def polygon(n, a):
    return [Q(2*j+1-n, 2*n)+a/n for j in range(n)]


def data(n, k):
    # A k-gon of total turn a and an (n-k)-gon of total turn -a.
    # All elementary symmetric functions of degrees 1 through k-1 vanish.
    a = Q(1, 7)+Q(1, 1009)
    y = sorted(polygon(k, a)+polygon(n-k, -a))
    assert sum(y) == 0 and len(set(y)) == n and Q(-1, 2) < y[0] < y[-1] < Q(1, 2)
    e = [acb(1)]+[acb(0)]*n
    for u in y:
        z = acb(2*ball(u)).exp_pi_i()
        for l in range(n, 0, -1):
            e[l] += z*e[l-1]
    assert all(e[l].contains(0) for l in range(1, k)) and abs(e[k]) > arb(1)/2
    return list(map(ball, y)), e[k]


def matrix_rows(y, t, v, radius):
    # Evaluate at x = 2Tv. An overall exponential has been removed
    # from each row. For |m| > R a term in absolute value is bounded by
    # (|m|+1)^(n-1) exp(-t(|m|-3)^2). Sum the two geometric majorants.
    n = len(y)
    assert abs(v) < 2 and t > 0
    first = (radius+2)**(n-1)*(-t*(radius-2)**2).exp()
    ratio = 2**(n-1)*(-t*(2*(radius-2)+1)).exp()
    assert ratio < 1
    tail = arb(0, 2*first/(1-ratio))
    for u in y:
        assert abs(u) < 1
        row = [arb(0)]*n
        for m in range(-radius, radius+1):
            z = m+u
            w = (-t*(z-v)*(z-v)).exp()
            if (m*n) % 2:
                w = -w
            for j in range(n):
                row[j] += w
                w *= z
        yield [x+tail for x in row]


def determinant(y, t, v, radius):
    return arb_mat(list(matrix_rows(y, t, v, radius))).det()


def check_mode(n, k, bits=16):
    # q = exp(-pi^2/T) and the leading power are exact dyadic numbers.
    t = arb.pi()**2/(bits*arb(2).log())
    size = arb(2)**(-bits*k*(n-k))
    y, e = data(n, k)
    intervals = []
    for j in range(n):
        v = arb(2*j+1)/(2*n)
        phase = acb(-2*k*v).exp_pi_i()
        c = -comb(n, k)*(e*phase).imag/(arb.pi()*n)
        if 2*k == n:
            c /= 2
        mid, width = v+c*size, size/10000
        lo, hi = mid-width, mid+width
        left, right = [determinant(y, t, x, 32) for x in (lo, hi)]
        assert left*right < 0, (n, k, j, left, right)
        intervals.append(lo.union(hi))
    ordered(intervals)
    # The exact number and index sum of the zeros come from the
    # winding theorem. A shift by one label changes their sum by one.
    return len(intervals)


def ordered(intervals):
    n = len(intervals)
    assert all(x < y for x, y in zip(intervals, intervals[1:]))
    assert intervals[-1] < intervals[0]+1
    checksum = sum(intervals)-arb(n)/2
    assert checksum.contains(0) and abs(checksum) < arb(1)/2


def confluent_matrix(y, t, v, radius):
    # Coefficients of h^r at u+h for a repeated turn u. Remove the
    # common factor exp(-t h^2) by unitriangular operations. Include
    # one extra column for the exact spatial derivative. On |h|=1,
    # |z+h|^b exp(-t(z-v)^2-2t(z-v)h) has the majorant below, hence
    # so does each Taylor coefficient by Cauchy's inequality.
    n = len(y)
    assert abs(v) < 2 and t > 0 and radius > 5
    first = (radius+3)**n*(-t*(radius-2)**2+2*t*(radius+4)).exp()
    ratio = 2**n*(-t*(2*(radius-2)-1)).exp()
    assert ratio < 1
    tail = arb(0, 2*first/(1-ratio))
    counts = defaultdict(int)
    for a in y:
        u = ball(a)
        assert abs(u) < 1
        r = counts[a]
        counts[a] += 1
        row = [arb(0)]*(n+1)
        for m in range(-radius, radius+1):
            z = m+u
            w = (-t*(z-v)*(z-v)).exp()
            if (m*n) % 2:
                w = -w
            h = [w]
            for p in range(1, r+1):
                h.append(h[-1]*(-2*t*(z-v))/p)
            for j in range(n+1):
                row[j] += h[-1]
                h = [z*x+y for x, y in zip(h, [0]+h)]
        yield [x+tail for x in row]


def minor(rows):
    # Laplace expansion with shared subminors, including when a pivot
    # contains zero. This is used only for degrees at most eight.
    partials = {0: arb(1)}
    for row in rows:
        new = defaultdict(arb)
        for mask, partial in partials.items():
            for j, entry in enumerate(row):
                if (mask >> j) & 1:
                    continue
                term = entry*partial
                if (mask >> j).bit_count() % 2:
                    term = -term
                new[mask | (1 << j)] += term
        partials = new
    return partials[(1 << len(rows))-1]


def value(y, t, v, radius, derivative=False):
    rows = list(confluent_matrix(y, t, v, radius))
    det = minor([r[:-1] for r in rows])
    if not derivative:
        return det
    raised = minor([r[:-2]+[r[-1]] for r in rows])
    return det, 2*t*(raised-len(y)*v*det)


def brackets(y, t):
    n = len(y)
    assert list(y) == sorted(y) and sum(y) == 0 and y[-1]-y[0] < 1
    zeros = []
    for j in range(n):
        v = arb(2*j+1)/(2*n)
        for _ in range(16):
            det, dv = value(y, t, v, 32, True)
            assert not dv.contains(0)
            delta = (det/dv).mid()
            if abs(delta) < arb(2)**-305:
                break
            v = (v-delta).mid()
        width = arb(2)**-300
        lo, hi = v-width, v+width
        assert value(y, t, lo, 32)*value(y, t, hi, 32) < 0, (n, j, t)
        zeros.append(lo.union(hi))
    ordered(zeros)
    return zeros


def metric(y, z, q):
    def characters(turns):
        e = [acb(1)]+[acb(0)]*len(turns)
        for v in turns:
            w = acb(2*ball(v)).exp_pi_i()
            for j in range(len(turns), 0, -1):
                e[j] += w*e[j-1]
        return e

    n = len(y)
    a, b = characters(y), characters(z)
    score = arb(0)
    for k in range(1, n//2+1):
        weight = arb(comb(n, k))**2/(2*arb.pi()**2*n*(1+(2*k == n)))
        difference = abs(a[k]-b[k])
        score += weight*q**(2*k*(n-k))*difference*difference
    return score


def top_sums(x):
    # Ordering by midpoints is used only to bound the extrema.
    # The true top sum lies within k times the largest radius.
    total = arb(0)
    rad = max(v.rad() for v in x)
    for k, v in enumerate(sorted((v.mid() for v in x), reverse=True), 1):
        total += v
        if k < len(x):
            yield total+arb(0, k*rad)


def check_pair(y, z, counts):
    n = len(y)
    old, old_ct = None, None
    for bits in (12, 6, 3):
        q = arb(2)**(-bits)
        t = arb.pi()**2/(bits*arb(2).log())
        x = brackets(y, t)
        w = brackets(z, t)
        d = [a-b for a, b in zip(x, w)]
        counts['pair zeros'] += 2*n
        ct = (1+(-t).exp())/(1-(-t).exp())
        top = list(top_sums(d))
        if old is not None:
            factor = (-2*arb(3*n).sqrt()*(old_ct-ct)).exp()
            assert all(a < factor*b for a, b in zip(old, top))
            counts['partial sums'] += n-1
        else:
            m = metric(y, z, q)
            assert m > 0 and abs(sum(u*u for u in d)/m-1) < arb(1)/50
            counts['metrics'] += 1
        old, old_ct = top, ct


def main():
    ctx.prec = 1080
    counts = Counter()
    for n in range(2, 11):
        for k in range(1, n//2+1):
            counts['zeros'] += check_mode(n, k)
            counts['modes'] += 1
    for n in range(2, 9):
        # Repeated turns, and pairs with shared lower characters from
        # adding an identical repeated block to both polygons.
        check_pair([Q(0)]*n, polygon(n, Q(0)), counts)
        for k in range(1, n//2+1):
            def case(a):
                return sorted(polygon(k, a)+polygon(k, -a)+[Q(0)]*(n-2*k))
            check_pair(case(Q(1, 11)), case(Q(1, 5)), counts)
    print(dict(counts))


if __name__ == "__main__":
    main()
