"""Second calculation for the exceptional root tori in flat-surfaces.tex.

Use the dominant chambers of the dual lattices. Restrict each Weyl
orbit to integral simple-root coordinates for the image calculation.
Bound the tails by successive one-dimensional theta bounds and the
finite polynomials by interval Horner evaluation. Requires python-flint.
"""
from collections import Counter, defaultdict
from itertools import product
from math import isqrt

from flint import arb, ctx, fmpq_mat


def diagram(n):
    # The two arms of lengths one and two meet the long arm at vertex 4.
    graph = [set() for _ in range(n)]
    for a, b in [(1, 3), (3, 4), (2, 4), *[(k, k+1) for k in range(4, n)]]:
        graph[a-1].add(b-1)
        graph[b-1].add(a-1)
    cartan = fmpq_mat([[2 if a == b else -int(a in graph[b]) for b in range(n)]
                       for a in range(n)])
    det = 9-n
    assert cartan.det() == det
    adj = cartan.inv()*det
    g = [[int(adj[a, b]) for b in range(n)] for a in range(n)]
    assert all(g[a][b] == adj[a, b] > 0 for a in range(n) for b in range(n))
    return graph, cartan, g


def bound_theta(b):
    # Squared heights from successive principal minors. On a line with
    # Gram entry h, apply Poisson, then a geometric majorant.
    total = arb(1)
    prev = 1
    pi = arb.pi()
    for k in range(1, b.nrows()+1):
        cur = fmpq_mat([[b[i, j] for j in range(k)] for i in range(k)]).det()
        h = arb(cur/prev)
        x = (-2*pi*pi/h).exp()
        total *= (2*pi/h).sqrt() * (1+x)/(1-x)
        prev = cur
    assert total < 1600
    return total


def orbit(start, graph):
    todo = [start]
    known = set(todo)
    while todo:
        z = todo.pop()
        for i, c in enumerate(z):
            if not c:
                continue
            x = list(z)
            x[i] = -c
            for j in graph[i]:
                x[j] += c
            v = tuple(x)
            if v not in known:
                known.add(v)
                todo.append(v)
    return known


def dual_orbits(n, graph, g):
    # Squared length less than 11. Positive entries of g bound each label.
    den = 9-n
    limit = 11*den
    ranges = [range(isqrt((limit-1)//g[k][k])+1) for k in range(n)]
    for start in product(*ranges):
        z = [sum(a*b for a, b in zip(row, start)) for row in g]
        norm = sum(a*b for a, b in zip(z, start))
        if norm < limit:
            yield norm, all(a % den == 0 for a in z), orbit(start, graph)


def collect(n, graph, g):
    # q has simple pairings (1,2)/5, (2,1)/6, (1,2)/8 at the selected
    # nodes. The direction d is specified separately by integer numerators.
    i, j, a, b, u, v, qden, dden = {
        6: (0, 4, 1, 2, -2, 1, 5, 2),
        7: (1, 5, 2, 1, -1, 1, 6, 2),
        8: (0, 1, 1, 2, -3, 2, 8, 6),
    }[n]
    den = 9-n
    m = den*qden
    gq = [a*x+b*y for x, y in zip(g[i], g[j])]
    gd = [u*x+v*y for x, y in zip(g[i], g[j])]
    assert a*gd[i]+b*gd[j] == 0
    normq = a*gq[i]+b*gq[j]  # denominator den*qden^2
    assert normq < den*qden**2
    assert 0 < u*gd[i]+v*gd[j] < den*dden**2
    # Every image with |z-q|^2 < 5 has |z|^2 < (1+sqrt(5))^2 < 11.
    primal = Counter()
    fourier = defaultdict(Counter)
    P = F = orbits = 0
    for norm, integral, weights in dual_orbits(n, graph, g):
        orbits += 1
        for w in weights:
            phase = sum(x*y for x, y in zip(gq, w))
            velocity = sum(x*y for x, y in zip(gd, w))
            fourier[norm][phase % m] -= velocity
            F += 1
            if integral:
                e = norm*qden-2*phase
                if e*qden+normq < 5*m*qden:
                    assert e >= 0
                    primal[e] += velocity
                    P += 1
    expected = {6: (375, 10423), 7: (930, 26393), 8: (2596, 56881)}
    assert (P, F) == expected[n]
    print(f"E{n}: {orbits} orbits, {P} images, {F} frequencies")
    sign = -1 if n == 7 else 1
    image = {k: arb(v*sign)/(dden*den) for k, v in primal.items() if v}
    waves = {}
    for norm, row in fourier.items():
        # Pair opposite phases before evaluating any transcendental function.
        paired = [row[t]-row[m-t] for t in range(1, (m+1)//2)]
        if any(paired):
            waves[norm] = sum(v*(arb(2*t)/m).sin_pi() for t, v in enumerate(paired, 1))
            waves[norm] *= sign
            waves[norm] /= dden*den
    return image, m, waves, den


def check_poly(terms, denominator, scale, margin, pieces=512):
    # Use exp(-scale/denominator) as the variable, keeping zero entries.
    start, end = min(terms), max(terms)
    bound = (-scale/denominator).exp()
    for j in range(pieces):
        x = arb(2*j+1, 1)*bound/(2*pieces)
        val = arb(0)
        for k in range(end, start-1, -1):
            val = val*x + terms.get(k, 0)
        assert val > margin, (start, denominator, j, val)
    return arb(start)/denominator


def main():
    ctx.prec = 128
    switch = arb(9)/2
    dual = arb.pi()**2/switch
    for n in (6, 7, 8):
        graph, b, g = diagram(n)
        image, m, waves, den = collect(n, graph, g)
        r = {6: arb(4)/5, 7: arb(5)/6, 8: arb(7)/8}[n]
        a = check_poly(image, m, switch, arb(1)/25) + r
        b0 = check_poly(waves, den, dual, arb(1)/10)
        for gram, R, e, scale in [(b, 5, a, switch), (b.inv(), 11, b0, dual)]:
            tail = bound_theta(gram)*arb(R).sqrt()*((e-R)*scale + arb(R)/2).exp()
            assert tail < arb(1)/200, tail
    print("All six tails < 1/200 and all 3072 interval polynomial tests passed.")


if __name__ == "__main__":
    main()
