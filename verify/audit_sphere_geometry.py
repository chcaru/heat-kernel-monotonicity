"""Algebra and finite code checks for Sections 13-16 of isolated.tex.

The symbolic tests verify identities. The complete small-length census
tests the reduction to independent blocks. Neither replaces the proofs
of the differential inequalities or the argument in arbitrary length.
"""
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, prod

from sympy import Function, Rational, cancel, diff, expand, symbols


def identities():
    r, t, D = symbols("r t D", positive=True)
    w = Function("w")(r, t)
    b = Function("beta")(r)
    wr = diff(w, r)
    br = diff(b, r)
    rhs = diff(wr, r)+(b-2*w)*wr+br*w

    def operator(f):
        h = diff(f, t)-diff(f, r, 2)-(b-2*w-2/r)*diff(f, r)
        h += (2*wr+b/r-2*br)*f
        return h.subs(diff(w, r, t), diff(rhs, r)).subs(diff(w, t), rhs)

    J = w-r*wr
    F = -(br+b/r)/D
    assert expand(operator(J)-D*r*w*diff(F, r)) == 0
    expected = r**2*w*(D*F+6*w/r)+(2-2*r*w)*J
    assert expand(operator(r**2*w)-expected) == 0
    a = D*t/(24+6*D*t)
    assert cancel(operator(J-a*r**2*w)+(a*(2-2*r*w))*(J-a*r**2*w)
                  -D*r*w*diff(F, r)
                  +r**2*w*(a*(D*F+6*w/r)+diff(a, t)+a**2*(2-2*r*w))) == 0
    d = symbols("d")
    gap = Rational(1, 15)+d/9-(d**2+3*d)/24-(1-d)**2/18
    assert gap.subs(d, 0) > 0 and gap.subs(d, 1) > 0 and diff(gap, d, 2) < 0
    B, U = symbols("B U")
    h = (B-U)/(1-B*U)
    assert cancel((U/B-B**2)/(1-U*B)-(1-h*(1+B**2)/B)) == 0
    assert cancel((B*(1-B**2)-h*(1+B**2))*(1-B*U)
                  -(U*(1+B**4)-2*B**3)) == 0
    assert expand(B*(1+3*B**2)-B**2*(3+B**2)-B*(1-B)**3) == 0
    print("Spherical PDE, scalar barrier and parity identities verified")


def blocks():
    x, y, p, q, u, v, A = symbols("x y p q u v A")

    def jets(t, s, g, n):
        f = 1-s*t+s*g*t**2/2
        h = 1+s*t+s*g*t**2/2
        return f**n+h**n, f**n-h**n

    for i in (1, 2):
        for j in (1, 2):
            E, F = jets(x, p, q, i)
            G, H = jets(y, u, v, j)
            even = E*G+A*F*H

            def at_zero(f):
                return expand(f.subs({x: 0, y: 0}))

            assert at_zero(even) == 4
            assert at_zero(diff(even, x)) == at_zero(diff(even, y)) == 0
            assert at_zero(diff(even, x, 2))/(4*i) == expand(p*(q+(i-1)*p))
            assert at_zero(diff(even, y, 2))/(4*j) == expand(u*(v+(j-1)*u))
            assert at_zero(diff(even, x, y))/(4*i*j) == A*p*u
    # Direct derivative on a single block in the odd sum.
    for n in (1, 2, 3, 4):
        f, g = (p-q*x)**n, (u+v*x)**n
        slope = diff(f+g-A*(f-g), x).subs(x, 0)
        a, b = p**(n-1)*q, u**(n-1)*v
        assert expand(slope+n*(a-b-A*(a+b))) == 0
    print("All four paired Hessians and odd block derivatives verified")


def all_codes(n):
    # A new coordinate is either free or a linear functional on the
    # previously generated code. These alternatives are disjoint.
    if not n:
        yield (), 0
        return
    for cols, rank in all_codes(n-1):
        for vector in range(1 << rank):
            yield cols+(vector,), rank
        yield cols+(1 << rank,), rank+1


def span(cols):
    space = {0}
    for c in cols:
        space.update([x ^ c for x in space])
    return space


@cache
def project(cols, rank):
    assert len(span(cols)) == 1 << rank
    independent = True
    for c in cols:
        rest = set(cols)-{c}
        if c not in span(rest):
            continue
        independent = False
        # Test every shortest circuit through c, without assuming it closed.
        for size in range(2, len(cols)):
            witnesses = [s for s in combinations(sorted(rest), size) if c in span(s)]
            if witnesses:
                break
        assert witnesses
        for part in witnesses:
            body = part+(c,)
            assert set(cols) & span(body) == set(body)
            fibers = {}
            for z in range(1 << rank):
                pattern = tuple((x & z).bit_count() % 2 for x in body)
                assert sum(pattern) % 2 == 0
                fibers.setdefault(pattern, []).append(z)
            assert len(fibers) == 1 << size
            for f in fibers.values():
                assert len(f)*len(fibers) == 1 << rank
                for x in rest-set(part):
                    assert sum((-1)**((z & x).bit_count()) for z in f) == 0
    assert independent == (len(cols) == rank)
    return independent


@cache
def partitions(n, limit):
    if n == 0:
        return 1
    return sum(comb(n-1, k-1)*partitions(n-k, limit)
               for k in range(1, min(n, limit)+1))


def census():
    rows = []
    for n in range(1, 8):
        counts = Counter()
        for cols, rank in all_codes(n):
            counts["all"] += 1
            blocks = Counter(x for x in cols if x)
            if project(tuple(sorted(blocks)), rank):
                for limit in (2, 3):
                    if max(blocks.values(), default=0) <= limit:
                        counts[limit] += 1
        # Check totals independently by Gaussian binomials. Compare
        # the surviving counts with ordinary labelled set partitions.
        assert counts["all"] == sum(
            prod(2**n-2**j for j in range(r))//prod(2**r-2**j for j in range(r))
            for r in range(n+1))
        for limit in (2, 3):
            assert counts[limit] == sum(comb(n, j)*partitions(j, limit) for j in range(n+1))
        rows.append((counts["all"], counts[2], counts[3]))
    print("All codes, products without triples, products allowing triples:", rows)
    print("Codes through length seven:", sum(r[0] for r in rows))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for this audit")
    identities()
    blocks()
    census()
