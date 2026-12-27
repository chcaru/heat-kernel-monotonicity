"""Check the binary reductions in flat-surfaces.tex.

The proof works in any rank. The finite census checks every odd-column
set containing the coordinate basis through rank five. The exceptional
lattices are identified again via simple systems, using exact integers.
"""
from collections import Counter
from itertools import combinations, product


def span(cols):
    space = {0}
    for c in cols:
        space.update([v ^ c for v in space])
    return space


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def rank_of_power(n):
    r = n.bit_length()-1
    assert n == 1 << r
    return r


def mask(cols):
    return sum(1 << v for v in cols)


def xor(cols):
    s = 0
    for c in cols:
        s ^= c
    return s


def list_circuits(pool, rank):
    # A proper subset of a binary circuit is independent. A column in
    # its span gives a chord, hence two smaller circuits sharing it.
    out = {}
    for k in range(4, rank+2, 2):
        for part in combinations(pool, k):
            if xor(part) != 0:
                continue
            subspace = span(part)
            if len(subspace) != 1 << (k-1):
                continue
            body = mask(part)
            more = (mask(subspace) & mask(pool)) ^ body
            out[body] = more
            for c in set(pool).intersection(subspace).difference(part):
                # Pick one representation of c by a proper part.
                left = next(m for j in range(2, k-1) for m in combinations(part, j)
                            if xor(m) == c)
                right = tuple(set(part).difference(left))
                assert xor(right) == c and min(len(left), len(right)) >= 2
                assert len(span(left)) == 1 << len(left)
                assert len(span(right)) == 1 << len(right)
    return out


def census():
    counts = Counter()
    for rank in range(1, 6):
        universe = tuple(v for v in range(1, 1 << rank) if v.bit_count() % 2)
        basis = {1 << i for i in range(rank)}
        rest = sorted(set(universe)-basis)
        circuits = list_circuits(universe, rank)
        four = [k for k in circuits if k.bit_count() == 4]
        for bits in range(1 << len(rest)):
            cols = basis.union(c for j, c in enumerate(rest) if (bits >> j) & 1)
            S = mask(cols)
            flat = [c for c, more in circuits.items() if c&S == c and not more&S]
            # Chordless circuits must span the entire space of relations.
            assert rank_of_power(len(span(flat))) == len(cols)-rank
            if any(c.bit_count() != 4 for c in flat):
                counts["long"] += 1
                continue
            assert set(flat) == {c for c in four if c&S == c}
            meets = [(c, d) for c, d in combinations(flat, 2) if c&d]
            if not meets:
                assert len(flat) == len(cols)-rank
                counts["product"] += 1
                continue
            c, d = max(meets, key=lambda p: (p[0]&p[1]).bit_count())
            union = {u for u in cols if (c|d)&(1 << u)}
            W = span(union)
            selected = cols.intersection(W)
            if len(union) == 6:
                assert len(W) == 16 and len(selected) in (6, 7, 8)
                counts[f"pair{len(selected)}"] += 1
            else:
                assert len(union) == len(selected) == 7 and len(W) == 32
                counts["point"] += 1
    print("Binary sets through rank five:", sum(counts.values()), sorted(counts.items()))


def integral_det(rows):
    a = [list(row) for row in rows]
    prev = 1
    n = len(a)
    for j in range(n-1):
        k = next(k for k in range(j, n) if a[k][j])
        a[j], a[k] = a[k], a[j]
        for i in range(j+1, n):
            for h in range(j+1, n):
                t = a[j][j]*a[i][h]-a[i][j]*a[j][h]
                assert t % prev == 0
                a[i][h] = t//prev
        prev = a[j][j]
    return abs(a[-1][-1])


def root_check(cols):
    # The orthogonal code for seven columns, the code itself for eight.
    n = len(cols)
    C = {tuple((v&c).bit_count() % 2 for c in cols) for v in range(16)}
    D = {w for w in product(range(2), repeat=n) if all(dot(w, c) % 2 == 0 for c in C)}
    assert len(C) == 16 and len(D)*len(C) == 1 << n
    assert (n == 7 and D < C) or (n == 8 and D == C)
    assert all(sum(v) % 4 == 0 for v in D)
    roots = {tuple(2*(i == j) for j in range(n)) for i in range(n)}
    for word in D:
        if sum(word) != 4:
            continue
        for row in product(*[(-1, 1) if flag else (0,) for flag in word]):
            if next(j for j in row if j) > 0:
                roots.add(row)
    assert 2*len(roots) == {7: 126, 8: 240}[n]
    simple = list(roots.difference(tuple(a+b for a, b in zip(x, y))
                                   for x in roots for y in roots))
    assert len(simple) == n and integral_det(simple)*len(D) == 1 << n
    # With lengths divided by sqrt(2), read off the Dynkin diagram.
    adj = [set() for _ in simple]
    for i, j in combinations(range(n), 2):
        d = dot(simple[i], simple[j])
        assert d in {0, -2}
        if d == -2:
            adj[i].add(j)
            adj[j].add(i)
    center, = (i for i in range(n) if len(adj[i]) == 3)
    arms = []
    for start in adj[center]:
        prev, v, length = center, start, 1
        while adj[v] != {prev}:
            target, = adj[v].difference({prev})
            prev, v, length = v, target, length+1
        arms.append(length)
    assert sorted(arms) == [1, 2, n-4]


def overlaps():
    affine = tuple(range(8, 16))
    for omitted in range(3):
        verified = 0
        for cols in combinations(affine, 8-omitted):
            if omitted == 2:
                # The six columns split into three pairs with equal xor.
                d = xor(set(affine).difference(cols))
                pairs = [(i, j) for i, j in combinations(cols, 2) if i^j == d]
                assert len(pairs) == 3
                for u in range(16):
                    assert len({((i&u).bit_count()+(j&u).bit_count()) % 2
                                for i, j in pairs}) == 1
            else:
                root_check(cols)
            verified += 1
        print(f"{8-omitted} columns: {verified} restrictions checked")
    for i, j in product(range(4), repeat=2):
        # (x+y,x-y), and the inverse after division by two.
        if (i-j) % 2 == 0:
            assert ((i+j)//2 ^ (i-j)//2) % 2 == i % 2
        assert (i+j) % 2 == (i-j) % 2
        assert (i+j)**2+(i-j)**2 == 2*(i*i+j*j)


def shortened():
    # Evaluate all signs on a rank-five configuration, separately
    # checking cancellation for arbitrary values on a closed subset.
    for cols in (tuple(v for v in range(1, 32) if v.bit_count() % 2),
                 (1, 2, 4, 7, 8, 16, 25)):
        for size in range(1, 5):
            for flat in {tuple(x for x in cols if x in span(sub))
                         for sub in combinations(cols, size)}:
                outside = set(cols).difference(flat)
                fibers = {}
                for v in range(32):
                    key = tuple((x&v).bit_count() % 2 for x in flat)
                    fibers.setdefault(key, []).append(v)
                assert len(fibers) == len(span(flat))
                assert all(len(f)*len(fibers) == 32 for f in fibers.values())
                for x in outside:
                    assert all(sum((-1)**((x&v).bit_count()) for v in f) == 0
                               for f in fibers.values())
    print("Projection cancellation and planar changes of axes verified")


if __name__ == "__main__":
    census()
    overlaps()
    shortened()
