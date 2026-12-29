"""Generate the integer data in PolarHeat/E{6,7,8}Data.lean.

Run without flags to verify a checkout. No packages are required. This
enumerates the orbits in simple-root coordinates, independently of the
fundamental-coordinate recurrence in verify/check_classification.py.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

BASE = Path(__file__).resolve().parent / "lean" / "PolarHeat"


def cartan(n):
    edges = [(0, 2), (1, 3)] + [(i - 1, i) for i in range(3, n)]
    return [[2 * int(i == j) - int(tuple(sorted((i, j))) in edges)
             for j in range(n)] for i in range(n)]


def adjugate(c, delta):
    n = len(c)
    rows = [list(map(F, row)) + [F(delta * (i == j)) for j in range(n)]
            for i, row in enumerate(c)]
    det = F(1)
    for i, row in enumerate(rows):
        pivot = row[i]
        assert pivot > 0
        det *= pivot
        rows[i] = [x / pivot for x in row]
        for j in range(n):
            if j != i:
                rows[j] = [x - rows[j][i]*y for x, y in zip(rows[j], rows[i])]
    assert det == delta
    mat = [row[n:] for row in rows]
    assert all(x.denominator == 1 for row in mat for x in row)
    return [tuple(map(int, row)) for row in mat]


def reflect(c, row, k):
    b = list(row)
    b[k] -= sum(x*y for x, y in zip(row, c[k]))
    return tuple(b)


def orbit(c, seed):
    seen = {seed}
    todo = [seed]
    while todo:
        row = todo.pop()
        for k in range(len(c)):
            v = reflect(c, row, k)
            if v not in seen:
                todo.append(v)
                seen.add(v)
    return seen


def vec(v):
    return "![" + ",".join(map(str, v)) + "]"


def array(v):
    return "[\n    " + ",\n    ".join(map(vec, v)) + "]"


def data(n):
    delta = 9 - n
    c = cartan(n)
    mat = adjugate(c, delta)
    first, second = {6: (0, 5), 7: (6, 6), 8: (7, 7)}[n]
    i, j, a, b, u, v, den = e = {
        6: (0, 4, 1, 2, 1, 2, 5),
        7: (1, 5, 2, 2, 2, 1, 6),
        8: (0, 1, 2, 3, 1, 2, 8),
    }[n]
    all_roots = orbit(c, (1,) + (0,)*(n-1))
    assert all(min(row) >= 0 or max(row) <= 0 for row in all_roots)

    def key(row):
        return u*row[i] + v*row[j], row

    def bins(rows):
        out = Counter()
        for row in rows:
            out[key(row)[0]] += a*row[j] - b*row[i]
        return sorted(out.items())

    roots = sorted((r for r in all_roots if min(r) >= 0), key=key)
    theta = max(roots, key=sum)
    waves = sorted(orbit(c, mat[first]), key=key)
    assert all(all(x <= y for x, y in zip(row, theta)) for row in roots)
    assert (len(roots), len(waves)) == {6: (36, 27), 7: (63, 56), 8: (120, 240)}[n]
    return mat, first, second, e, theta, roots, waves, bins(roots), bins(waves)


def body(n):
    mat, f, g, e, theta, roots, waves, early, late = data(n)
    names = " ".join("abcdefgh"[:n])
    chunks = [f"def row{n} ({names} : ℤ) : Row {n} := ![{names.replace(' ', ',')}]\n"]

    def chunk(label, rows):
        refs = []
        for k in range(0, len(rows), 24):
            ref = f"e{n}{label}{k//24}"
            refs.append(ref)
            content = ",\n    ".join(
                f"row{n} " + " ".join(str(u) if u >= 0 else f"({u})" for u in row)
                for row in rows[k:k+24])
            chunks.append(f"def {ref} : List (Row {n}) := [\n    {content}]\n")
        return " ++ ".join(refs)
    root_names = chunk("Roots", roots)
    wave_names = chunk("Waves", waves)
    return "\n".join(chunks) + f"""
def E{n} : Table {n} where
  δ := {9-n}
  M := !{array(mat)}
  θ := {vec(theta)}
  e := ⟨{','.join(map(str, e))}⟩
  first := {f}
  second := {g}
  roots := {root_names}
  waves := {wave_names}

set_option maxHeartbeats 3000000 in
theorem checked{n} : E{n}.Checked := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
theorem root_totals{n} : collect E{n}.e E{n}.roots = {early} := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem wave_totals{n} : collect E{n}.e E{n}.waves = {late} := by
  decide +kernel
"""


def orbit_code(n):
    c = cartan(n)
    *_, roots, waves, _, _ = data(n)
    names = " ".join("abcdefgh"[:n])
    chunks = [f"def go{n} ({names} : ℕ) : Fin {n} → ℕ := ![{names.replace(' ', ',')}]"]

    def indices(label, rows):
        count = (len(rows)+23)//24
        refs = [f"e{n}{label}{k}" for k in range(count)]
        idx = {l: k for k, l in enumerate(rows)}
        full, action = f"E{n}.{label.lower()}", "into_stable"
        if label == "Roots":
            idx.update({tuple(-x for x in l): k+24*count for k, l in enumerate(rows)})
            refs += [f"({ref}.map fun l => -l)" for ref in refs]
            full, action = f"(full {full})", "into_full"
        block = f"blocks{n}{label}"
        chunks.append(f"def {block} : Blocks {n} := [" + ",\n    ".join(refs) + "]")
        certs = []
        for k in range(count):
            start = 24*k
            part = rows[start:start+24]
            lines = []
            for l in part:
                targets = [idx[reflect(c,l,i)] for i in range(n)]
                lines.append(f"go{n} " + " ".join(map(str, targets)))
            ptr = f"ptr{n}{label}{k}"
            chk = f"check{n}{label}{k}"
            chunks.append(f"def {ptr} : Targets {n} := [\n    " + ",\n    ".join(lines) + "]")
            certs.append(chk)
            chunks.append(f"theorem {chk} : Into {block} {refs[k]} := by\n"
                          f"  apply links_into (C := {ptr})\n  decide +kernel")
        cname = f"closed{n}{label}"
        proof = ", ".join(certs)
        chunks.append(f"theorem {cname} : Stable {full} := by\n"
                      f"  apply {action} (X := {block}) (by rfl)\n"
                      f"  change Into {block} ({' ++ '.join(refs[:count])})\n"
                      f"  simp only [into_append, {proof}, and_self]")
        return cname

    if n != 8:
        root_proof = indices("Roots", roots)
    wave_proof = indices("Waves", waves)
    if n == 8:
        chunks.append("theorem full8 : full E8.roots = E8.waves := by decide +kernel")
        chunks.append(f"theorem closed8Roots : Stable (full E8.roots) := full8.symm ▸ {wave_proof}")
        root_proof = "closed8Roots"
    chunks.append(f"""theorem orbits{n} : Orbits E{n} := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, {root_proof}, ?_⟩, ⟨?_, ?_, {wave_proof}, ?_⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply ordered.nodup (e := E{n}.e)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · apply ordered.nodup (e := E{n}.e)
    decide +kernel
  · decide +kernel
  · decide +kernel""")
    return "\n\n".join(chunks) + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--show", action="store_true")
    parser.add_argument("--orbits", action="store_true")
    args = parser.parse_args()
    for n in (6, 7, 8):
        s = orbit_code(n) if args.orbits else body(n)
        if args.show:
            print(s)
            continue
        path = BASE / (f"E{n}Orbits.lean" if args.orbits else f"E{n}Data.lean")
        actual = path.read_text(encoding="utf-8")
        if s not in actual:
            raise ValueError(f"{path} does not match generated data")
        *_, early, late = data(n)
        print(f"E{n} regenerated. Roots {early}. Waves {late}.")


if __name__ == "__main__":
    main()
