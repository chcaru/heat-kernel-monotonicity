# Geodesic monotonicity of heat kernels on SU(n)

Paper and verification code for the question: **for which `n` does the heat
kernel of `SU(n)`, with its bi-invariant metric, decrease along every minimal
geodesic from the identity?**

The property is the one introduced by Alonso-Orán, Chamizo, Martínez and Mas
and studied by Burchard and Martínez, who ask which examples exist beyond
spheres, rotationally symmetric manifolds, products, and flat 2-tori. `SU(n)`
is none of those.

## Results

Let `V = { x ∈ R^n : Σ x_j = 0 }`, let `M ⊂ V` be the set of directions `x` for
which `t ↦ exp(tx)`, `t ∈ [0,1]`, is a minimizing geodesic from the identity,
and set

```
S(x) = Σ_j x_j sin x_j .
```

- **Theorem A (large-time reduction).** `M` is a convex polytope with `0` in its
  interior, and `e^{sC_min} R_s(x) → −c_n S(x)` uniformly on `M`, where `R_s` is
  the radial derivative of the heat kernel, `C_min = (n²−1)/n`, and `c_n = 2n`
  for `n ≥ 3` (`c_2 = 2`). So at large times the property is exactly `S ≥ 0`
  on `M`.

- **Theorem B (failure for `n ≥ 4`).** `S` is negative somewhere on `M` for
  every `n ≥ 4`. Explicitly, in `SU(4)`

  ```
  x* = (2, 2, 2π−6, 2−2π) ∈ M,   S(x*) = 2(6−2π)·cos 2·sin 4 < 0,
  ```

  every factor being negative as a consequence of `3 < π < 4` alone. Padding
  with zeros carries the witness to every `n ≥ 4`. **This is checkable by hand
  in under a minute and needs no computer.**

- **Theorem C (`SU(3)` at large times).** `S ≥ 0` on `M` for `n = 3`, with
  equality at exactly thirteen points. So `SU(3)` has the property for all
  sufficiently large times. To our knowledge it is the first example that is
  neither flat, rotationally symmetric, nor a product.

- **Conjecture D.** `SU(3)` has the property at *every* `t > 0`. Verified
  numerically, not proved.

The dichotomy is forced by the integer identity `2(n−2) = n−1`, which holds
only at `n = 3`.

## What is proved and what is measured

| Statement | Status |
| --- | --- |
| Theorem A | Proved |
| Theorem B | Proved; verifiable by hand; **machine-checked in Lean 4** |
| Theorem C | Proved |
| Conjecture D (`SU(3)` at all finite `t`) | **Numerical only** — not proved |
| `SU(4)` critical scale `s* ≈ 0.736` | **Numerical only** |

Nothing in `verify/` is required for Theorems A, B or C. The code exists to
support Conjecture D and the critical-scale estimate, and to provide an
independent check of the proved statements.

## Machine-checked fragment

Theorem B — the `n ≥ 4` counterexample — is formalized in Lean 4 against
mathlib in [`lean/`](lean/), with no `sorry` and no numerical evaluation:
every sign is derived from `3 < π < 4`. The development also proves that the
minimality condition is not vacuous and that `S` is not everywhere negative,
so the result has content.

**Theorem A is not formalized**, nor are Theorem C or Conjecture D. mathlib
has neither the Weyl character formula nor heat kernels on compact Lie
groups. So the paper is **not** a formally verified document; what is
machine-checked is the counterexample. See [`lean/README.md`](lean/README.md)
for the exact scope and for the axiom audit.

## Reproducing

```
pip install -r verify/requirements.txt
python verify/monotone.py
```

The script is written from the Weyl character formula and imports nothing from
the paper; it is an independent evaluation, not a restatement.

**Runtime.** About 25 minutes end-to-end on an NVIDIA RTX 5090 (CUDA 12.8).
It runs on CPU as well, considerably more slowly. High-precision adjudication
of the leading candidates uses `mpmath` at 102–258 significant digits, the
working precision at each candidate being set from the local conditioning.

A committed log of a full run is in [`results/`](results/), with hardware and
wall-clock time recorded. A referee should not need to run a 25-minute job to
check the paper.

### What the script checks

Each part prints its own label, matching the log in [`results/`](results/):

- **(0)** validation of the machinery itself: Weyl dimensions are exact
  integers, the Casimir table is exact, the analytic radial derivative agrees
  with a finite difference, and the `s → ∞` limit matches `−2n·Σ xⱼ sin xⱼ`.
- **(H)** cross-check of `n = 2` against Poisson summation on the round `S³`,
  to which `SU(2)` is isometric; the two independent routes agree to a
  relative error of at most `1.1e−14` over twenty test points. `SU(2)` is
  **not** a new example — as `S³` it
  is already covered by Burchard–Martínez, Cheeger–Yau and Alonso-Orán et al.
- **(A)** the `SU(4)` counterexample, verified directly on the heat kernel,
  with the Weyl-wall degeneracy resolved by a `δ → 0` limit.
- **(E)** the large-time limit reduced to the sign of `S(x) = Σ xⱼ sin xⱼ`,
  scanned over `M` for `n = 2…6`.
- **(F)** the closed-form counterexample family along an alcove edge, its
  padding to every `n ≥ 4`, and the integer coincidence `2(n−2) = n−1`.
- **(B1), (B2)** `n = 2, 3`: is `max_M R_s ≤ 0` for every `s` in `[0.1, 60]`,
  including small `s` and up to the alcove wall?
- **(C4), (C5), (C6)** `n = 4, 5, 6`: locate an explicit point of `M` with
  `R_s > 0` — a minimal geodesic along which the heat kernel increases.
- **(E4)** bisection for the critical scale `s*(SU(4))`.
- **(D)** the multiplicity of the lowest non-trivial Laplace eigenvalue, the
  quantity in which the Burchard–Martínez obstructions are stated.
- **(G)** that the Burchard–Martínez necessary condition is *vacuous* on
  `SU(n)`, so their machinery cannot produce the `n ≥ 4` failure.

## Paper

[`paper/su-n-heat-kernel.tex`](paper/su-n-heat-kernel.tex) — compiles with
`pdflatex` (amsart, no exotic packages; run twice for cross-references).

## Disclosure

Symbolic and high-precision numerical exploration, and an independent
re-derivation of the results, were carried out with the assistance of large
language model tooling. All statements presented as proved were verified by the
author. This is disclosed in the paper as well.

## License

MIT — see [LICENSE](LICENSE).
