# Lean 4 scope and reproduction

The file [HeatKernel.lean](HeatKernel.lean) checks the **arithmetic of the fixed large-time witness**
in Proposition 4.1 of the [paper](../paper/su-n-heat-kernel.pdf).

| Lean declaration | Statement |
| --- | --- |
| `xstar_sum` | The four angles sum to zero. |
| `xstar_minimal` | The witness satisfies all the lattice inequalities of Lemma 2.1. |
| `S_xstar_closed_form` | S(x*) = 2(6−2π) cos(2) sin(4). |
| `S_xstar_neg` | S(x*) < 0. |
| `counterexample` | The zero sum, inequalities and sign hold jointly. |
| `counterexample_pad` | These statements hold after padding to 4 + m coordinates. |

The witness lies within π of the common center 2−π. The proof uses
the zero sum of the integer shifts and |k| ≤ k² for an integer k.
All trigonometric signs follow from 3 < π < 4.

The predicate `IsMinimalDirection` encodes the inequalities. Zero sum is
a separate conjunct. Theorems `not_isMinimalDirection_four` and
`S_pos_somewhere` check that neither part of the construction is vacuous.

The separate [Bounds.lean](Bounds.lean) checks selected real inequalities.

| Lean declaration in HeatKernel.Bounds | Statement |
| --- | --- |
| `amplitude_sign` | The final trigonometric inequality of Proposition 5.1 for m = 3 or m ≥ 4. |
| `constants`, `exp_lower`, `q_upper` | Bounds on π², 4π√3, exp(13/2) and exp(−t/4) at t ≥ 1. |
| `gaussian_bound` | The bound on the weighted exponentials for integer powers from 0 through 4. |
| `shortest_lower`, `small_tail_constants` | The nearest-shell quadratic exceeds 9 and the numerical tail constants satisfy the stated inequalities. |
| `spectral_bounds` | The inequalities for the first two layers, the bound on the third, and the geometric ratio for 0 ≤ q ≤ 39/50. |

For the [rank-one paper](../paper/rank-one.pdf), [RankOne.lean](RankOne.lean)
checks four further statements under the hypotheses in that file.

| Lean declaration in HeatKernel.RankOne | Statement |
| --- | --- |
| `slope` | A bound on the second derivative controls the difference between a tangent slope and the secant from zero. |
| `trig` | Both inequalities involving the cotangent in the maximum calculation of Proposition 2.1. |
| `reaction` | After multiplication by sin² r the combined singular terms for a cotangent drift are nonpositive at a positive maximum, given the slope bound. |
| `four_distances` | A nondecreasing concave cost vanishing at zero satisfies the four-distance estimate, given the squared-distance bound. |

The geometric, parabolic and representation-theoretic arguments remain
outside these files. In particular the formalization does not derive
the starting polynomial expressions from the heat kernel.

## Build and audit

The Lean toolchain and mathlib are pinned at v4.32.2. With
[elan](https://github.com/leanprover/elan) installed, run in this directory.

```
lake exe cache get
lake build HeatKernel
lake env lean Audit.lean
lake env lean Bounds.lean
lake env lean RankOne.lean
```

The first command fetches mathlib binaries on a fresh checkout.
The audit, Bounds.lean and RankOne.lean print the dependencies of 13, 8 and 4 declarations,
respectively. Each should report
only `[propext, Classical.choice, Quot.sound]`. In particular the list
must contain neither `sorryAx` nor `Lean.trustCompiler`.
