# Lean 4 scope and reproduction

## First-foot inequality

[FirstFoot.lean](FirstFoot.lean) proves a **conditional** theorem for
the [first-foot paper](../paper/su-mean.pdf). Its conclusion is
`p.mean < 1`, where `p.mean` is the absolutely convergent sum of
the integer labels times their probabilities. The file gives the
complete list of hypotheses for `mean_lt_one_of_arc`.
An end-to-end formal proof for the heat determinant is still open.

[`Motion.weighted_circle`](FirstFoot/CircleFold.lean) proves the
weighted inequality for the actual periodized hyperbolic kernel
given a trajectory, a logarithmic field and a point in the strip,
for **all n ≥ 4 and T > 0**. The trajectory type
[`Motion`](FirstFoot/Motion.lean) specifies strict ordering, translation
over a period, the bilateral force law, differentiability, continuity
and the data at both ends of the time interval. Neither velocity order
nor the order of the reflected centers is assumed.

| Part of the proof | What Lean checks |
| --- | --- |
| [Largest violation](FirstFoot/FamilyBarrier.lean), [reflected forces](FirstFoot/FoldForce.lean), [folds](FirstFoot/AllFolds.lean) | An order violation of largest size has nonnegative acceleration. A maximum principle on the half line rules it out. One formula covers every reflection center from −1/2 through (n−2)/2. |
| [Periodization](FirstFoot/Periodize.lean), [block cancellation](FirstFoot/FieldBlocks.lean), [residual](FirstFoot/Ordered.lean) | Regrouping by residue class, cancellation of internal forces, the two families of block signs and the outer-gap order. |
| [Tails](FirstFoot/ForceTail.lean), [acceleration](FirstFoot/Acceleration.lean), [gap bounds](FirstFoot/GapLength.lean) | A telescoping bound of 13 n f(L)/40 for the exterior forces. L > S forces n = 4. In degree four L ≤ 9S/8 and L ≤ S + log(13/9). |
| [First hitting time](FirstFoot/Stopping.lean), [velocity](FirstFoot/FourVelocity.lean), [pair](FirstFoot/FourPair.lean) | The lower bound for b₁ and upper bound for b₀ + b₃. Stopping at the first crossing avoids a separate velocity-order theorem. |
| [Hyperbolic estimates](FirstFoot/Hyperbolic.lean), [line kernel](FirstFoot/KernelRatio.lean), [pointwise sign](FirstFoot/Pointwise.lean) | The ratio estimate on the line, the quantitative margin and the full cost when the pair of weights reverses. |
| [Hyperbolic series](FirstFoot/CircleSeries.lean), [addition formula](FirstFoot/CircleAddition.lean), [mixed product](FirstFoot/CircleMixed.lean), [square](FirstFoot/CircleSquare.lean) | Absolute convergence, the constant product and doubling the period. |
| [Secants](FirstFoot/CircleSecant.lean), [large periods](FirstFoot/CircleLarge.lean), [factors](FirstFoot/CircleFactors.lean), [transfer](FirstFoot/CircleTransfer.lean), [descent](FirstFoot/CircleDescent.lean) | A rational identity for paired images starts the induction. An exact formula for secants propagates strict comparison from period 4T to 2T. |
| [Comparison](FirstFoot/CircleComparison.lean), [parameter derivative](FirstFoot/CircleParameter.lean), [variation of the ratio](FirstFoot/CircleRatio.lean) | Both periodizations strictly decrease. The ratio is strictly smaller than its line bound. As a function of the cosine parameter, it is strictly increasing and strictly concave, with a logarithmic derivative independent of the middle site. |
| [Mass](FirstFoot/WeightMass.lean), [folding](FirstFoot/CircleFold.lean), [integrals](FirstFoot/ArcWeights.lean) | Derivation of the total weight from the atomwise mixture and interchange of summation and integration from the individual coefficient formulas. |
| [Integer laws](FirstFoot/IntegerLaw.lean), [mixture](FirstFoot/Mixture.lean), [reduction](FirstFoot/Reduction.lean), [assembly](FirstFoot/FromMotion.lean) | The two-sided tail identity, interchange of sums in the mixture, the adjacent-size algebra, the deficit split, integration of the weighted inequality and strictness. |

### Remaining inputs

The transfer to the particular heat determinant still requires the
following mathematics from the papers.

* Identify its zeros with a `Motion` and the correction term with
  the signed logarithmic field. Establish the adjacent determinant
  relation, the law of L₁ and its atomwise mixture.
* Verify the regular-part coefficient identity, positivity of η
  and the signs of the two conditional means.
* Construct the positive measure in [`ArcWeights`](FirstFoot/ArcWeights.lean),
  prove the strip bounds and identify the integral of the line kernel
  at each site with its coefficient.

The [periodic kernel comparison](FirstFoot/CircleComparison.lean)
itself is unconditional for every T > 0 and −1 < cos θ ≤ 1.
The older interface `mean_lt_one_of_analytic_data` allows a general
kernel satisfying `RatioKernel`. The specialized theorem
`mean_lt_one_of_arc` proves that property for the required series.

The analytic argument for these inputs is in the research drafts.
The audit of a conditional theorem checks the proof from its hypotheses.
It cannot certify that the determinant satisfies them.

## Earlier bounds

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
lake build
lake env lean FirstFootAudit.lean
lake env lean Audit.lean
lake env lean Bounds.lean
lake env lean RankOne.lean
```

The first command fetches mathlib binaries on a fresh checkout.
[FirstFootAudit.lean](FirstFootAudit.lean) prints the dependencies of 41 results.
The earlier audit, Bounds.lean and RankOne.lean check 13, 8 and 4 results
respectively. Every declaration in these audits should report
only `[propext, Classical.choice, Quot.sound]`. In particular the list
must contain neither `sorryAx` nor `Lean.trustCompiler`.
