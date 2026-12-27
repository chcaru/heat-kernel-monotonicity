# Short-time rises on compact symmetric spaces

[Paper](../paper/short-rises.pdf) · [Source](../paper/short-rises.tex) · [Interval verification](../verify/check_short_rises.py) · [Numerical diagnostics](../verify/audit_short_rises.py)

All theorems in this paper have analytic proofs. The geometric
hypotheses include compactness and simple connectivity. The proof uses
the action fixing both endpoints on the set of shortest geodesics.
Several competing orbits can occur on a quotient.

## The order of the quantifiers

* **Fix a path first.** Every fixed nonconstant minimizing geodesic
  from the pole has strictly negative interior spatial derivative for
  all sufficiently small times. Its endpoint can lie on the cut locus.
* **Fix a time first.** For all sufficiently small t, decrease along
  every shortest path is equivalent to vanishing of a finite list of
  gradients at that time. Take the perpendicular foot of each proper
  face of the minimizing polytope in a maximal flat and keep it if
  it lies in the relative interior. At each such point take the
  gradient of the log density tangent to the face.
* On SU(n), n ≥ 4, the [first projection](su-projections.md) gives a way to
  find a rising path at every time. The path must be allowed to
  change. The all-time proof and the short-time paper are independent.

The geometric argument uses a midpoint integral and convexity after
adding a quadratic in directions normal to the face. Section 3
excludes positive derivatives outside neighborhoods of the feet.
The bounds on displacement are O(t) along a face and O(t³) normal
to it, and become stronger when the tangent gradient tends to zero.
Theorem 1.3 expresses both maxima in terms of the actual gradients.

## The two extrema on SU(n)

Use the negative-trace metric, heat generator Δ and angles in radians.
The restricted roots in the Jacobi factors are half the angle
differences, with multiplicity two. At a
maximizing face for the leading term, m angles are at the extremes,
one at one end and m−1 at the other. The remaining n−m are zero
at the foot. The maximum in each column below concerns the leading
coefficient as t tends to zero at fixed n.

| Degree | m for maximum log dilation derivative | m for maximum log gain |
|---:|---:|---:|
| 4 | 3 | 3 |
| 8 | 5 | 6 |
| 16 | 10 | 11 |
| 32 | 18 | 22 |
| 64 | 34 | 43 |

As n increases the fractions tend respectively to 1/2 and 2/3.
No joint estimate in n and t is claimed. Section 5.1 gives a single
construction with m = 3 valid in every degree from four onward.

## Reproduction

From the repository root, use Python 3.12 with python-flint 0.9.0.

```
python verify/check_short_rises.py
python verify/audit_short_rises.py
```

### Enclosures on rational rays

The first program checks the sample inequalities of Section 5.2.
For each of the 15 examples the logarithmic derivative changes from
negative to positive between the indicated radii. The endpoint
density strictly exceeds both interior values. The slope at the
endpoint differs from its leading term by less than $2t$ in relative
value. The sampled gain differs from its predicted leading term by
less than $6t$ in relative value. These are bounds at the specified
samples only. They do not claim the minimizing parameter is unique
at these times.

The calculation uses [confluent Gaussian columns](../verify/check_heat_normalization.py)
and 1,024-bit ball arithmetic with omitted-series bounds. The degree,
multiplicities, time and rounded rational turns determine each input.
The derivative is analytic even as the low extreme joins the others
modulo one. At that point symmetry permits replacing each velocity
by the average over its cluster. Within every cluster only the
highest derivative column contributes to the numerator derivative.

### Diagnostics

The second program enumerates 22,349 multiplicity patterns for degrees
4 through 64. It sums angle derivatives and uses diagonal covariances
of a random projector to check both leading maxima in Theorem 5.1.

It also uses the [wrapped Gaussian formula](../paper/su-n-heat-kernel.pdf)
in Section 5 of the group paper. It checks five pairs (n,m) at each
of t = 1/100, 1/500 and 1/2500. The three reported ratios compare
the estimated endpoint derivative, size of the rising interval
in the unit parametrization and log gain with their asymptotic
predictions. They approach one in each row of three times.
At the shortest time all 15 ratios differ from one by less than
0.002. Changing precision and angle separation changes each ratio
by less than 10⁻¹⁰ in the run.

These are diagnostics. The image sum uses two shells and separates
the repeated angles by a small perturbation. It estimates the
derivative by central differences and the critical parameter by
a secant step. The rounding enclosures omit errors from those
approximations. No numerical sign check is needed in the proofs.
