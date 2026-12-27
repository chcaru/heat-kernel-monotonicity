# Short-time rises on compact symmetric spaces

[Paper](../paper/short-rises.pdf) · [Source](../paper/short-rises.tex) · [Interval verification](../verify/check_short_rises.py) · [Numerical diagnostics](../verify/audit_short_rises.py)

All theorems in this paper have analytic proofs. The geometric
hypotheses include compactness and simple connectivity. The proof uses
the action fixing both endpoints on the set of shortest geodesics.
Several competing orbits can occur on a quotient.
[Section 7](../paper/short-rises.pdf#page=10) also has
[Lean statements](../lean/CommonStatement.lean) on SU(n).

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
* **Fix a set of times.** On SU(n), n ≥ 4, one shortest ray has a
  common interval of strict increase at all times in a nonempty set
  if and only if its infimum is positive. A countable list of rays
  suffices to witness all failures. A finite list cannot do so.
  Sections 2–5 give the short-time proofs independently. Section 6
  combines these with the [sign on central edges](su-projections.md).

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

## Persistence on central edges

Let m = n − 1 and fix an edge with 1 ≤ j < m/2, its perpendicular
foot q and the limiting tangent gradient B. Write b = |B|².
Theorem 6.1 gives more than a single ray working above a cutoff.
For all sufficiently small τ, every point with positive radial
derivative at time τ on a ray ending on the edge keeps that sign
for every t ≥ τ. The best common terminal width in the parametrization
from 0 to 1 is asymptotic to bτ³/(2κ_q). The ray ending at q + dB,
for small positive d, starts to exhibit a rise at a single threshold
d/2 + O(d²). At the threshold itself the endpoint slope is zero.

The time derivative argument uses the Gaussian expansion near
the midpoint orbit. Multiplying the logarithmic slope by t² makes
the time derivative positive in the small region where a rise can
occur. For later times, the strict sign at the foot and the first
eigenspace give a uniform lower bound after spectral rescaling.
Corollary 6.2 integrates the same sign. It covers positive mixtures
with times tending to zero and the Green kernel off its pole.

## A common interval in arclength

[Theorem 7.1](../paper/short-rises.pdf#page=10) gives the following
stronger lower bound on a single ray for any prescribed cutoff τ > 0.
For all poles a, translating the same generator gives a unit-speed
minimizing segment γ starting at a. On a fixed closed terminal
interval of positive length, its kernel derivative satisfies

$$
\frac{d}{dr} K_t(a,\gamma(r)) >
c\,e^{-(t-\tau)(n^2-1)/n}\quad(t\ge\tau).
$$

Here c > 0, the generator and the interval can depend on n and τ.
This is the derivative of the Haar density in arclength.
Theorem 6.1 uses the logarithm and a parameter from 0 to 1.

For the converse it suffices to prescribe one pair of points with
distinct distances to the pole. If the farther one has heat at least
as large at all times in a nonempty set, that set is bounded away
from zero. The [formal short-time proof](../lean/CommonRay/Varadhan.lean)
uses the logarithmic rate including at the cut. Confluence and the
Gaussian sums give the upper bound and a local lower bound. Repeated
integration over a neighborhood of a midpoint gives the global lower
bound. This proves eventual strict ordering for any finite list of
fixed comparisons. Theorem 1.1 also excludes finitely many fixed rays
with comparison points allowed to move on the rays.

[The derivative estimate](../paper/short-rises.pdf#page=11) yields
the short-time control for positive mixtures from decay of values.
The formal argument handles the full moment condition in Corollary 6.2,
rounding the exponent N up to an integer. For every β > 0 the centered
Mellin kernel is integrable with mean zero. Its action on each positive
eigenmode is multiplication by the inverse β power of the eigenvalue.
For β = 1 it satisfies the Green identity on all intrinsic C² tests.
The formalization covers these results and the common-interval
criterion. The fixed-ray derivative theorem on general spaces and
the sharp asymptotics, including persistence, have written proofs.

## Reproduction

From the repository root, use Python 3.12 with python-flint 0.9.0.

```
python verify/check_short_rises.py
python verify/audit_short_rises.py
python verify/check_edge_persistence.py
```

For the mathematical proofs in Lean, follow the
[build instructions](../lean/README.md) and run
`python verify/check_common_ray.py --fresh`.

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

### Time derivatives on fixed rays

The [Section 6.1 check](../verify/check_edge_persistence.py) uses
the same Gaussian tail estimates on twelve rational rays, including
j = 2 and j = 3. There are two samples at the endpoint and three
at one fixed interior radius on each ray. The program differentiates
the Gaussian determinant in inverse time by raising a row power by
two. It checks 12 endpoint sign changes and 60 positive time
derivatives of the scaled slope. These are finite checks. They do
not estimate the cutoff in Theorem 6.1.

### Diagnostics

The diagnostic program enumerates 22,349 multiplicity patterns for degrees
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
