# Short-time rises on compact symmetric spaces

[Paper](../paper/short-rises.pdf) · [Source](../paper/short-rises.tex) · [Interval verification](../verify/check_short_rises.py) · [Numerical diagnostics](../verify/audit_short_rises.py)

The general results have analytic proofs. The SU(4) interval in
Proposition 8.3 also uses finite rational certificates. The geometric
hypotheses include compactness and simple connectivity. The proof uses
the action fixing both endpoints on the set of shortest geodesics.
Several competing orbits can occur on a quotient.
[Sections 7 and 8](../paper/short-rises.pdf#page=10) also have
[Lean statements](../lean/CommonStatement.lean) on SU(n), including
the [order classification](../lean/DegreeStatement.lean) and
[joint regularity](../lean/RegularityStatement.lean).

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
[Proposition 7.2](../paper/short-rises.pdf#page=12) gives the exact
class of positive measures for absolute convergence away from the pole.
Even if both points move, absolute convergence along one sequence
of distinct pairs approaching one point on the diagonal suffices.
For a nonzero positive measure and time-dependent subtraction $ρ$,
the exact conditions are

* $\int_{(0,1)}e^{-b/t}\,d\nu<\infty$ for every $b>0$,
* $\int_{[1,\infty)}e^{-t(n^2-1)/n}\,d\nu<\infty$, and
* $\rho-\mathbf 1_{[1,\infty)}\in L^1(\nu)$.

A maximum principle on a complex half disk gives a holomorphic
extension in exponential charts and hence joint real analyticity
off the diagonal. In degrees two and three these mixtures decrease
strictly on all shortest rays when comparing positive radii. All
higher degrees have an interval of strict increase.

[Proposition 7.3](../paper/short-rises.pdf#page=13) gives the
remaining test. Exactly when $\int_{(0,1)}t^{-(n^2-1)/2}\,d\nu$
is finite, the integral extends continuously and has a unique
maximum at its pole. Otherwise it tends to positive infinity as
the distance between the points tends to zero. For every β > 0 the centered
Mellin kernel is integrable with mean zero. Its action on each positive
eigenmode is multiplication by the inverse β power of the eigenvalue.
For β = 1 it satisfies the Green identity on all intrinsic C² tests.
The continuous range is exactly β > (n²−1)/2. Equality belongs to
the divergent range. The formalization includes the integral identities,
both convergence tests, analyticity, the degree classification and the
common-interval criterion. The fixed-ray derivative theorem on general
spaces, persistence and the sharp asymptotics have written proofs.

## A list independent of the time cutoff and the measure

Put $m=n-1$, $p=1/m$, $u_k=1/(k+1)$ and $D=p-u_k>0$.
On the first edge use the following turns, where $z=(1+D)/n$,

$$
 (D-z,\ 1-z,\ -z,\dots,-z).
$$

Multiply by $2\pi i$ and exponentiate after scaling by $r\in[0,1]$.
These are the coordinates in [the Lean statements](../lean/CommonStatement.lean).
They are the negatives of the angles in the paper, in turns and with
the exceptional coordinate first. Inversion does not change heat.

* For any $\tau>0$, all sufficiently large $k$ work on the entire
  terminal interval $[1-u_k^2,1]$ at **all** $t\ge\tau$.
* For each positive nonzero measure with absolutely convergent
  off-pole integral, all sufficiently large $k$ work for that
  mixture on the same prescribed intervals. This holds for the raw
  integral of a finite measure and the centered inverse powers too.
* The required index can depend on the cutoff or measure. If one
  prescribes any $u_k>0$ tending to zero, widths $0<v_k\le1$ work
  in this sense exactly when $v_k/u_k\to0$.

[Theorem 8.1](../paper/short-rises.pdf#page=14) includes the analogous
criterion for each $1\le j<m/2$. Lean proves sufficiency for $j=1$.
The proof of necessity tests one sufficiently small fixed time on a
subsequence. The radial curvature at the foot grows like $t^{-2}$
in the logarithm while the edge slope stays bounded.

[Theorem 8.2](../paper/short-rises.pdf#page=15) gives the first two
terms of the time at which the whole interval acquires positive
derivative, uniformly as $u,v/u\to0$ on a fixed edge. The leading
time is the positive solution of
$\alpha u/(2\sigma)+\kappa v/(A u\sigma^2)=1$. The next term
is strictly negative. For $v=u^2$ the leading time is of order
$\sqrt u$. For $v=u^3$ and smaller widths it is of order $u$.
The best common width above a time cutoff also has a two-term
expansion.

For $n=4$, $k=11$ gives the exact ray used in
[Proposition C.7](../paper/su-projections.pdf#page=42).
[Proposition 8.3](../paper/short-rises.pdf#page=17) determines
when the entire interval $[143/144,1]$ is strictly increasing.
There is one threshold

$$1.534821781936 < t_* < 1.534821781937.$$

Strict increase holds for $t\ge t_*$. At equality the slope is
zero at the left endpoint only. The shorter interval in Proposition C.7
starts at $199/200$ and works from $t=3/2$.

## Reproduction

From the repository root, use Python 3.12 with python-flint 0.9.0.

```
python verify/check_short_rises.py
python verify/audit_short_rises.py
python verify/check_edge_persistence.py
python verify/check_ray_schedule.py
python verify/check_su4_onset.py
python verify/audit_su4_onset.py
```

For the mathematical proofs in Lean, follow the
[build instructions](../lean/README.md) and run
`python verify/check_analytic_mix.py --fresh`.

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

### Onset and width checks

[The two-term test](../verify/check_ray_schedule.py) differentiates
the Gaussian formula at 1,792-bit precision. There are 24 onset
brackets from four edges, two displacements and three powers for
the width. All use the second term in the predicted onset time.
Eight more checks use the first two terms of the common width on
the ray with $d=t$. They enclose the actual slopes at both ends
of the predicted brackets. They provide sample signs only.

For the **entire time axis** of Proposition 8.3 the
[rational certificate](../verify/check_su4_onset.py) uses exact
Vandermonde interpolation and the Python standard library.
It retains 15 grouped energies, checks 32 coefficients and
uses finite differences to control every higher coefficient.
A decreasing geometric bound accounts for the tail. The
[second calculation](../verify/audit_su4_onset.py) uses 118 groups,
four Taylor estimates and a comparison with the two leading terms.
They use the same image formula. The bracket is checked by interlacing,
Jacobi–Trudi characters and the Gaussian determinant. Uniqueness
in the late range follows from the moving minimum of Proposition C.7.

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
