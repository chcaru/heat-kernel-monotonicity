# Short-time rises on compact symmetric spaces

[Paper](../paper/short-rises.pdf) · [Source](../paper/short-rises.tex) · [Interval verification](../verify/check_short_rises.py) · [Numerical diagnostics](../verify/audit_short_rises.py)

The general results have analytic proofs. The SU(4) example in
Section 9 also uses rational and interval certificates. The geometric
hypotheses include compactness and simple connectivity. The proof uses
the action fixing both endpoints on the set of shortest geodesics.
Several competing orbits can occur on a quotient.
[Sections 7 and 8](../paper/short-rises.pdf#page=10) also have
[Lean statements](../lean/CommonStatement.lean) on SU(n), including
the [order classification](../lean/DegreeStatement.lean) and
[joint regularity](../lean/RegularityStatement.lean). The formal
ray constructions use the first edge.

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
criterion for each $1\le j<m/2$. It suffices that for arbitrarily
small fixed times, all sufficiently late indices give a weak
comparison of the two endpoint values. First the widths must tend
to zero by the logarithmic distance limit. Then at a single fixed
small time the comparison forces $\limsup v_k/u_k\le 2A_t/C_t$,
where $A_t$ is the negative edge derivative of log heat at the foot
and $C_t$ the radial second derivative there. As $t\downarrow0$,
$A_t$ tends to a positive constant and $t^2 C_t$ also tends to
a positive constant. Section 8.1 gives a second calculation by a
confluent determinant for the first edge.

At fixed time with $C_t>0$ the interval begins at the minimum
when its width is asymptotic to $u A_t/C_t$. The width for a
second point at the same height as the endpoint is asymptotic to
twice this. [WidthStatement](../lean/WidthStatement.lean) proves
both directions of the list criterion for $j=1$, the two local
widths and the determinant limit.

[Theorem 8.2](../paper/short-rises.pdf#page=16) gives the first two
terms of the time at which the whole interval acquires positive
derivative, uniformly as $u,v/u\to0$ on a fixed edge. The leading
time is the positive solution of
$\alpha u/(2\sigma)+\kappa v/(A u\sigma^2)=1$. The next term
is strictly negative. For $v=u^2$ the leading time is of order
$\sqrt u$. For $v=u^3$ and smaller widths it is of order $u$.
For the two endpoint values alone, replace $v$ by $v/2$ in
the formula for both terms. The best common width above a
short-time cutoff doubles through the first two terms.

## One ray for all positive powers

Write $M_\beta$ for the integral with weight $t^{\beta-1}\,dt$
and subtraction $\mathbf 1_{[1,\infty)}$. This works off the
pole for every real $\beta$. For positive $\beta$, the kernel
$P_\beta$ of the inverse power is $(M_\beta-1/\beta)/\Gamma(\beta)$.

[Theorem 8.3](../paper/short-rises.pdf#page=19) fixes **one**
interval before choosing **any** $\beta>0$. For all sufficiently
large $k$ the derivative of $P_\beta$ on the whole interval in
the list is bounded below by
$c u_k(\lambda^{-\beta}-(2\lambda)^{-\beta})$, with
$\lambda=(n^2-1)/n$. More generally, every admissible base measure
gives a common interval for all admissible reweightings by a
nonnegative nondecreasing function of time. The proof bounds the
fraction of weighted mass at arbitrarily small times uniformly.

For real orders, a set admits a common rising interval for all
its $M_\beta$ exactly if it is bounded below. Necessity already
holds for weak comparison of a single pair at distinct positive
distances. For $n\ge2$ and $g\ne1$,

$$
\lim_{p\to\infty}
\left(\frac{M_{-p}(g)+1/p}{\Gamma(p)}\right)^{-1/p}
=\frac{d(1,g)^2}4 .
$$

This follows by integrating the two exponential bounds from the
short-time distance limit. [OrderStatement](../lean/OrderStatement.lean)
includes the order criterion, the distance formula, the uniform
family estimates and the unit-speed interpretation on the first edge.

## One complete ray in degree four

Take $n=4$, $k=11$. Up to inversion and permutation this gives
the ray of [Proposition C.7](../paper/su-projections.pdf#page=42),
with turns $(5,5,1,-11)/16$ and comparison radius $r_*=143/144$.
[Theorem 9.1](../paper/short-rises.pdf#page=21) and
[Corollary 9.2](../paper/short-rises.pdf#page=24) give three
different thresholds in each parameter. The entries are open
brackets of width $10^{-12}$.

| Test | Heat time | Real Mellin order |
|---|---|---|
| Slope at 1 vanishes | (0.793675495827, 0.793675495828) | (−0.024974255267, −0.024974255266) |
| Values at $r_*$ and 1 are equal | (1.211212990849, 1.211212990850) | (3.854339169750, 3.854339169751) |
| Slope at $r_*$ vanishes | (1.534821781936, 1.534821781937) | (5.912797531299, 5.912797531300) |

At the first threshold the minimum starts moving from 1 toward
the pole. The endpoint becomes higher only after the second.
Strict increase on $[143/144,1]$ holds from the third threshold
onward, including equality. The common limiting minimum lies
in (0.979851165330, 0.979851165331). Every slope at a positive
radius and every pairwise difference changes sign at most once,
from negative to positive, with the decision given by the first
spectral coefficient. For Mellin kernels compare positive radii.

For the positive inverse powers the largest common interval on
this ray is $[s_0,1]$ with
$0.999988695994 < s_0 < 0.999988695995$. This is the minimum
of the order-zero kernel. The Green kernel has a terminal rise
even though the value at 1 is below that at $143/144$.

## Reproduction

From the repository root, use Python 3.12 with python-flint 0.9.0.

```
python verify/check_short_rises.py
python verify/audit_short_rises.py
python verify/check_edge_persistence.py
python verify/check_ray_schedule.py
python verify/check_chord_schedule.py
python verify/check_su4_onset.py
python verify/audit_su4_onset.py
python verify/check_su4_chord.py
python verify/audit_su4_chord.py
python verify/check_su4_ray.py
python verify/audit_su4_ray.py
python verify/check_su4_mellin.py
python verify/audit_su4_mellin.py
```

For the mathematical proofs in Lean, follow the
[build instructions](../lean/README.md) and run
`python verify/check_joint_rays.py --fresh`.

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

The [direct endpoint check](../verify/check_chord_schedule.py)
recomputes both values with 1,792-bit balls, covering 24 onset
and eight width brackets with the altered asymptotics.

For the **entire time axis** at the left comparison point the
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
The corresponding [endpoint certificate](../verify/check_su4_chord.py)
uses 19 energies and 1,536 coefficients. Its
[second check](../verify/audit_su4_chord.py) changes the winding
sum, uses confluent columns and bounds 12 Taylor intervals.

For [the whole ray](../verify/check_su4_ray.py) the early image
bounds include both endpoints and the two derivatives at the wall.
From time 1/2 a single positive multiplier makes every slope
strictly increasing with time. The two-variable Bernstein tests
are in degrees 89 and 350. A [separate calculation](../verify/audit_su4_ray.py)
uses local polynomials on 423, 28 and 39 rectangles for the three
tests, plus antisymmetric perturbation at the repeated pair.

An [additional calculation](../verify/check_su4_pieri.py) recovers the
characters recursively using the exterior powers of the defining
representation. Each step removes a column and solves the Pieri rule
for its highest term. The remaining partitions have smaller height.
For every width through 13, the integer coefficients match those from
interlacing. All nonconstant frequencies also match Jacobi–Trudi.
With all 1,771 characters through width 20 and a tail bound, this
gives a third check of the two densities at time $3/2$ and the brackets
for the three times and all six radii in [the accompanying table](su-projections.md#a-fixed-ray-and-a-moving-minimum).
See the [transcript](../submission/verification/su4-pieri.txt).
These point checks do not address the intervening times.

For the [order and radius brackets](../verify/check_su4_mellin.py)
one method differentiates complete symmetric functions and uses the
upper incomplete gamma function on 4,504 levels.
The [second method](../verify/audit_su4_mellin.py) uses 57,154
nonconstant alternants and Cauchy bounds over ten dyadic intervals.
The printed-table check compares all eight sign enclosures including
their tail allowances.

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
approximations. The diagnostic approximations are used only for comparison.
