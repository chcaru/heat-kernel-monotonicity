# A mixed derivative of heat on all consecutive central edges of SU(n)

[Paper](../paper/su-projections.pdf) · [Source](../paper/su-projections.tex) · [Lean statements](../lean/FirstFootStatement.lean) · [Integral and coefficient checks](../verify/audit_su_projections.py) · [Gap checks](../verify/check_zero_gaps.py) · [Phase checks](../verify/check_phase_margin.py)

This combines the [first projection](su-mean.md) and the
[extension to every projection](su-feet.md) in one paper.
Use inverse time $T=\pi^2/t$, put $m=n-1$, and let $F_j(D)$
be the heat from the identity at fractional distance $D$ from
vertex $j$ to vertex $j+1$ on a consecutive central edge.
For $n\ge4$, $1\le j<m/2$ and $0<D\le j/m$, Theorem 1.1 proves

$$
j-\mathbb E L_j=-\tfrac12\partial_T\partial_D
   \log\left(e^{Tm(D-j/m)^2/n} F_j(D)\right)>0.
$$

At $D=j/m$ this gives the strict sign for the uncorrected
mixed derivative. In particular **E[L₁] < 1 for every n ≥ 4
at every positive time**. Inversion gives the right edges and
the zero at the middle projection when $m$ is even.

## Total change and the next zero

The integral over $T>0$ of twice this deficit equals

$$
Q_j(D)=m\pi\cot(\pi D)-\frac{m-j}{D}+\frac{j}{1-D}.
$$

This is the sharp upper bound on the negative corrected log slope
in the sign range. There is a signed identity on every inner edge
for $0<D<1$. At the midpoint the integral of the deficit is $2j-m$.
On the left segment through the projection the first time moment
diverges because the deficit has a positive term of order $T^{-2}$.

Proposition 1.3 finds the unique point $e_j$ in $[j/m,1/2]$
where the deficit vanishes for all sufficiently small and all
sufficiently large $T$. It increases with $T$ in both regimes.
At the midpoint the term in $T^{-2}$ cancels. Writing $b=j(m-j)$,
the next term is $-4b(m-2j)T^{-3}$, giving

$$
e_j(T)=\frac12-\frac{m-2j}{2T}+O(T^{-2}).
$$

The [minimum of the corrected profile](su-winding.md) instead
solves the equation for the integral from zero to $T$ of the deficit.
The [order theorem](su-order.md) gives uniqueness of each location
on the entire edge for every degree and time. Their strict ordering
and motion are proved in [degrees 4 through 12](su-motion.md).

## Spacing of the zeros

Theorem 7.1 takes the smallest and largest gaps $d_-,d_+$ between
consecutive logarithmic zeros. With $L(y)=1/(4\sinh^2(y/2))$ it gives

$$
L(d_-)-L(d_+)\le 1/8,\qquad 3d_-+\sinh d_-\ge 8T/n .
$$

These bounds hold for every $0<D<1/2$. Summing the accelerations
on the left of the row makes the nearest forces telescope.
The two extreme gaps bend in opposite directions. Integrating
the force bound along their tangent lines to infinity gives a
bound on the potential difference in terms of the remaining
change in velocity. Combining it with the energy accumulated by
a reflected block up to the same time bounds the losses where
the reflected weights reverse order. This
replaces the grid approximation and the degree estimates of the
[previous proof](https://github.com/chcaru/heat-kernel-monotonicity/blob/90a89a3c96d39b873a3c686d928dba4bdecd9231/paper/su-projections.pdf).

## Sharp left phase margin

Write $q=(X_{-1}+X_0)/2$ in the original indexing. Lemma 3.2 gives
strict signs for the extreme accelerations on every reflection axis
in the indicated half-period. In particular $q/T$ increases strictly
from $2D/n$ to $D$. The negative of the signed interval mass is
$M=(2j-1+2D)T-nq$. This gives the explicit coefficient $M$ in
the contour estimate [(36)](../paper/su-projections.pdf#page=19).

[Theorem E.1](../paper/su-projections.pdf#page=45) determines the
largest possible replacement $B$ for $M$ at each time.

$$
B_*=\frac{2j-1-2h_A(q)}{K_0(T)}>(2j-1)T,\qquad
\lim_{T\downarrow0}B_*/T=2j-1 .
$$

Here $K_0$ is the periodization of $1/(1+\cosh x)$ and $h_A(q)$
is the mean logarithmic exponent at tilt $q$. At the optimum the
difference has zero constant term and **all higher coefficients
are strictly positive** in $1-\cos\theta$. Thus the optimal uniform
factor is $2j-1$. This is a refinement of the phase estimate.
The proof of the mean theorem only needs the signed mass argument.

[The additional check](../verify/check_phase_margin.py) uses 125
determinant rows in nine degrees through 20, including turns at the
projections and times at the overlap of the two analytic bounds.
It tests 355 instances of the bound and 1,420 comparisons of
successive coefficients by ball arithmetic. The script also checks
97,945 pairs of arcs spanning equal numbers of gaps. The estimates
in the proof hold independently of the sample.

## Proof map

1. Appendix A derives positivity, real zeros and their equations of
   motion from Gaussian determinants. Appendix B derives the law
   and the mixed identity. The cumulative probabilities use one
   vacancy per label. Replacing each vacancy by the cumulative
   probability of an entire exponent preserves the mean only.
2. Proposition 2.1 separates the deficit into two conditioned means,
   a weighted sum over zeros and an elementary term. Section 3 orders
   reflected pairs, compares successive degrees and controls growing gaps.
3. Sections 4–6 turn the order into phase bounds and a contour for
   the weights. Sections 5–6 temporarily shift the coefficient of
   interest to index one. The residuals keep their original values.
4. Sections 7–9 compare blocks of reflected pairs. The force on a
   block bounds the sum of the losses where the reflected weights
   have the unfavorable order. The final inequality is uniform in n.
5. Appendix A.4 computes three powers of T in the shortest lifts.
   Applying the vector field $\sum w_i^2\partial_{w_i}$ to a
   vanishing alternant gives the second correction. Appendices C and D
   give an interior example in degree four and an independent check
   of the mixed derivative on the second edge in degree six.

## Checks

Run from the repository root with Python 3.12, python-flint 0.9.0,
mpmath 1.3.0 and SymPy 1.14.0.

```text
python verify/check_zero_gaps.py
python verify/audit_su_projections.py
python verify/check_su_feet_bounds.py
python verify/check_su_feet_characters.py
python verify/check_reflected_kernels.py
python verify/check_radial_values.py
python verify/check_su4_interval.py
python verify/audit_su4_interval.py
python verify/check_heat_normalization.py
python verify/check_projection_mean.py
python verify/check_phase_margin.py
python verify/audit_su_mean.py
python verify/audit_su_feet.py
```

The gap check verifies the algebra in the energy and the final
comparison, then brackets 792 zeros on 96 rows in degrees
4, 5, 6, 7, 8, 9, 12 and 15. It tests the pressure and speed
inequalities for 372 spans and the weighted bounds for 276 blocks.
It uses Arb with tail estimates and the zero count in the paper.
The velocities and regular parts are evaluated directly from the
determinant and its derivatives. The older `check_su_feet_bounds.py`
checks the grid argument of the earlier extension.

The integral script expands the first m rows of the confluent determinant
by a column mask, the sum of lifts and the sum of $k(k-1)/2$.
For a mark $l$ in the last row and total cost $h$ from all rows
a term is an integer polynomial in $T,l+D$ times
$\exp(-2T(h+lD))$. The code retains the terms
with $h+\min(0,l)$ at most the cutoff. It checks the three highest powers
of T as polynomial identities in D on all 54 inner edges for
degrees 4 through 12. It also checks the leading amplitudes for all
77 labels from degree 2 through 12, including both outer labels.

For degrees 4 through 8 the same script checks the integral at every
strict left projection and halfway to it, 18 examples in all.
It uses characters below $T=n$ and lift polynomials above,
with a separate derivative in each representation. At the join,
the largest absolute discrepancy in slope or deficit was below
$1.24\cdot10^{-32}$. Gauss–Legendre integration with 36 and
72 nodes per half gave largest absolute errors below $10^{-12}$
and $8.31\cdot10^{-20}$ respectively. At $T=10^{10}$ the largest
relative discrepancy from the leading deficit term was below
$4.84\cdot10^{-9}$. These numerical comparisons have no certified
bounds on the quadrature or omitted series.

The separate character and radial checks use ball arithmetic
**with** omitted-series majorants. At $n=6$, $T=12$, $j=2$,
$D=2/5$ the mixed derivative lies between −0.03782095 and
−0.03782094. See the [extended checks](su-feet.md) for the other
feet and the [first-edge guide](su-mean.md) for the interior
comparison, vacancy test and contour checks.

## Integer labels and the formal proof

For $h_j=j-\mathbb E L_j$ the paper proves
$\operatorname{sgn}(\int_0^T(h_k-h_j)\,du-pT)=\operatorname{sgn}(k-j-pn)$
for arbitrary integers $j,k,p$. In particular, averaging each successive
difference over $[0,T]$ gives a positive mass, with sum one over a
period. For $j=n q_j+r_j$ with $0\le r_j<n$,

$$
2\int_0^\infty (h_j-q_j)\,dT=Q_{r_j}(D).
$$

The [integer statements](../lean/IntegerStatement.lean) start from the
actual cumulative probabilities. The [instantaneous difference](winding-averages.md)
can be negative, including on the pair $j=1,2$ in degree five.

The [formalization](../lean/README.md#sharp-left-and-right-segments)
proves the strict mean comparison on every left and right segment,
the exact integral and the sharp slope and ratio ranges. It also
proves both signs and the equality case for the normalized Gaussian
coefficient at [every inner projection](../lean/CycleStatement.lean).
For the limit as $T\to\infty$, three real evaluations isolate the
chosen winding and its spatial derivative by positivity and the
order of the logarithmic slopes. The
[sharp statements](../lean/SharpStatement.lean) include the full
constant with both factorial products for each $0\le j\le m$.

## From the first edge to a minimizing geodesic

[FirstFootStatement.conclusion](../lean/FirstFootStatement.lean)
has only the hypotheses $n\ge4$ and $T>0$. Specializing the
[decomposition (17)](../paper/su-projections.pdf#page=6) at
$D=1/(n-1)$ removes the elementary term. The two conditional
means have strict opposite signs and the block sum is nonnegative.
The proof uses the signs of the block sums, without requiring
every summand to be nonnegative.

[CentralStatement.projection](../lean/CentralStatement.lean)
evaluates the slope and its derivative directly on the group.
At any inner projection the derivative in **physical time** is
$2\pi^2(j-\mathbb E L_j)/t^2$. At $j=1$ the spatial slope is
negative and its physical-time derivative is positive. The
factor has the opposite sign in inverse time $T=\pi^2/t$.
The [interior argument](../lean/FirstFoot/RadialInterval.lean)
transfers the sign to a positive derivative throughout a final
open interval on a ray. The [length comparison](../lean/MatrixStatement.lean)
includes piecewise $C^1$ competitors on every subsegment.

The group theorem can now be read in five ways.

- [MetricStatement.main](../lean/MetricStatement.lean) states the
  result for the Laplace–Beltrami equation and the intrinsic metric.
  `equation` and `laplacian` expand the point-source problem and
  the divergence formula. `lengths` computes mathlib's Riemannian
  distance on the segment, and `any_solution` excludes nonincrease
  from any one pole. See [Appendix F.1](../paper/su-projections.pdf#page=49).

- [KernelStatement.main](../lean/KernelStatement.lean) constructs
  the unique classical solution in matrix coordinates for normalized
  Haar measure. It needs only $n\ge4$ and $t>0$ for the strict rise
  on a unit-speed minimizing segment from every pole. Its source
  condition tests against all continuous functions. A competing
  solution need not be positive or conjugation-invariant.
  [Appendix F](../paper/su-projections.pdf#page=47) proves existence,
  uniqueness, the exact leading diagonal constant and a Gaussian
  upper bound that implies locally uniform off-diagonal decay.

- [SpectralStatement.main](../lean/SpectralStatement.lean)
  proves the rise for the explicit Weyl series and identifies
  that series with the wrapped Gaussian by scalar Poisson summation.
- [HeatStatement](../lean/HeatStatement.lean) proves existence and
  uniqueness of the continuous class solution in character moments.
- [GeometricStatement.main](../lean/GeometricStatement.lean)
  assumes a positive classical class heat solution vanishing locally
  uniformly off the identity as time approaches zero. It proves the
  rise without assuming a spectral expansion or any normalization.
  [Appendix C.7](../paper/su-projections.pdf#page=39) gives the argument.

The [scope and reproduction guide](../lean/README.md) explains the
passage between matrix and intrinsic equations. The motion of the
mixed zero, the sharp phase margin of Appendix E and error rates
in the three-evaluation argument are outside the formal proof.
Run the audits from the repository root.

```
python verify/check_first_foot.py --fresh
python verify/check_matrix_heat.py --fresh
python verify/check_metric_heat.py --fresh
python verify/check_proof_paths.py
```

## Independent numerical checks

The [absolute normalization check](../verify/check_heat_normalization.py)
compares 42 values in degrees 2 through 6 using Gaussian and character
sums with rigorous tails. In degree four at $t=3/2$ take
$u=(-1,11,-5,-5)/16$. The values along the same minimizing
exponential at $s=199/200$ and $999/1000$ are approximately
$0.980141904774616$ and $0.980147722870810$, respectively.
These are absolute densities for Haar probability.

### A fixed ray and a moving minimum

For this same $u$, [Proposition C.7](../paper/su-projections.pdf#page=42)
gives a lower bound for the whole final half percent of the segment.
If $k_t(s)=K_t(\operatorname{diag}(e^{2\pi i s u_l}))$, then
$$k_t'(s)>\frac{e^{-15(t-3/2)/4}}{2000},\qquad 199/200\le s\le1,\quad t\ge3/2.$$
Here $s$ is the fraction of the length. On $[39/40,1]$ the profile
is strictly convex and the unique critical point moves strictly toward
the pole as $t$ increases. The assertion concerns this last part of
the segment. [Theorem 9.1 of the short-time paper](../paper/short-rises.pdf#page=21)
extends the analysis to the entire segment and every positive time.

The [exact calculation](../verify/check_su4_interval.py) verifies the
six low Casimir levels in two ways, using products of exterior characters
and interlacing rows. Rational enclosures at the endpoint and a third
derivative bound suffice. The [interval calculation](../verify/audit_su4_interval.py)
starts from 120 Jacobi–Trudi determinants with width below eight. It
groups terms at each Casimir before varying $v=e^{-(t-3/2)/4}$ over
$[0,1]$. Each of the 16 strips covers the entire time range. With
$f(s,v)=v^{-15}(k_t(s)-1)$ it checks $f_{ss}>1/6$ and
$v^{-4}f_{sv}<-1/200$, using the continuous extensions at zero. The
tail bound for both derivatives and $f_s$ is below $3.2\cdot10^{-17}$.

| Time | Lower bound for the minimizing fraction | Upper bound |
|---|---:|---:|
| $3/2$ | 0.993431899454 | 0.993431899455 |
| $2$ | 0.988448362079 | 0.988448362080 |
| $3$ | 0.982668879198 | 0.982668879199 |
| $5$ | 0.980093987330 | 0.980093987331 |
| $10$ | 0.979851636131 | 0.979851636132 |
| Limit as $t\to\infty$ | 0.979851165330 | 0.979851165331 |

The last row is the zero of the derivative of the first nonconstant
character contribution on this interval. An [additional check](../verify/check_su4_pieri.py)
using exterior powers gives [opposite derivative signs](../submission/verification/su4-pieri.txt)
at the two bounds in every row, as well as the two densities at time
$3/2$. The fixed-ray calculation is separate from the Lean theorem for
every time and degree.

### Computing the law directly

The [direct mean check](../verify/check_projection_mean.py)
computes the mean from the differentiated tails and compares
it with two evaluations of the mixed derivative. The 16 probes
include $n=4$, $T=2$, $D=1/3$, where $\mathbb E L_1$ is about
$0.9999986240296263$. They also include an off-projection case
at $n=6$, $T=12$, $j=2$, $D=1/5$, where the raw mixed derivative
is **positive** although $\mathbb E L_2<2$. The Gaussian
correction is essential away from the projection.
