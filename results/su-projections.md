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
the contour estimate (35).

[Theorem E.1](../paper/su-projections.pdf#page=37) determines the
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

The formal proof of interior increase for the traceless lattice sum
uses the first edge. The identification with group heat, the geometric
interpretation, the motion of the mixed zero and the error rates
in the three-evaluation argument are analytic. See the
[scope and reproduction guide](../lean/README.md).
