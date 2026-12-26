# A heat kernel test for beta scale mixtures

[Paper](../paper/winding-averages.pdf) · [Source](../paper/winding-averages.tex) · [Verification script](../verify/check_winding_averages.py)

## Question

Let $T=\pi^2/t$ be inverse time for the Laplace heat kernel on
$\mathrm{SU}(n)$ in the trace metric. Write $F_j(T,D)$ for the heat
from the identity a fraction $0<D<1$ of the way along the edge
joining consecutive central vertices $j,j+1$. Put

$$
A_j=e^{-T(j+D)^2/n}F_j,\qquad
p_j=\frac{1}{2T}\partial_D\log(A_j/A_{j+1}),\qquad
q_j=\partial_T(Tp_j).
$$

The $p_j$ are positive masses summing to one over a period.
By the [winding law](su-projections.md),
$q_j=1+\mathbb E L_j-\mathbb E L_{j+1}$. They sum to one
as well, but can take negative values.

## Results

* **Theorems 1.1 and 1.3.** For any finite signed measure $\mu$ on
  $[0,\infty)$ all tests $\int q_j(uT,D)\,d\mu(u)$ are nonnegative
  if and only if $\mu$ is a positive mixture of uniforms on $[0,b]$,
  with $b=0$ giving a mass at zero. For a probability this means a
  nonincreasing density on the positive half-line, allowing an atom at
  zero. One can restrict the tests to $j=1$, turns just below one
  and all sufficiently large inverse times along any unbounded set of
  degrees. The same criterion characterizes entrywise positivity
  of the averaged mixed derivative of log orbital heat after restoring
  the scalar Gaussian.
* **Theorems 1.2, 7.1 and 8.1.** At a vertex the probe becomes
  the logarithmic derivative of a ratio of consecutive tilted beta
  integrals. After normalization the logarithm tends to a step.
  Against a compactly supported smooth test $f$ in the dilation
  parameter, the leading coefficients recover the actions of $\mu$
  on $f$ and on $f+u f'$. The estimates are uniform over the whole
  positive half-line. There is a sharp next correction, and a
  separate scaling isolates individual atoms.
* **Theorems 6.1 and 6.2.** An arbitrary polynomial in
  $T\partial_T$ with constant term one gives a positivity test for
  its adjoint acting on the time weights. Combining a polynomial with
  a beta average characterizes mixtures of scaled beta laws for all
  real parameters $a,b>0$.
* **Theorem 9.3.** Two terms for the height and position of the
  limiting peak hold uniformly in the label. If $l=n-2r>0$ is
  small compared to $n$, the peak occurs at $s_*\sim n^2/l$
  and its excess over one is asymptotic to $l^2/(2n^2)$.
  The crossing count for the limiting beta integrals is also a
  special case of [a more general comparison](beta-schwarz.md).
* **Theorem 10.1.** Fix a degree $n\ge3$. At all sufficiently large
  $T$, for $0\le j<n-1$ and $2j+2\ne n$ the function $q_j$
  has two simple zeros enclosing just one negative interval.
  The middle pair and $j=n-1$ stay positive. This counts all turns
  at fixed degree. There is no claim of a universal time threshold.
  For $r=j+1<n/2$, one zero approaches one and the other tends to
  the midpoint. If $(n-1)^2-3(n-2r)^2=1$, its usual first shift
  cancels. The first nonzero shift has order $T^{-3}$ for $n>3$
  in that family and order $T^4e^{-T}$ in degree three.

## Checks

Run `python verify/check_winding_averages.py` from the
repository root with python-flint and mpmath. The checks cover

* 20 exact binary determinants for $n=5$, $j=1$, $T=1000$,
  $D=99/100$. Section 11 bounds each of the omitted series
  analytically. With that error included, ball arithmetic gives
  $0.05211169016<p_1<0.05211169017$ and
  $-0.00037784048<q_1<-0.00037784047$.
* 390 comparisons by integration by parts, 385 checks of the
  logarithmic step and its error through degree 8192, and 2176
  exact tests of the time operators on monomials.
* 942 figure samples and nine evaluations of the two corrections
  in Table 1, enclosed by interval arithmetic.
* Five midpoint coefficients for each of the 90 labels in degrees
  2 through 13, extracted by the signed minors in the
  [projection audit](../verify/audit_su_projections.py).
* A second check interpolates integer determinants in two variables,
  using the full degree bounds from the rows. It recovers the
  coefficients $1980$ and $110880$ of $(2T)^{-3}$ in the displacement
  for degrees 8 and 27.

The proofs of the characterization and zero count are analytic.
The first-foot theorem in Lean is a separate result. The
negative example concerns two neighboring means near a vertex,
far from $D=1/4$ in degree five. This draft has yet to receive
independent peer review.
