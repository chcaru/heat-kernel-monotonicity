# The winding transition for Brownian bridges on a circle

[Paper](../paper/winding-limit.pdf) · [LaTeX](../paper/winding-limit.tex) · [Ball checks](../verify/check_winding_limit.py)

## Main claim

Take $n$ nonintersecting Brownian bridges on the unit circle, each
with free variance rate $1/n$, common initial and final point,
return time $\mathcal T$, and drift $\mu$. Write $W$ for total
winding, $s=2\pi^2/\mathcal T$, and $b=2\pi\mu$.
The draft proves the phase diagram conjectured in
[Buckingham and Liechty, Figure 4 and the paragraph before (1.17)](https://arxiv.org/pdf/1707.07211#page=5).
That paper gives the critical drift, the zero plateau and the Hermite
window. See also [Liechty and Wang, Theorem 1.2](https://arxiv.org/pdf/1312.7390#page=8)
at zero drift and the [critical window](https://arxiv.org/abs/1709.07141).
The novelty assessment needs independent review.

For $s>2$ put $\delta=\sqrt{1-2/s}$ and

$$
J=s\delta-\log\frac{1+\delta}{1-\delta}.
$$

Put $J=0$ at all other times. The limiting mean $r$ of $W/n$ is
$k$ on $|b-2sk|\le J$ for every integer $k$. On $(J,2s-J)$
it increases continuously from zero to one. Each translated
period adds one. The convergence is uniform for all drifts and
return times in compact subsets of $(0,\infty)$.

## Computation in the open transition

Choose a fraction $0<p<1$. Fit the discrete Gaussian on
$\mathbb Z+1/2$ with weights proportional to
$\exp(-gM^2/2+yM)$ by solving

$$
\operatorname{Var} M=\frac{1}{2s},\qquad
\operatorname{Cov}(M,M^2)=2p\operatorname{Var} M .
$$

There is exactly one such pair $g>0$, $0<y<g$. Then
$b=x(p,s)=pg+2s\mathbb E M-y$ gives $r=p$. For a specified
$b$ one can invert $x$ by bisection since $x_p=g>0$.
The half-integer Gaussian is used to find the parameters.
The winding variable itself lives on the integers.

Theorem 1.2 gives the integer law to error
$O(n^{-1/6}\sqrt{\log(2n)})$ in exponentially weighted total
variation on regular compact sets. Its approximating weights are

$$
\exp\left(-\frac{g(p,s)}{2}(j-np)^2\right),\qquad j\in\mathbb Z.
$$

Here $np$ is the exact phase parameter in the approximation.
For $s<2$ the regular region includes the seam between periods.
For $s\ge2$ it excludes integral $p$. There are other asymptotics
when $p$ approaches an integer with $n$. The result does not
replace the Hermite or tacnode limits.

## What else follows

- At a regular point the limiting drift derivative in the $b$
  variable is $1/g$. The derivatives of the finite means
  $\mathbb E W/n$ converge exactly when $p$ is integral.
  The average over degrees recovers $1/g$ for irrational $p$.
  For reduced rational $p$ this average lies strictly above
  $1/g$ at even denominators and below it at odd denominators.
- The onset is $u/\log(1/u)$ for $b=J+u$ at $s>2$. Its leading
  coefficient changes to $3/2$ at $s=2$.
- Corollary 6.2 gives a local large deviation formula at speed
  $n^2$ and the limiting rate of central heat on $\mathrm{SU}(n)$
  at $t=\pi^2/(ns)$. The heat rate strictly increases with
  both $p$ and $s$ on $0<p<1/2$.

## Proof audit

1. Check the sign for even degree and the factor $n$ in the drift
   tilt. Section 2 gives the finite product and the equations for
   its log zeros, specializing [the central-edge paper](su-projections.md).
2. In Lemma 3.1 check the constant term of the elliptic cubic and
   the fixed-mean derivative. They yield a linear equation for the
   inverse mean, whose coefficient involves the sum of divisors.
3. The main approximation issue is the phase. The log zeros must
   be located to $o(1)$, much finer than their $O(n)$ range.
   Compare two discretizations. Sample the gaps exactly and use
   cell averages of the positions for the comparison of velocities.
4. Audit Lemma 4.2 and Section 5, especially the intervals crossing
   the cut at $s-2$ of order $n^{-2/3}$. The energy bound is global
   in $s$. The pointwise error uses a local discrete Fourier estimate.
5. Check the geometric tail argument and the dependence on the
   fractional part of $np$. The comparison of integer laws also
   controls the centered second moment.

## A moving endpoint

The [first correction paper](su-bulk.md) uses the individual
log zero estimate here to analyze a marked endpoint. It computes
the first correction to a pair of limiting curves and proves
a strict sign for their motion on regular compact sets.

## A related spectral problem

The [string paper](theta-string.md) gives the full spectral measure
of the differential equation from the inverse theta mean. Its proof
is independent of the winding limit.

## Reproduction

Run `python verify/check_winding_limit.py` with Python 3.12,
python-flint 0.9.0 and SymPy. The verifier checks the symbolic
cancellation and first theta correction, 316 plotted coordinates,
45 variance comparisons, and 756 disjoint zero brackets using
signs of a finite determinant with the omitted lifts enclosed.
All seven time values include every label in the positive half
period in degrees 8, 16, 32, 64 and 96. Equation (45) records
a finite check only. No part of the asymptotic proof relies on
these finite tests.

This is an analytic research draft with AI-generated arguments,
writing and checks. It has no independent peer review or Lean
formalization. The [Lean proof of the first edge inequality](../lean/README.md)
addresses a separate finite-degree statement.
