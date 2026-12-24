# A uniform test for the special unitary groups

[Combined manuscript](../paper/su-n-heat-kernel.pdf) · [Short note](../paper/su-uniform.pdf) · [Shared source](../paper/su-center-sections.tex) · [Lower degrees](su-center.md)

The numbers below refer to the combined paper. The shorter version
takes the earlier results from [revision 4853f8e](https://github.com/chcaru/heat-kernel-monotonicity/tree/4853f8e0f1cc8febb8c7b674abb6ecf5ca2332d1).
Both versions use the metric −tr(XY) and heat generator Δ.

## What proves what

Theorem 1.1 rules out every positive time on every SU(n) for n ≥ 4.
A rise means strict increase on an open subinterval of a minimizing
geodesic from the pole before the cut point. The geodesic may depend
on both n and t. The geodesic proof is analytic by cases.
Every finite inequality needed for it is given in the paper.

| Degree | Argument | Required code |
| --- | --- | --- |
| 2, 3 | Strict decrease by Section 3 | None |
| 4 | Edge test and Appendix A | None |
| 5–13 | Edge bounds, character sums and four central comparisons in Section 18 | None, optional [arithmetic check](../verify/audit_su_low.py) |
| 14–48 | Short-time edge test and a central point from Section 17 | None, optional [arithmetic check](../verify/audit_su_middle.py) |
| ≥ 49 | Short-time edge test and the first central element | None, optional [arithmetic check](../verify/audit_su_analytic.py) |

The central transition starts in degree **five**. The
[lower-degree verification](su-center.md) treats degrees four through
48. Degree four also follows analytically by lifting the antipode
of SO(6). The combined paper uses the trace comparison in Theorem
3.4 and the spin covering in Corollary 3.5. The shorter note gives
a direct argument by integration by parts. For degrees 5–48 the
computations address a specified point and its nearby critical orbits. The geodesic proof in Sections 17
and 18 bypasses those computations. Appendix B independently proves
a [fixed edge result](su-edge.md) in degrees five through 48.
The [new edge argument](su-fixed.md) covers the same derivative
for every n ≥ 49. Together with Appendix A in degree four this gives
one geometric construction at every time in all degrees n ≥ 4.
The additional sign uses computer assistance.

## The last nine degrees in the analytic proof

In Section 18 write b = nt, m = n−1 and z = 2π²/(mt). For large z
the determinant expansion along zero-shift rows gives principal
minors. The row bounds improve with distance from the last row.
Summing over these distances controls all terms beyond the leading
lift, even in degree five.

For b ≥ b₀ the sign follows from one finite sum per degree.

| n | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| b₀ | 3.90 | 4.05 | 4.30 | 4.45 | 4.72 | 5.00 | 5.00 | 5.30 | 5.30 |

Retain the representations with 0 < Cλ/n < 4. Their Young diagrams
have at most three columns. This gives 148 terms up to duality at
140 distinct spectral levels counted across the nine degrees. The
partial sums in order of increasing eigenvalue are positive at b₀.
A free Gaussian bound on the heat trace at (b₀−1/4)/n, minus the
retained terms and the constant, controls the omitted tail. Partial
summation propagates the sign to all b ≥ b₀. In degrees five through
eight the two tests overlap. In degrees nine through thirteen four
further central comparisons bridge the remaining ranges.

The first optional check uses 192-bit balls and compares the
Jacobi–Trudi polynomials with interlacing. The second uses rational
bounds, Dynkin labels and the confluent alternant independently.
It needs only the Python standard library.

```
python verify/audit_su_low.py
python verify/audit_su_low_exact.py
```

## A central point without choosing its index

Put b = nt and a = π²/b. In degrees 14–48 the short-time edge
argument covers t ≤ π²/(6(n−1)). For all later times Section 17
gives a nonidentity central element with negative time derivative,
hence a spatial local maximum. The proof only uses the analytic
parts of Sections 4, 6–14. It makes no use of the central brackets.

* For b ≥ 7.45 in degrees 14–23 or b ≥ 8.5 in degrees 24–48 the
  character bound works directly at z₁. It retains the small
  size of the negative cosine just past the first sign change.
* In the remaining range the second Fourier coefficient of the
  neighboring product bounds the half-shift variance error.
  Two estimates for the energy use respectively the lattice move
  and the bridge at the identity. For a ≥ 2.1 the comparison
  reduces to a concavity inequality.
* On 1.16 ≤ a ≤ 2.1 five ranges suffice. Each uses two neighboring
  lower bounds and a split according to the first Fourier coefficient
  x. Partial sums of polynomial coefficients bound the expressions
  on the whole range. The smallest displayed lower bound is 0.0018.
  The proof rules out simultaneous nonnegative time derivatives
  at every nonidentity central point.
* The [edge computation](su-edge.md) still provides additional
  information here by detecting a rise using the same edge at all
  times. Section 17 allows the central point to depend on time.

To audit the numbers in the paper, run the following with Python 3.12
and python-flint 0.9.0.

```
python verify/audit_su_middle.py
```

The endpoint evaluations use 192-bit balls. The 45 polynomials in
Sections 17 and 18 use exact rationals. The code checks the printed inequalities and assumes
the analytic estimates leading to them.

## The first central point in the unbounded family

For n ≥ 49, let b = nt and z₁ = exp(2πi/n) I. Theorem 1.3 gives
the sign of the time derivative at z₁ throughout the positive axis.
The Hessian at z₁ is scalar with this derivative as its trace.

| Range | Mechanism | Sign of ∂ₜ Kₜ(z₁) |
| --- | --- | --- |
| 0 < t ≤ 3π²/n² | Section 8, strict log concavity in T = π²/t, with the full image remainder | Positive, zero at τₙ, then negative |
| 3π²/n ≤ b ≤ 5.55 | Section 9, survival of a bridge in a convex matrix domain | Negative |
| 5.55 ≤ b ≤ min(17, log n + 9/2) | Sections 10–12 and 14, first Fourier coefficient | Negative |
| 17 ≤ b ≤ log n + 9/2, when nonempty | Sections 10–13, moment bound and cancellation of the common translation sum | Negative |
| b ≥ log n + 9/2 | Sections 7–8, spectral tail | Negative |

For **t > τₙ** every minimizing segment to z₁ has a rise just before
its endpoint. For **t ≤ 3π²/n²** Lemma 4.2 and Proposition 6.1
give a rise on a ray found by moving the endpoint on an edge. Since
τₙ < 3π²/n² these two arguments overlap, including coverage at τₙ
itself. The analytic proof does not need the additional result
that the original edge derivative stays strictly negative.

## A hand-checkable comparison for n ≥ 49

Proposition 13.1 gives a separate result for the shifted discrete
Gaussian ensemble at shift zero, valid at **every** size j ≥ 1
and **every** t > 0. The variance of the sum of its particles is
strictly below both j/(2t) and π²/(4t²). The maximum principle
compares j − 2t Var(S) to the positive part of j − π²/(2t).
The bound starts the large-time estimate without a size cutoff.

Section 14 uses the same lower comparison profile in each range of
b, namely x times (0.37, 0.70, 0.92, 1, 0.92, 0.70, 0.37) with
zero endpoints just outside these seven sites. For each of the
ten ranges it suffices to check four inequalities because the
bounds on the coefficients are symmetric. All constants and
elementary rounding instructions are in the manuscript. The smallest
margin in (45) using the printed bounds is 183/9520, on [7.4,8.2].

An optional check with Python 3.12 uses fractions and directed
Taylor bounds, including a check of the stated limits on π².

```
python verify/audit_su_analytic.py
```

## Historical 230-interval proof

The [previous version](https://github.com/chcaru/heat-kernel-monotonicity/tree/5eb12a4a7bbf7adfa39af9897f9f9e7570a210e9)
used [stored integer vectors](su-uniform.txt). Equation numbers and
margins in this subsection refer to that version. The first command
uses the standard library. The others use python-flint 0.9.0.

```
python verify/check_su_uniform.py
python verify/audit_su_uniform.py
python verify/audit_su_uniform.py --turns
python verify/audit_su_uniform.py --moments
```

1. In row i the first integer is i, followed by the eleven lower
   comparison values for sizes n−5 through n+5, multiplied by 10⁶.
   Rows 110–339 cover the closed intervals [i/20, (i+1)/20] in b.
   Their common endpoints are included. Each size j = n+k has
   scaled time b(1+k/n). The bounds use 0 ≤ 1/n ≤ 1/49, so there
   is no upper cutoff in degree.
2. The [exact program](../verify/check_su_uniform.py) bounds π² by
   Machin's formula and exponentials by rational Taylor bounds.
   It checks all 230 × 11 = **2,530** strict inequalities (43),
   the variance bound (44), positivity of the energy bound and
   the first-mode conditions in Proposition 12.4. The smallest
   lower bound in (45) occurs in row 339 and exceeds **0.054**.
   The required sign follows from strict positivity.
3. The [second implementation](../verify/audit_su_uniform.py)
   uses Arb balls, recomputes the series bounds through index ten
   and bounds the tails. It tests an equivalent sufficient condition
   by subtracting a multiple of the denominator before bounding
   the Fourier sum. Its minimum residual exceeds 0.095. This is a
   different expression from (45). The programs share the table
   and the mathematical reductions.
4. The extra rows 340–379 reproduce the [first uniform proof](https://github.com/chcaru/heat-kernel-monotonicity/blob/e5f427b8327c2a4a3f4e77a5dbe500a4257e00bd/paper/su-uniform.pdf).
   That version only seeks some nonidentity central element.
   The full 270 rows pass 2,970 strict comparisons. Its final ratio
   exceeds 1.102, with the smallest value in row 110. The 230-interval
   proof uses an analytic estimate starting at b = 17.

The optional command `python verify/check_su_uniform.py --generate`
uses floating-point iteration to propose rows and prints them after
exact verification. It reproduced the supplied integers. The proof
reads the stored integers and never depends on this search.

## The transition and the nearby critical sets

The option `--turns` brackets the unique maximum in time. It uses
84 bisections in T, a monic associated Laguerre recurrence and the
Cauchy error bound 4 exp(−0.15T) from Sections 8 and 14. Both final endpoint
signs are checked again from the explicit polynomial coefficients.
The following brackets are rounded outwards.

| n | Lower bound on τₙ | Upper bound on τₙ |
| ---: | ---: | ---: |
| 49 | 0.00827825414487751209 | 0.00827825414487751210 |
| 64 | 0.00484381265436376989 | 0.00484381265436376990 |
| 100 | 0.00198011306899603159 | 0.00198011306899603160 |
| 256 | 0.00030154826192663806 | 0.00030154826192663807 |
| 1000 | 0.00001974497661931691 | 0.00001974497661931692 |

At τₙ the zero Hessian and nonzero cubic term give a saddle.
Theorem 1.4 describes a neighborhood of z₁. In even degree the
orbit with two equal eigenvalue multiplicities exists only on the
earlier side and approaches z₁ at square-root speed. For example
on SU(50) the counts of noncentral critical orbits just before,
at and just after τ₅₀ are 25, 0 and 24 in this neighborhood.
The other orbits approach linearly. This assertion is local.

The optional `--moments` probes at n = 49, 64, 100 and
b = 5.5, 7, 9, 12, 19 use two truncations of the moment matrix.
They check the variance and curvature calculation directly in
15 examples. They have no certified infinite-tail bound and
play no role in the proof. None of these checks constitutes
independent review of the analytic arguments.
