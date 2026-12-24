# A uniform test for the special unitary groups

[Combined manuscript](../paper/su-n-heat-kernel.pdf) · [Short note](../paper/su-uniform.pdf) · [Shared source](../paper/su-center-sections.tex) · [Integer table](su-uniform.txt)

The numbers below refer to the combined paper. The shorter version
takes the earlier results from [revision 4853f8e](https://github.com/chcaru/heat-kernel-monotonicity/tree/4853f8e0f1cc8febb8c7b674abb6ecf5ca2332d1).
Both versions use the metric −tr(XY) and heat generator Δ.

## What proves what

Theorem 1.1 rules out every positive time on every SU(n) for n ≥ 4.
A rise means strict increase on an open subinterval of a minimizing
geodesic from the pole before the cut point. The geodesic may depend
on both n and t.

| Degree | Argument | Required code |
| --- | --- | --- |
| 2, 3 | Strict decrease by Section 3 | None |
| 4 | Edge test and Appendix A | None |
| 5–48 | Sections 6–7 and Appendix B | [Interval proof](su-edge.md) |
| ≥ 49 | Short-time edge test and the first central element | [Exact comparisons](../verify/check_su_uniform.py) |

The central transition starts in degree **five**. The
[lower-degree verification](su-center.md) treats degrees four through
48, including the positive time derivative at the first central
element in degree four. The rest of this guide concerns n ≥ 49.

For n ≥ 49, let b = nt and z₁ = exp(2πi/n) I. Theorem 1.3 gives
the sign of the time derivative at z₁ throughout the positive axis.
The Hessian at z₁ is scalar with this derivative as its trace.

| Range | Mechanism | Sign of ∂ₜ Kₜ(z₁) |
| --- | --- | --- |
| 0 < t ≤ 3π²/n² | Section 8, strict log concavity in T = π²/t, with the full image remainder | Positive, zero at τₙ, then negative |
| 3π²/n ≤ b ≤ 11/2 | Section 9, survival of a bridge in a convex matrix domain | Negative |
| 11/2 ≤ b ≤ min(17, log n + 11/2) | Sections 10–12 and 14, first Fourier coefficient | Negative |
| 17 ≤ b ≤ log n + 11/2, when nonempty | Sections 10–13, moment bound and cancellation of the common translation sum | Negative |
| b ≥ log n + 11/2 | Sections 7–8, spectral tail | Negative |

For **t > τₙ** every minimizing segment to z₁ has a rise just before
its endpoint. For **t ≤ 3π²/n²** Lemma 4.2 and Proposition 6.1
give a rise on a ray found by moving the endpoint on an edge. Since
τₙ < 3π²/n² these two arguments overlap, including coverage at τₙ
itself. No assumption on an intermediate zero of the original edge
derivative is needed.

## The finite calculation for all degrees n ≥ 49

Run from the repository root with Python 3.12. Only the first
command is required for this part. It uses the standard library.
The other commands use python-flint 0.9.0.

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
   exceeds 1.102, with the smallest value in row 110. The updated
   proof uses an analytic estimate starting at b = 17.

The optional command `python verify/check_su_uniform.py --generate`
uses floating-point iteration to propose rows and prints them after
exact verification. It reproduced the supplied integers. The proof
reads the stored integers and never depends on this search.

## The transition and the nearby critical sets

The option `--turns` brackets the unique maximum in time. It uses
84 bisections in T, a monic associated Laguerre recurrence and the
Cauchy error bound 4 exp(−0.15T) from Section 8. Both final endpoint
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
