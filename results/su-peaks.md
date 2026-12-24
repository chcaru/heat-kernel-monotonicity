# Successive central heat peaks on SU(n)

[Paper](../paper/su-peaks.pdf) · [Source](../paper/su-peaks.tex) · [Numerical checks](../verify/audit_su_peaks.py) · [Previous results](su-uniform.md)

Throughout use the metric −tr(XY), generator Δ and Haar probability.
Write zₖ = exp(2πik/n) I, taking 1 ≤ k ≤ n/2 by inversion symmetry.

| Range | Claim | Basis |
| --- | --- | --- |
| All n and k | Eventual decline exactly for 4k < n, hence at least one maximum in this range | First two spectral levels |
| k = 1 | Unique temporal peak exactly for n ≥ 5 | [Classical groups paper](../paper/su-n-heat-kernel.pdf), including an interval proof for 5–48 |
| 1 ≤ k ≤ ε(log n)¹ᐟ⁴, sufficiently large n | Unique successive peaks, spatial change through a cubic saddle and nearby Grassmannian orbits | Analytic estimates in the new paper |

The last row covers every fixed positive index eventually. Neither
ε nor the onset n₀ is explicit. The second and third rows overlap.
The first row gives no upper bound on the number of peaks.

The [positive fraction paper](su-linear.md) now gives uniqueness
for 1 ≤ k ≤ εn with a possibly different constant and ordering
through c₀√n. The higher precision expansion and description at the degenerate
Hessian here retain the smaller range in the table.

## Argument

- At T = π²/t ≥ n²/(4k) the shortest vectors in Poisson summation
  have k ones. Two Gaussian matrix blocks of sizes k and n−k
  control the coefficient. The logarithm is strictly concave in T.
- Up to nt = 5.6 use the bridge on the convex domain of traceless
  Hermitian matrices of eigenvalue spread below 2π.
- At intermediate times a small variance under exponential tilting
  would force small variances at neighboring sizes. Comparing the
  geometric means on the circle bounds how long a coefficient can
  dominate. This gives a lower bound for each moving winding index.
  A variance estimate then controls the extra Casimir weight.
- At growing scaled times the common translation cancels against a
  theta factor. The final argument bounds the spectral tail by
  an exponential moment at nt = 1.05 log n.

## Finite checks

From the repository root, use Python 3.12 with python-flint 0.9.0.

```
python verify/audit_su_peaks.py
```

At T = n in degrees 4 through 16 the program computes the kernel
and its time derivative at all central indices including zero.
It differentiates the Gaussian translation matrix before taking its
determinant and extracts the coefficients by a discrete Fourier sum.
The shift cutoff is five. A second calculation uses 34,167 highest
weights with Casimir at most 13n. The largest absolute difference
between the two truncated calculations was below 1.65 × 10⁻²⁸.
At the sampled time every nonidentity derivative had the sign predicted
for sufficiently large time, including the quarter-turn cases.

The second check evaluates only the shortest terms at T = n²/(2k),
by Newton sums for the exterior trace of the translation matrix.
The table gives absolute errors in the logarithm after the leading
correction −kn²/(2T). Numbers are rounded.

| k | n = 32 | n = 64 | n = 128 |
| --- | ---: | ---: | ---: |
| 1 | 0.000353 | 0.0000847 | 0.0000207 |
| 2 | 0.00539 | 0.00132 | 0.000327 |
| 3 | 0.0271 | 0.00660 | 0.00165 |
| 4 | 0.0867 | 0.0208 | 0.00518 |

These are diagnostics with finite cutoffs. They do not enclose the
omitted terms or prove a transition in a particular finite degree.
The proof uses none of the numerical output.
