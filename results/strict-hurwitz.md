# Strict minors of doubly infinite Hurwitz matrices

[Paper](../paper/strict-hurwitz.pdf) · [Source](../paper/strict-hurwitz.tex) · [Paper guide](../PAPERS.md)

## Result

Theorem 1.1 starts from a pair of strictly interlacing products
multiplied by a common factor of Edrei type. A triple of integer
tests decides whether a specific minor is positive. The first
checks independence of the rows, and the others constrain how
far the column indices can lie to the left or right. The bounds
can be evaluated in linear time after sorting the indices, using a
running maximum for the first test. Corollary 1.2 gives the largest
order through which **every** minor is positive.

The proof treats the one-sided and bilateral products separately.
Lemma 2.1 compares rank on a selected block to rank on the full
rows by adding an exterior row on each side. This rules out loss
of strictness in the bilateral limit. Lemma 3.1 tracks the effects
of poles, zeros and exponential factors by Cauchy–Binet.

Theorem 5.2 uses the [zero motion theorem](../paper/su-winding.pdf)
and the [sampling argument](../paper/su-mean.pdf) to give strict
positivity in all orders for a partial turn. For a directional
derivative each inserted negative derivative must immediately
follow its matching value row. The derivative alone can change
sign. The endpoint direction is fixed across the determinant.

## Reproduction

Use Python 3.12 and python-flint 0.9.0 with assertions enabled.
From the root run

```sh
python verify/check_strict_hurwitz.py
python verify/check_signed_heat_minors.py
```

* [Exact test](../verify/check_strict_hurwitz.py) uses a rational
  recurrence for Laurent coefficients on the annulus between
  1/5 and 3. It independently checks row rank and computes all
  24,309 nonempty minors of a nine by eight window in each of
  20 examples. The 486,180 signs match the predicted pattern.
  It also checks three specified zeros for each example.
* [Heat test](../verify/check_signed_heat_minors.py) uses direct
  differentiation in the last target and discrete Fourier inversion
  of the finite Gaussian lifts. It checks 26,024 signed minors of
  orders two through eight at both truncation radii 7 and 9
  and compares the coefficients at the two radii. The eight cases
  use degrees 4 to 10 and inverse times from 2 to 25. The ball
  calculations enclose the truncated determinants. No Gaussian
  tail certificate is claimed.

These are research checks. The proof is analytic. None of the
matrix strictness results in this draft is claimed as Lean verified.
