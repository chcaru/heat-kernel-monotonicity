# Brownian cutoff profiles on compact classical groups

[Paper](../paper/cutoff.pdf) · [Source](../paper/cutoff.tex) · [Checks](../verify/audit_cutoff.py)

## Conventions

Use Haar probability. Scale the Laplacian so that the trace of the
defining representation decays at rate one. For Spin(n) use the
vector representation. The size n is the **complex** dimension,
so the symplectic group has rank n/2. On SU(n) the clock in this
paper is (n−1/n) times the clock in the [central peak paper](su-linear.md).

## What the profile measures

For a group in the table take t = log n + s with s fixed. The
total variation distance from Haar tends to 2Φ(√v exp(−s)/2)−1,
where Φ is the standard normal distribution function.

| Family | T | v | Limit at s = 0 |
| --- | --- | --- | --- |
| U(n), SU(n) | Twice the real part of the trace | 2 | 0.520500 |
| SO(n), Spin(n), Sp(n/2) | Trace | 1 | 0.382925 |

- The leading density is exp(uT−vu²/2) with u = exp(−s). Theorem
  5.1 gives the exact leading norm of the error for every fixed
  finite p. After including the trace of the square and the two
  determinant characters on U(n), the error is O((log n)²/n²).
- At 2 log n + s the uniform density approximation is exp(uT/n).
  The separation distance tends to 1−exp(−vu).
- For central quotients average the likelihood over the scalar
  subgroup. The scalar Haar measures must converge for the stated
  profile. For PSU(n) the result involves the modified Bessel
  function I₀. The earlier separation transition is open here.
- On SU(n) at zₖ = exp(2πik/n) I, take 0 ≤ k ≤ n/2. For every
  fixed B > 0 and all sufficiently large n, the density exceeds
  one and decreases when 4k < n for **all** t ≥ 2 log n − B.
  Otherwise the density is below one and increases in this range.
  The second cosine term handles 4k = n. No all-time theorem for
  arbitrary k follows.

[Méliot, Theorem 6](https://arxiv.org/pdf/1210.0480) gives the
cutoff phenomenon. [Teyssier, Question 5.1](https://arxiv.org/pdf/2509.23069#page=15)
asks for the profiles on compact symmetric spaces. This draft
treats the group families. It does not solve the question for the
remaining symmetric spaces. Priority has not been established.

## Review order

1. Check the squared multiplicity sums in Lemmas 2.1 and 5.2.
   A preserved pair inside a two-cycle contributes opposite signs
   for the orthogonal and symplectic invariant forms.
2. In Section 3 the Schur Cauchy identity treats all the short
   columns at once. Check the two last-coordinate signs, the
   half-spin weights, the median convention and the translations
   by determinant powers before dropping a part of the spectrum.
3. In Section 4 the hypercontractive time is fixed independently
   of n. Apply it to the error after reweighting its Fourier
   coefficients. Check the adjoint Casimir in the scaled metric.
4. In Section 7 check the absolute error after one derivative
   and the two degree-two comparisons at 3 log n and 4 log n.

## Checks

Use Python 3.12 with python-flint 0.9.0 from the repository root.

```
python verify/audit_cutoff.py
```

The first test uses exact rational Weyl alternants on the
complexified torus at two sets of arguments for A, B, C and D.
There are 458 evaluations of labeled characters and 224 checks
of the two identities and their squared norms in degrees 0–6.

The second test compares the low-degree heat coefficients against
the first two approximations in floating point at s = 0. The sums
end at degree six. For U(n) the test includes determinant shifts
0, 1 and −1. The last test uses exact dimensions and floating point
exponentials for the quarter turn from n = 16 to 16384 in steps
of a factor of four. These are diagnostics. The analytic arguments
include the tails, with no numerical estimate of an onset in n.
