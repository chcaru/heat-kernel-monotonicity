# Neighboring circle heat determinants and a spatial derivative on SU(n)

[Paper](../paper/su-neighbors.pdf) · [Source](../paper/su-neighbors.tex) · [Winding paper](su-winding.md) · [Fixed edge theorem](su-fixed.md)

## What the argument gives

For any degree n ≥ 10 and any positive time, **either** the heat
kernel has a negative time derivative at the first nonidentity
central element **or** one of the edge slopes at the feet is nonzero.
Each conclusion gives an interval of increase on a minimizing geodesic.
Theorem 7.1 proves this without degree tables or numerical interpolation.
The overall geodesic conclusion was already known from degree four.

The proof does not give the same witness at all times. The proof of
the fixed first slope for all n ≥ 4 still uses separate ranges.
Theorem 9.1 reduces a possible proof by one differential inequality
to the location of the mean of an integer-valued random variable.

## How the proof works

- **Theorems 1.1 and 3.1** relate determinants for n and n−1 particles.
  Zeros of the smaller determinant specify tilts at which the expected
  winding plus the displacement is constant. Zeros of the larger
  determinant give positive weights in a formula for the spatial
  derivative. The inverse-time equation uses the two sizes as well.
- **Theorems 4.2 and 5.1** give strict convexity of adjusted time
  derivatives in the integer winding index and a quantitative
  comparison at the first central element.
- **Theorem 6.1** bounds the slope by an integral over the overlap
  of a random line and a fixed subspace. Two complex rotations
  have zero first derivatives of the overlap and mixed derivative
  two, including in the limit at either endpoint. At the first
  foot the resulting sufficient interval starts at time zero and
  its upper endpoint in units of nt increases to six.
- **Theorem 7.1** uses the mean Casimir of the heat expansion at
  the identity. If the first center has nonnegative time derivative
  this mean has an upper bound. If all feet are stationary the
  weighted character contributions must be uniformly distributed
  across n−1 residues. The least possible Casimir in each residue
  gives a lower bound on the mean. Lemma 7.2 keeps a finite
  time increment in that comparison. It prevents loss in the
  harmonic sum when the degree is large. The bounds are incompatible.
- **Theorem 9.1** proves that the two sums in Proposition 8.1 are
  expectations of the positive and negative parts of the same
  difference Lⱼ − j. An annulus chosen according to the extracted
  coefficient gives a positive mixture. The argument also handles
  a repeated division by the same linear factor.
- **Theorem 10.1** extends the law to an individually marked source
  and target with arbitrary surrounding configurations. The mixed
  logarithmic derivatives of a fixed winding coefficient are
  strictly positive. Dividing the matrix by twice the inverse time
  gives row and column sums one.
- **Theorem 11.1** gives the limiting distribution at long heat times.
  After rescaling it is the sum of two independent standard logistic
  variables. At short heat times the nearest left tail is larger at
  the first foot, while the second right tail is larger. A comparison
  of every tail with its reflection would fail in every n ≥ 4.

## What would complete the fixed slope argument

Let T = π²/t. At D = 1/(n−1), half the T derivative of the logarithmic
edge slope equals E[L₁] − 1. Showing E[L₁] < 1 would suffice, even if
one only proves it at a hypothetical first zero of the slope as T
increases. The sign is known at both ends of the time axis. Strict
increase of the distribution function in its integer argument does
not locate the mean relative to one. In degree three symmetry gives
equality. This is a useful check on any proposed strict inequality.

## Reproduction

From the repository root run

```sh
python verify/su_neighbors_bounds.py
python verify/audit_su_neighbors.py
```

The first script needs only the Python standard library. It checks the
coefficient expansions in Lemma 7.4 with rational arithmetic. The least
coefficients across the four endpoint comparisons have integer parts
63 for Y and 919 for G. The paper gives the summation rule directly.

The second uses Python 3.12 and mpmath 1.3.0. It compares the identities
with finite differences of a truncated Laurent determinant, including a
point away from the feet. It checks the probability mixture against
the mixed derivative and tests the marked pair identity with both
separate and coincident endpoints. It tests the first and second tails
at short heat times and the logistic limit at long heat times. It uses discrete Fourier extraction
from determinants on the unit circle to check the angular inequality
in degrees 5, 8, 10 and 12. The numerical tests have no rigorous
truncation or roundoff bounds and do not certify unsampled parameters.

Build from `paper/` with two passes of
`pdflatex -no-shell-escape su-neighbors.tex`. These are AI-generated
research drafts awaiting independent review.
