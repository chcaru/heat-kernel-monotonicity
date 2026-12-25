# Recovery from one tail of a heat law on SU(n)

[Paper](../paper/su-recovery.pdf) · [Source](../paper/su-recovery.tex) · [Ball checks](../verify/check_su_recovery.py)

The [edge law](su-order.md) has two sampling interpretations,

$$
r_i(x)=\Pr(L(x)\le i)=\Pr(W_i>x).
$$

The inverse problem asks for the degree $n$, inverse time $T=\pi^2/t$,
and $n-1$ fixed turns $y$ when the last turn is $-x$. The meaningful
data for $y$ are the unordered phases with multiplicity and the sum
$S$ of the chosen lifts. The observation point $x$ is known.

## What suffices

- Fix $x$ and observe cumulative probabilities at **any infinite set of labels**.
  This determines all the data. A single tail of one integer law suffices.
- Fix the label and observe survival at **any infinite subset of the integers**.
  This also determines the data. If the label can change, increasing the sum
  of lifts by $nL$ and the label by $L$ gives the same threshold.
  Theorem 1.1 and Section 3 give the precise statement and rational progressions.
- For $T$ in a compact positive interval and bounded $|S|/(n-1)$,
  **n consecutive cumulative probabilities** sufficiently far in either
  tail suffice in known degree. With time given, n−1 suffice. Both counts
  are necessary on any open set. For the survival of one threshold,
  2n consecutive integers sufficiently far in a tail suffice in known degree.
  The latter count is an upper bound.
- For bounded unknown degree $2\le n\le N$ under the same compactness
  conditions, sufficient window lengths are $8N^4$ for the integer law
  and $2N^2$ for one threshold.

These are exact identifiability statements. The paper does not give a
numerical starting label for a prescribed parameter set. Even in logarithms
the condition number for n consecutive lower-tail probabilities grows
quadratically with distance. Replacing the last observation by one
roughly twice as distant gives uniformly bounded inverse sensitivity
in logs, at the cost of an exponentially smaller probability.

## Why this works

On an arithmetic progression the tail has an exact expansion in
exponentials with affine coefficients. The exponents and the Gaussian
decay of the coefficients give two scales. Removing both leaves a periodic
sequence of central heat ratios and its spatial derivative. The
[zero-row inverse theorem](zero-contraction.md) recovers the unordered
spectrum. Differentiating its trace picks out the marked eigenvalue,
even at a collision. The paired sequence has minimal period n.
For a regular polygon the heat ratios alone are all one. In fact the
integrated survival evaluated at **every integer** can be identical
across all even degrees.

For a finite block of labels, log probabilities recover the centered
row of zeros in the smaller degree. One strictly convex winding ratio
then recovers the missing common shift. This gives an invertible
limiting map in elementary symmetric coordinates. With bounded unknown
degree the proof compares two candidate progressions, annihilates the
lower exponentials by finite differences and reads the degree from
two common multiples.

## Checks

With Python 3.12 and python-flint 0.9.0, run

```sh
python verify/check_su_recovery.py
```

The script uses [the earlier determinant brackets](../verify/check_zero_contraction.py)
and an independent Fourier extraction for the larger degree. It uses
interval bounds for all tail truncations and evaluates the determinant
by shared minors to avoid ambiguous pivots. For 81 cases in degrees
2 through 10 it checks 405 bracketed zeros, 405 period exclusions,
486 winding slope signs, 1,620 time estimates, 10,260 amplitude estimates
and 972 pairs of survival samples. The examples include repeated
eigenvalues and the regular polygons. The checks concern finite
instances of the expansions. The inverse theorems are analytic.
