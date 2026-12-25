# A convergent expansion at the cut locus of SU(n) uniform in the degree

[Paper](../paper/cut-expansion.pdf) · [Source](../paper/cut-expansion.tex) · [Exact and interval checks](../verify/check_cut_expansion.py)

## Result

Use $T=\pi^2/t$, $q=1/(2T)$ and $z=nq$. Center a shortest
traceless logarithm at a cut point, add a common turn to make
its smallest entry zero and reduce the entries equal to one
to zero. Write $j,k$ for the multiplicities at one and zero
before reduction, $r=j+k$, and $\beta$ for the remaining turns.
The assumption is a fixed positive minimum circular distance
between **distinct** turns. Coincidences can have arbitrary
multiplicity. Constants may depend on this distance.

After removing the shortest Gaussian, the Euclidean prefactor,
the Weyl shift and the explicit volume and power factors of
Theorem 1.1, the correction to heat is a polynomial $P_j(q)$
times $1+O(e^{-cT})$. The polynomial has constant term one and
degree at most $jk$. Its logarithm has a **convergent series**
on a fixed disk in $z$, with first term

$$
-\frac{jk}{2T}\left(r+\sum_\beta\frac1{\beta(1-\beta)}\right).
$$

This statement concerns a neighborhood of zero in scaled time.
The proof gives no numerical threshold for applying the estimates.
The other lifts have an exponentially small relative contribution
there and are included in the full heat comparisons.

## Consequences

- At fixed proportions of the multiplicities, the corrected
  logarithm per extreme pair has an expansion in **even inverse
  powers of the degree** with a factorial bound on the remainder.
  The leading change between degrees $n<N$ at fixed small $z$
  is $(n^{-2}-N^{-2})z^2$. The logarithmic correction decreases,
  and the quantities $J/(jk)$ and $C/(jk)$ in Section 6 increase.
- The moving zero $e_j$ of the mixed derivative on a consecutive
  central edge has a convergent expansion up to an exponentially
  small error, including when the label is one step from symmetry.
  The fourth coefficient in $q$ is −264 at $(n,j)=(20,9)$ and
  +416 at $(22,10)$. Thus even near zero physical time the fourth
  derivative of the distance from the midpoint has no universal
  sign. This leaves the all-time first derivative question in
  [the motion paper](su-times.md) open in the remaining degrees.
- Section 8 gives the expansion of **each gap** between adjacent
  logarithmic zeros within one cluster. It includes the first
  and last internal gaps, and the corresponding second difference
  of logarithmic heat. Its error estimate is independent of $jk$.
- In even degree, at the last left edge, take $s=T/n$ and the
  endpoint $D=0$. If $s/\sqrt n\to a>0$, the ratio of the
  periodic sums of weights at labels $n-2$ and zero tends to
  $1/(64a^2)$. For $a<1/8$ the pair reverses, also for small
  positive $D$ by continuity. This illustrates the need to
  handle adverse pairs together in the
  [all-edge proof](su-projections.md).

## Proof checks

1. The rectangular residue and the expectation of traces of two
   matrices of anticommuting variables satisfy the same recursion.
   Check the orientation of the internal and external contractions.
2. The operator norm of a rectangular matrix of annihilation
   operators is bounded by $\sqrt{j+k-1}$. After a tree of
   contractions each trace is still an alternating cycle.
   Counting the remaining indices gives convergence for the
   logarithm, including under perturbations of the exterior field.
3. In the longer lifts, the ordinary columns retain the original
   zero multiplicity in their residue, while the number of selected
   columns can change. The estimate compares the two logarithms
   before bounding the exceptional integrals.
4. To pass to different degrees, retain both matrix dimensions as
   polynomial arguments. Interpolating first in these arguments
   allows the auxiliary degrees to be consecutive even when the
   actual degrees are constrained by the rational proportions.

## Reproduction

From the repository root use Python 3.12 with python-flint 0.9.0
and SymPy 1.14.0.

```text
python verify/check_cut_expansion.py
```

The program verifies the formal logarithm and parity through
degree six and the moving zero through degree four. It compares
2,178 exact coefficients in 429 polynomials with independent
confluent determinants through degree ten. A separate adjugate
calculation verifies the moving zero in nine examples through
degree 24. The last test uses real balls and bounds for all omitted
lifts in 38 comparisons of replicated spectra. See Section 10
for the determinant and the derivative majorants.

The [Lean proof](../lean/README.md) of the first-segment mean
inequality is separate. This analytic and computational draft
awaits independent review.
