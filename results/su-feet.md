# Heat at the projected points on consecutive central edges

[Paper](../paper/su-feet.pdf) · [Source](../paper/su-feet.tex) · [First-foot proof](su-mean.md) · [Zero motion](zero-contraction.md)

## Result

Use the trace metric, heat generator Δ, T = π²/t and m = n−1. The
edge from central vertex j to vertex j+1 is parametrized by

    Fⱼ(D) = Kₜ(exp(2πi j/n) exp(2πi D diag(1/n,…,1/n,−m/n))).

Take n ≥ 4, 1 ≤ j ≤ m−1, T > 0. The foot of the perpendicular from
the identity is D = p = j/m. At the foot the group element is
**diag(exp(2πi j/m) Iₘ, 1)**. These are exactly the nonidentity central
elements of the standard embedded SU(m). The edge is normal to SU(m).

At each such point,

    sign(∂T ∂D log Fⱼ) = sign(∂D log Fⱼ) = sign(2j−m).

In particular the winding mean is strictly below j on the left,
equal to j at the symmetry midpoint and strictly above j on the right.
Each strict sign gives a rise on a shortest ray at every positive
time by taking D slightly closer to the nearer end vertex.
The derivative along the ray at the foot itself vanishes.

For j < m/2 and **all 0 < D ≤ p** the proof gives the stronger bound

    ½ ∂T ∂D log(exp(T m(D−p)²/n) Fⱼ(D)) = E[Lⱼ] − j < 0.

Inversion gives the opposite inequality on p ≤ D < 1 for j > m/2.
The Gaussian correction vanishes in the mixed derivative at p. It
matters elsewhere. The theorem leaves open the uncorrected sign
away from the projections, and edges between nonconsecutive vertices.

## Proof dependencies

The [first-foot manuscript](../paper/su-mean.pdf) proves the determinant
inputs, probability split, reflection order, kernel comparison, two-angle
method and contour. The new proof records the index changes explicitly.
It also uses the [alternant expansion](../paper/zero-contraction.pdf)
near the uniform grid.

- Theorem 3.2 interlaces consecutive degrees in the undisplaced rows.
  This places the lower phase within one angle of the required label.
- Lemma 3.1 orders zero velocities by projecting onto the set of
  nondecreasing lists. Thus each individual gap increases weakly.
- Lemma 5.1 pairs the force across a block boundary with the excess
  length of the reflected gap. Integrating gives a lower bound for
  the block sum. Equation (15) distributes each adverse difference
  over all its contributing gaps, allowing several pairs to reverse.
- The last two sections prove a uniform scalar bound. The parameter
  split estimates the size of the same terms throughout. All inequalities
  are analytic and the constants can be checked by hand.

The [Lean theorem](../lean/FirstFoot.lean) covers j = 1 at its foot,
including the law, mixed identity and strict slope for the normalized
Gaussian coefficient. The extension to other j and to the corrected
segments is an analytic proof. The identification with heat on SU(n)
is also analytic.

## Checks

Run from the repository root with Python 3.12, python-flint 0.9.0,
SymPy 1.14.0 and mpmath 1.3.0.

```text
python verify/check_su_feet_bounds.py
python verify/check_su_feet_characters.py
python verify/audit_su_feet.py
python verify/audit_su_mean.py
```

[Exact algebra](../verify/check_su_feet_bounds.py) checks the integrated
force, the factor of two between the kernel ratio and equation (16),
and all three derivative polynomials. It tests the strict endpoints
with 240-bit Arb arithmetic.

[Character sums](../verify/check_su_feet_characters.py) use 250-bit ball
arithmetic. The check starts with the Weyl numerator expanded along
the single distinct eigenvalue. With aᵢ = λᵢ+n−1−i the remaining minor
has the dimension for the n−1 exponents after aᵢ is removed. This groups
the series by the two integers n times the Casimir and |λ|−n aᵢ.
Both derivatives and their product can then be evaluated directly.
The shell bound in the code includes the omitted parts of the value
and all three derivative series. It uses times with t(n−1) > 2 log n.
That restriction is specific to this check.

All 60 foot evaluations in degrees 4 through 12 passed. Both signs
were strict in 56 cases and the four symmetry cases contained zero.
All 28 corrected interior comparisons passed. For SU(6), T = 12,
j = 2 and p = 2/5, the 6,188-character sum gives

    −0.03782095 < ∂T ∂D log F₂(p) < −0.03782094.

The common tail bound before division is below 2 × 10⁻²⁴.
This check uses neither the law nor any zero of the determinant.

[Block and contour checks](../verify/audit_su_feet.py) are numerical.
All 15 row tests passed, in degrees 4 through 14 with both parities,
including positions forcing every reflected pair to reverse.
The largest sampled value of the left side of (17) divided by n
was below 0.082. All ten extra law and contour comparisons passed,
including four points strictly before the foot. The largest absolute
difference between the tail mean and the mixed derivative expression
was below 3 × 10⁻²⁷. The original eight
[first-foot tests](../verify/audit_su_mean.py) also passed.
