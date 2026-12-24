# Contraction and classification for the zeros of circle heat determinants

[Paper](../paper/zero-contraction.pdf) · [Source](../paper/zero-contraction.tex) · [Paper guide](../PAPERS.md)

## Main results

The ordered real solutions of equation (1), after fixing a common
translation, correspond exactly to nondecreasing terminal velocities
of spread at most two. The velocities at both ends exist, even when
several terminal velocities coincide. Sections 1–5 concern the
differential equation alone. The heat determinant identification in
Section 6 uses the [winding zero theorem](../paper/su-winding.pdf).

Take two such trajectories. Subtract their positions, divide by T
and remove the coordinate mean. Each sum of the largest k entries
at s ≤ T is bounded by its value at T times

    exp(−2 √(3n) (coth(s/2) − coth(T/2))).

The same bound holds with the terminal data on the right.
The shift by one label gives majorization of the entire vector
of normalized gaps. In particular, each gap divided by the
period is at least (1 − exp(−2 √(3n) (coth(s/2) − 1)))/n.

In reciprocal time, these differences follow a Markov evolution
with symmetric rates. The limiting generator has eigenvalues
−π² k(n−k). The first elementary symmetric function of the
centered circle endpoints that differs between the two
configurations determines the rate that occurs. Theorem 7.1
gives its coefficient. Theorem 8.1 gives a uniform two-sided
estimate in these coordinates, even for nearby endpoint lists.
At a fixed positive time the zero row recovers the terminal data.

## Checks

Run with Python 3.12 and python-flint 0.9.0.

```text
python verify/check_zero_contraction.py
```

[The check](../verify/check_zero_contraction.py) evaluates the
original Gaussian determinant with interval bounds on every
omitted tail. It uses 1080-bit working precision. The signs are
checked at the ends of disjoint ordered intervals. Identifying
the indexed zeros uses the count in one period and the sum
normalization (17). Those facts come from the winding theorem.

* For every 2 ≤ n ≤ 10 and 1 ≤ k ≤ n/2, combine two regular
  polygons as at the end of Section 7. At q = 2⁻¹⁶ the script
  brackets every normalized zero within 10⁻⁴ times q raised to
  k(n−k) of the predicted position. All **180 zeros in 25 modes**
  passed. The smallest scale was 2⁻⁴⁰⁰.
* For degrees 2–8, compare **23 pairs** at q = 2⁻¹², 2⁻⁶ and
  2⁻³. The tests include repeated turns and nonzero lower
  characters shared by both configurations. The computation
  differentiates repeated rows using Taylor coefficients.
  Newton iteration only proposes intervals. A division-free
  Laplace expansion checks both signs using all terms with
  absolute lift at most 32 plus enclosures for the tails.
  All **774 zero brackets** and **212 majorization comparisons**
  passed. At the smallest q all **23 ratios** of squared
  distances to the leading metric were within 2% of one.

These finite checks do not supply uniform error constants for
the asymptotic theorems. The proofs are analytic.

## Formal scope

[Lean](../lean/README.md#comparison-of-two-rows) checks
[finite-time majorization](../lean/FirstFoot/CoolMajor.lean),
[terminal majorization and uniqueness for given ends](../lean/FirstFoot/CoolUnique.lean)
and the [initial velocities given the center](../lean/FirstFoot/CoolInitial.lean).
The [bilinear argument](../lean/README.md#from-the-bilinear-equation-to-the-force)
supplies the zero dynamics for the first-foot application from
smooth product representations and the heat equations.

The classification, including existence and automatic limiting
velocities, the Markov generator and the character estimates
extend beyond that formal scope. The manuscript is a research
draft and has not received independent peer review.
