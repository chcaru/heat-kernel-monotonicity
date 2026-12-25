# The sharp four-point heat inequality at short times

[Paper](../paper/price-short.pdf) · [Source](../paper/price-short.tex) · [Root checks](../verify/check_price_roots.py) · [Pole checks](../verify/check_price_pole.py) · [Cut-locus checks](../verify/check_price_cut_locus.py)

## Statement and scope

For every locally irreducible Riemannian symmetric space of
compact type there is a positive time threshold such that
[Price’s four-point inequality](https://arxiv.org/pdf/1612.07306#page=7)
holds **for all triples** at every positive time below the
threshold. Write r,s for the two distances to the pole, and
L for the logarithm of the quotient in equation (1).

The exact best coefficient of r²s² is b(t), one quarter of the
minimum fourth derivative of log heat at the pole on a repeated
pair of commuting unit directions. There is a further lower bound
c r²s²(r²+s²) for the remainder, c > 0 independent of time in this
range. Consequently equality in the four-point inequality requires
r = 0 or s = 0. The Hessian estimate in Corollary 1.2 includes
the sharp distance correction 2b(t).

As t tends to zero, b(t) tends to one sixtieth of the minimum
of tr(RᵤRᵥ) on commuting unit pairs. Section 8 computes this for
every restricted root system. For SU(n) with the trace metric the
answers are 1/120 in degree two, 1/320 in degree three and 1/480
for every degree from four onward.

The result allows non-simply-connected spaces and yields a sum of
bounds on products. It gives no numerical threshold, no uniformity
in the rank and no reduction for finite quotients coupling local
factors. See the separate [large-time group theorem](price-quotients.md),
[flat torus comparison](gaussian-heat.md) and [all-time rank-one paper](../paper/rank-one.pdf).

## Points to check in the argument

1. Formula (10) lifts the reversed second path horizontally,
   fixing the lift at the terminal identity. The two actions have
   opposite additional velocities. The sum of their squared norms
   gives the path energy inequality.
2. Near the pole, a bracket bound absorbs the error when the
   fourth derivative is tested outside commuting planes. The
   coefficient at degree six is strictly positive on commuting
   unit pairs.
3. Lemma 4.1 integrates the heat semigroup in the normal directions
   to each component of minimizing vectors. The remaining Euclidean
   volume on the velocity orbit accounts for every conjugate
   direction. This keeps the phase as a function on the orbit
   while the endpoints move.
4. Move the split point by a transvection as one displacement
   tends to zero. At a commuting limit, splitting at 1/4 gives
   5/4 − 2/π² on a conjugate direction. The argument needs a
   value strictly above 1/3 + π²/15. A midpoint split gives only
   1/2 − 2/π².
5. When both displacements stay nonzero and squared distances
   give equality, each pair of minimizing vectors maps isometrically
   into the two target families. Additional target dimensions give
   an arbitrarily large fixed multiplier in Lemma 6.2. Pairing
   opposite normal vectors avoids any rate assumption on how the
   points approach the cut locus.

## Reproduction

From the repository root, with Python 3.12, python-flint 0.9.0 and
mpmath 1.3.0, run

```powershell
python verify/check_price_roots.py
python verify/check_price_pole.py
python verify/check_price_cut_locus.py
```

* The first script checks 18,222 exact fourth-order tensor entries
  across classical root orbits through rank 12 and all exceptional
  root systems. It checks both time splits with 256-bit balls.
* The second computes Taylor coefficients by the degree-four
  Cauchy–Binet expansion of Weyl alternants. It includes 1,066,666
  representations over SU(2) through SU(6) at t = 1/2 and 1/4 and
  bounds the omitted moments by a geometric tail. At t = 1/4 all
  mixed values in the directions minimizing the limiting polynomial
  differ from the predicted limits by less than 6 × 10⁻²⁰.
  The spectral calculation does not optimize over directions.
* The third uses 720-bit balls and the full character sum with
  tails. It imports the partition enumeration in
  [check_radial_values.py](../verify/check_radial_values.py). It tests
  a persistent conjugate root, extra conjugate roots and moving
  endpoints on SU(3), as well as two distinct minimizing lifts on
  SU(4) modulo ±I. In the latter example the difference from the
  leading limit is below 1.4 × 10⁻²⁴ at t = 1/8. The script also
  checks the Grassmannian volume calculation in equation (31)
  at (n,k) = (3,1), (4,1), (5,2). At (3,1) and t = 1/32, the
  difference from log(16/(π²t)) is below 1.6 × 10⁻⁵.

The proof is analytic. These computations are independent tests
of formulas and limiting behavior. This paper has not been
formalized in Lean or independently peer reviewed.
