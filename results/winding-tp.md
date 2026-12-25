# Winding coefficients with one free endpoint

[Paper](../paper/winding-tp.pdf) · [Source](../paper/winding-tp.tex) · [Ball checks](../verify/check_winding_tp.py)

Take the Gaussian circle heat determinant with any positive number
of particles, any fixed source, and every target but one fixed.
Use minus the remaining target turn as row parameter and the
integer winding as column index. Theorem 1.1 proves strict
positivity of all ordered minors. At a repeated parameter take
derivative rows of orders zero through multiplicity minus one,
in that order. The conclusion allows collisions with the fixed
turns and orders larger than the particle count.

For example, on the central edges write
`A_j(D) = exp(−T(j+D)²/n) F_j(D)`. If i < j < k, the graph of
Aₖ/Aⱼ against Aᵢ/Aⱼ has strictly positive second derivative on
the entire real line. Theorem 6.1 also realizes the tilted winding
probabilities as randomized rounding in the mean coordinate. The
centered noise distribution is unique, and its density has the
same strict determinant signs for integer translates.

## Proof map

1. Proposition 2.1 uses a circle of length R. Fourier operations on
   R copies of every fixed turn reduce the nR-particle determinant
   to R columns of the original one. A full turn carries sign
   (−1)^(R−1). The sine factors remove collisions.
2. Theorem 3.1 treats a general Gaussian times a positive periodic
   entire function under condition (7). In a larger period it
   places auxiliary rows in a shorter interval. An interpolation
   bound lets their effect on a prescribed minor go to zero.
   The argument gives both directions of the cyclic criterion.
3. Lemma 4.1 checks (7) for a dense set of configurations and times
   by imaginary shifts and a unique nearest lift. After continuity,
   a separate argument using a far column rules out every zero
   minor, including the derivative blocks.
4. Wronskians of the expected positive parts give the density
   in Theorem 6.1. Its integer translates are strictly totally
   positive by a reduction using Rolle’s theorem.

The earlier [Hurwitz paper](../paper/strict-hurwitz.pdf) treats
two interlaced products, including common factors, and gives
strict signs for two offsets of the heat coefficients. The new
argument permits arbitrarily many offsets for a single moving
coordinate and requires no input on the motion of zeros.

## Reproduction

Run `python verify/check_winding_tp.py` from the repository root
with Python 3.12 and python-flint 0.9.0. The proofs are analytic.
The program checks 55,405 full-series minors of orders 1 through 9,
with particle counts 1 through 6, including repeated sources,
repeated targets and moving collisions. It also compares two
evaluations of the constant in (6) in 24 cases, with periods 2
through 5. Each relative discrepancy is enclosed within 10⁻⁶⁰.

For Taylor rows the program omits a common Gaussian in the Taylor
variable. These triangular operations preserve the sign. At a
collision of multiplicity c, c leading coefficients vanish in the
determinant and row selection starts at order c. A finite Fourier
transform extracts the chosen coefficients with no aliasing in
the truncated polynomial. For omitted lifts of absolute value L
the entry bound is

```
(L+2)^p (1+2T(L+1))^r exp(−T(L−1)²)
```

where p is the largest source power and r the largest Taylor
order. The program verifies the geometric tail ratio and uses
multilinearity in the rows to bound the determinant error. For
the cyclic test it encloses each entry before taking the determinant.
The code uses no sign from the theorem inside those enclosures.

The theorem addresses one moving coordinate. It does not by itself
determine how the minima of the corrected heat kernels move in time.
The [first-foot Lean proof](../lean/README.md) is separate.
