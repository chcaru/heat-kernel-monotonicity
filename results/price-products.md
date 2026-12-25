# The four-point inequality with rank-one local factors

[Paper](../paper/price-products.pdf) · [Source](../paper/price-products.tex) · [Checks](../verify/check_price_products.py)

## Scope

Let M be a compact connected Riemannian symmetric space. Assume that
each nonflat irreducible factor on the universal cover has rank
one. At every positive time and every triple the logarithmic gap
in [Price’s four-point inequality](https://arxiv.org/pdf/1612.07306#page=7)
is bounded above and below by positive multiples of

```
sum over B of d(o_B,x_B)^2 d(o_B,y_B)^2 .
```

Here B runs through the blocks in a finest metric product
decomposition of M itself. The global rank can be arbitrarily
large. Equality holds precisely for disjoint supports in those
blocks. Equations (16)–(17) give the matrix form and equality
for positive heat solutions. The threshold is every positive
time. The constants can be chosen uniformly on compact positive
time intervals.

Examples include all antipodal quotients of round sphere products,
with any dimensions and radii. On two spheres of dimensions at
least two modulo simultaneous antipodes, nonzero displacements
on separate spheres give strict inequality. For two equal circles
with the same identification, the period lattice splits along
the two diagonals. Displacements along those lines give equality.
The theorem allows arbitrary flat tori coupled to the nonflat
factors. It includes U(2) and SO(4) with bi-invariant metrics.

## Argument

* Deck transformations commute with the transvections. The only
  nontrivial identifications among the nonflat factors are coordinate
  antipodes on spheres. They can be accompanied by translations.
* Keeping both crossed inner products fixed, maximize the product
  of the two denominator values in one sphere. A small quadratic
  penalty gives a strict loss proportional to the squared area
  spanned by the two tangential projections. The maximum after
  the penalty occurs on a great circle.
* The [skew product for the planar projection of spherical Brownian motion](https://arxiv.org/abs/1806.00266)
  expresses heat on a great circle as a positive mixture of circle
  kernels. Spectral coefficients show that the available clock
  values accumulate just above the original time.
* Heat on the common flat is now a mixture of torus kernels on
  the quotient period lattice. The normalization at zero changes
  the mixing measure. The fourth-moment inequality of
  [Regev and Stephens-Davidowitz](https://arxiv.org/abs/1502.04796)
  gives the positive association needed after this change.
* Only finitely many lattice projections are possible in a compact
  rectangle of clock parameters. An undecomposed block therefore
  receives positive mass from indecomposable flat metrics. Apply
  the [quantitative flat result](gaussian-heat.md), then use the
  area loss when either point approaches the pole. The remaining
  projective factors use the [rank-one argument](../paper/rank-one.pdf).

## Checks

From the repository root with Python 3.12 and python-flint 0.9.0 run

```powershell
python verify/check_price_products.py
```

The computation uses 640-bit balls. The spherical harmonic tail is
bounded by the multiplicity times the heat exponential on each
degree, summed by a decreasing ratio. The two-dimensional flat
Fourier tail uses a Gaussian bound on square shells.

* 60 comparisons of a great-circle Fourier series with the
  Gegenbauer recurrence and 960 divided-difference signs implied
  by the clock representation.
* 1,350 one-variable reductions with varying endpoint weights.
* 640 comparisons over all 16 antipodal subgroups on three
  spheres, with 416 strict and 224 equality cases.
* 15 flat or mixed cases, with nine strict and six equality cases.
  They include changes in the inverse flat metric that couple
  two initially separate spherical displacements.

An equality case is checked by enclosing zero in a ball of absolute
upper bound below 10⁻⁶⁰. The analytical proof establishes equality.
The manuscript is a research draft, without independent review or
Lean formalization.
