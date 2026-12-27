# Verifying the isolated heat time

[Manuscript](../paper/isolated.pdf) · [LaTeX](../paper/isolated.tex)

Theorem 1.1 concerns the quotient of **n copies of a unit m-sphere**
by the map taking every coordinate to its antipode. The heat equation
uses the Laplace–Beltrami operator with no factor of one half. For
m ≥ 2, exactly three factors give a singleton set of good times.
Replace the radius by R to multiply all times by R². Theorem 10.1
excludes all unequal choices of radii for a simultaneous flip at fixed
dimension m ≥ 2. Theorem 1.3 classifies arbitrary subgroups of
coordinate flips at common radius or common dimension m ≥ 2.

## Reproduction

The first four programs supply the finite inequalities in the proof.
The next six audit them and the algebraic reductions. The last
program illustrates the asymptotic formula. Tested with Python
3.12.10, python-flint 0.9.0, SymPy 1.14.0 and mpmath 1.3.0.

```
python -m pip install -r verify/requirements-papers.txt
python verify/check_isolated.py
python verify/check_isolated_times.py
python verify/check_radii.py
python verify/check_sphere_codes.py
python verify/audit_isolated.py
python verify/audit_isolated_times.py
python verify/audit_radii.py
python verify/audit_sphere_codes.py
python verify/audit_sphere_fourier.py
python verify/audit_sphere_geometry.py
python verify/diagnose_isolated.py
```

| Check | Terminal regions | Greatest depth |
| --- | ---: | ---: |
| Spatial, Arb | 13,341 | 27 |
| Spatial, integer intervals | 9,947 | 26 |
| Early endpoint comparisons | 14,167 | 17 |
| Early, integer intervals in reciprocal time | 15,081 | 16 |
| Late sign or derivative | 251 | 11 |
| Late, polynomial in exp(−2t) | 52 | 7 |
| Four-factor late sign | 75 | 8 |
| Four factors, polynomial in exp(−2t) | 29 | 4 |
| Radius estimates, Arb, small range | 460 | 10 |
| Radius estimates, Arb, derivative of kE₂ | 2,180 | 15 |
| Radius estimates, integers, small range | 825 | 9 |
| Radius estimates, integers, derivative of kE₂ | 3,964 | 11 |
| Code inequalities, spectral endpoints | 719 | 10 |
| Code inequalities, time Taylor products | 383 | 6 |
| Code inequalities, integer Fourier sums | 3,801 | 10 |

The scalar estimates for dimensions ≥ 256 also use seven intervals of
the variable mt between 3 and 16. All remaining unbounded ranges use
analytic inequalities. The time program recomputes the scalar tests
using the list of integer bracket endpoints from the spatial program.
It needs the first file beside it.

## Why this certifies a single time

The equality in equation (2) is necessary because of two shortest
segments to the same cut point. A sign change brackets a solution.
At an exact solution both endpoint derivatives vanish. Points sampled
at a rounded time could miss a small rise near the cut.

Instead the spatial proof works throughout each closed time bracket.
Its crucial test near an original vertex y applies to D(x) − D(y),
where D is the negative radial derivative with the normalization of
equation (4). The constant term is identically zero, so no approximation
to the actual root is needed. At every other center the test applies
to D itself and requires a strictly positive constant term. The
directional zero identities use only symmetry. These checks give the
minimum over the entire angular domain in terms of vertex values,
even away from the root. The same argument gives the exact maximum
endpoint derivative in Theorem 9.1.

## Second spatial implementation

[The audit](../verify/audit_isolated.py) uses the Python standard
library only. It imports no routines from the primary calculation.
Both implementations use the spherical expansion, the analytic tail
bounds, the six vertices and a Taylor inequality. The differences
are in the arithmetic, angular representation, derivatives, domain
decomposition and local positivity test.

- Represent each interval by two integers in units of 2⁻⁸⁸. In a
  product use the minimum and maximum of the four exact products and
  round down and up, respectively. Division is by positive integers.
  Bound π by Machin’s identity with alternating arctangent series.
  At bracket endpoints use the alternating exponential series for
  exp(−t) through degree 29 with its next-term bound.
- Tetrahedron vertices have integer coordinates in units of 2⁻³².
  Each bisection checks exact divisibility. Use half-angle square
  roots with integer rounding for dyadic cosines, then monotonicity
  and reflection to enclose sine and cosine on intervals.
- Use the power coefficients of the Gegenbauer polynomials through
  degree 13. Expand each coefficient of the normalized even and odd
  parts with the power of q reduced before evaluation. For a tail
  starting at j = 14 and derivatives through order three, the common
  majorant is 2¹⁴ · 14³ · (2/3)¹⁸². For the single case covering every
  m ≥ 25, the bound b ≤ 3/5000 suffices in Lemma 3.1.
- Horner differentiation in the cosine variable gives the first
  three derivatives. Use the chain rule and form the jets of
  −r f′(r) first, then combine products for πD and its first two
  derivatives with respect to radians. The primary program instead
  uses cosine modes and differentiates the density before contracting
  with the angular coordinates.
- Cone from F to the faces opposite F. The three tetrahedra are
  ABDF, BCDF and BCEF, with the quadrilateral ABCD split along BD.
  Bisect a longest edge whenever the local test is inconclusive.

The local lower bound has the form
$\sum_{ij} C_{ij}\lambda_i\lambda_j$ for barycentric weights
$\lambda_i$. The entries are lower bounds on the left side of
(5), with the additional positive scale π. Multiplying by
$\sum_k\lambda_k=1$ and symmetrizing gives the cubic coefficients
$(C_{ij}+C_{ik}+C_{jk})/3$. All must be nonnegative. The pure
coefficients must be positive for every vertex different from the
Taylor center. This proves strict positivity except possibly at a
center whose own value was subtracted. The primary program uses
the quadratic test directly. In either method the integral Hessian
in Taylor's formula ranges over the box containing the center and
all four vertices.

The implementations cover 2,405 and 1,971 cells respectively in
dimension two alone, and 451 and 330 for the single family m ≥ 25.
To repeat just these two cases in the second implementation run
`python verify/audit_isolated.py 2 25`.

## Second time-axis implementation

[The independent program](../verify/audit_isolated_times.py) uses only
Python integers and fractions. It takes no brackets or coefficients from
the primary calculation. It recovers all 23 pairs of consecutive
$10^{-12}$ endpoints by bisection. The two programs share the analytic
reduction, including the monotonicity of the endpoint ratios.

For early times bisect in $1/t$ and compare by cross multiplication.
Enclose exponentials by alternating series at one sixteenth of the
argument followed by four squarings. The coefficient of $h^j$ in
$(1-2h/\sqrt r+h^2)^{-(m-1)/2}$ times $j!\,r^{j/2}$ is an integer.
Use its recurrence at $r=2,4$ to evaluate the two nontrivial cosines.
The evolving majorant
$B_j=\binom{j+m}{m}e^{-j(j+m-1)t}$ has decreasing ratio
$(j+m+1)e^{-(2j+m)t}/(j+1)$. Once that ratio is below one half,
the tail starting at $j$ is at most $2B_j$. Every acceptance test
uses outward-rounded integer bounds, with more precision on retry.

At late times put $q=e^{-t}$ and $y=q^2$. Multiply the spectral
polynomials through degree 21 exactly in $\mathbb Q(\sqrt2)$ and retain
terms whose total harmonic degree is odd. After canceling $q^m$ in
$T_2$ and $q^{m+2}$ in $T_3/q^2$, only nonnegative integral powers
of $y$ remain. Enclose each polynomial by interval Horner evaluation.
Every interval either excludes zero or, for $T_2$, has strictly
positive derivative in $y$. Check positivity of $T_3/q^2$ throughout.

For the omitted products choose one factor with degree $j\ge22$.
Charge it the entire loss from removing powers of $q$ and differentiating
in $y$. With $R=17/25$ it is bounded by
$a_j=27^j(j+26)^2 R^{j^2-5}$. Indeed the total exponent multiplier
is at most the product of one plus the exponents of the factors.
The ratio $a_{j+1}/a_j$ is decreasing and below one half from 22.
Each remaining factor is bounded in this estimate by
$A=\sum_{j=0}^{21} R^5a_j+2a_{22}$. A union bound over at most
four choices gives $8A^3a_{22}<10^{-24}$ for either polynomial or
its derivative, uniformly down to $y=0$. The seven intermediate
intervals for unbounded dimension use rational upper bounds for
logarithms via the odd series after reduction to $[1,2]$.

## Unequal radii

In the row comparison in Section 10, the normalizing denominator
is $yP(y)P(x)$, or $yP_*P(x)$ in the mixed case. An earlier
description repeated the factor at $y$. The formula for $E_2$
and the subsequent inequalities are unchanged.

Theorem 10.1 needs numerical bounds only for sphere dimensions
two through five. For two spheres a second cut condition is essential.
The derivative tested on the triangular region is that of **kE₂**
at fixed x with y = kx. The factor k is the ratio of squared radii.
Proving a strictly positive derivative up to and including k = 1
handles arbitrarily small departures from equal radii.

[The primary program](../verify/check_radii.py) uses 288-bit Arb
balls. It bounds the logarithmic time rates via equation (14),
evaluating the even harmonics below degree 160 in the shifted
dimensions. It uses 32 intervals for mx and bisects linearly in my.
It also checks scalar margins from the analytic ranges.

[The second program](../verify/audit_radii.py) imports no verification
code. It differentiates before taking the ratio. Write f for the
zonal density at cosine zero and g for its first cosine derivative.
Then the slope is g/f and the rate divided by u is
f′/f − g′/g, with primes here denoting time derivatives. Both
logarithmic derivatives decrease separately. The first equals the
product of slopes in dimensions m and m + 2. The second equals
the product in dimensions m + 2 and m + 4 minus m. This uses the same
dimension shift and monotonicity as the proof, with the evaluations
done by a different formula.

Use the normalized zonal recurrence at zero and P′ⱼ(0) = jPⱼ₋₁(0)
for the cosine derivative. Each spectral term in the time derivative
is multiplied by the negative eigenvalue. Integer intervals have
unit 2⁻³²⁰. Bound exp(−u) with degree 96 and the alternating remainder.
The audit checks that the common tail from degree 128 costs less than
one unit, using q ≤ 50/51 and j⁴ for the two derivatives together.
The ratio of consecutive majorants is below one half. There are
62 intervals in mx, and the my subdivision bisects in reciprocal
time. The proof uses exact cross products for the final comparison.

## Subgroups of coordinate antipodes

[Theorem 1.3](../paper/isolated.pdf#page=2) treats arbitrary subgroups
when the radii agree or the dimensions agree and are at least two.
For the higher-dimensional factors, a good time requires that the
generators flip disjoint groups of at most three identical factors.
The triples must each be at their own exceptional time. At a common
radius any circle part must also split off. For its classification
see [the flat paper](../paper/flat-surfaces.pdf#page=3).
When both radii and dimensions vary, the simultaneous-flip obstructions
of Corollary 12.1 still apply under its hypotheses.

At a tie between three shortest lifts a first-order comparison at
the point only makes the three block derivatives equal. In Lemma 15.2
the common excess cost varies on both sides while all three lifts
continue to minimize. The weighted sum of the radial inequalities
then forces their common value to be zero. This gives three scalar
equations. For a double and two singleton blocks they contradict the
disjunction in Lemma 14.1. The following computations cover the
entire range in that lemma.

- [Endpoint proof](../verify/check_sphere_codes.py). Section 13 controls
  the loss of precision when both spherical parity ratios approach one.
  For dimensions 2 through 47 the program first certifies 1,733 steps
  using (26) and the elementary lower bound for $z$. Then it bisects
  the remaining time interval in $s=mt$. The two comparisons use
  the ratio of odd to even zonal sums at the edges of each angular
  strip. An acceptance must cover every strip and also the separate
  inequality at $v=1/3$. The program verifies the constants used
  outside the compact range, the singleton estimates in Section 16,
  and the circle comparison on 200 equatorial intervals.
- [Taylor audit](../verify/audit_sphere_codes.py). Use the generating
  function $(1-y^2)/(1-2py+y^2)^{(m+1)/2}$. At the left endpoint of
  each proposed time interval, with length $L$, expand a degree-$j$
  term as a polynomial in $u=(t-t_0)/L$ through degree 23. The
  absolute error is at most the absolute degree-24 term at $u=1$,
  since every derivative of $e^{-a u}$ for $a\ge0$ is largest in
  absolute value at zero. Add this error and the spectral tail to
  the constant ball. The spectral tail from $N=128$ is bounded by
  $2\binom{N+m}{m}\exp(-t_0 N(N+m-1))$ in the relevant dimension.
  Form the cross products of the polynomial enclosures for the
  desired inequalities before bounding them on $0\le u\le1$.
  A lower bound is the constant plus the sum of negative lower
  endpoints of all higher coefficients. The calculation uses
  256-bit Arb and six angular strips at $m=2$, one otherwise.
  It uses the analytic small-time estimate for an initial portion
  starting at dimension six. It needs no monotonicity in time
  on its spectral intervals.
- [Fourier audit](../verify/audit_sphere_fourier.py). Use integers in
  units of $2^{-352}$, Machin's formula for $\pi$, alternating
  series and multiple-angle recurrences. Evaluate the zonal sums
  by the angular Fourier coefficients of Section 3. Their sum
  is checked against the dimension of the eigenspace in each
  degree. Use (26) through $s=m/24$ if that endpoint exceeds
  $1/2$. For $t\ge1/24$, $e^{-t}\le24/25$. The tail from degree
  112, even with one angular derivative, is below one integer
  unit by the ratio bound in the code. Split in reciprocal time.
  Use seven angular strips at $m=2$ and two otherwise. Direct
  cosine differentiation at the equator gives a second check of
  the circle inequality on 113 intervals.

[The algebra audit](../verify/audit_sphere_geometry.py) differentiates
the two barrier identities, verifies the algebra of the parity tests
and checks the Hessian of each pair of block sizes. It also tests
every binary subspace of lengths one through seven, including the
zero subspaces. In all 32,501 codes it checks the shortest circuit
reduction. At length seven the number of surviving patterns for
identical spheres is 1,850 away from the exceptional time and 3,495
at that time. These counts agree with a separate enumeration that
chooses unused coordinates and partitions the rest into blocks of
permitted sizes. The general proof is in Sections 15 and 16.

[Recorded output](../submission/verification/sphere-codes.txt) includes
the dimension counts for all three implementations.

## Large-dimension diagnostic

Use the explicit zonal polynomials, unscaled densities and logarithms
in equation (2), with m + 70 decimal digits and cutoffs of 24 and
30 terms. Write τₘ for the leading expression in Theorem 1.2 and
ρ = √2 − 1. The observed values of (tₘ − τₘ)/(m²ρᵐ) are as follows.

| m | Normalized deviation |
| ---: | ---: |
| 32 | −0.024042657751995 |
| 128 | −0.020836428987420 |
| 512 | −0.020071240015386 |
| 1024 | −0.019945115901891 |
| Predicted limit | −0.019819393363101 |

Agreement at two cutoffs gives a diagnostic. The limit itself follows
from the degree-two and degree-three calculation in Section 6.
The programs and the manuscript have not been independently refereed.
