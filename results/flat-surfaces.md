# Which flat tori can have even one good time?

[Manuscript](../paper/flat-surfaces.pdf) · [Source](../paper/flat-surfaces.tex) · [Calculation record](../submission/verification/flat-roots.txt)

A time is good if the heat kernel is nonincreasing along **every**
minimizing geodesic starting at **each** pole. This includes the part
arbitrarily close to the cut. The generator is $\Delta$. Write $s=1/(4t)$
for the exponent of the periodized Gaussian.

## Scope

| Hypothesis | Result | Where to check |
|---|---|---|
| Closed connected flat surface | A good time exists exactly on rectangular and regular triangular tori. In both cases the decrease is strict at every positive time. | [Theorem 1.1](../paper/flat-surfaces.pdf#page=1), §§2–6 |
| Closed connected flat manifold | A constant heat diagonal at one time forces a torus. | [Theorem 1.2](../paper/flat-surfaces.pdf#page=2) and [proof](../paper/flat-surfaces.pdf#page=3) |
| Orthogonal sums of scaled lattices $Q\subseteq\Lambda_i\subseteq Q^*$ with $Q$ an irreducible simply laced root lattice | The positive factors, up to similarity and orthogonal decomposition, are exactly $A_1,A_2,D_4$. | [Theorems 1.3 and 1.4](../paper/flat-surfaces.pdf#page=2), §§9–18 |
| Lattice reflections acting irreducibly, or an orthogonal product of such tori | The same three factors give the full list. | [Corollary 1.5](../paper/flat-surfaces.pdf#page=2) and the primitive-vector argument on p. 3 |
| A lattice invariant under independent changes of coordinate signs in some orthonormal basis | The same list at a single time, including every rectangular torus modulo a subgroup of half-period translations. | [Theorem 1.6](../paper/flat-surfaces.pdf#page=3), [§§19–23](../paper/flat-surfaces.pdf#page=23) |
| Arbitrary lattice in higher dimensions | Infinitely many distinct good times imply the same list. The single-time question remains open outside the cases proved. | [Classification paper, §7](../paper/classification.pdf) |

For the surface and irreducible reflection classifications the same
tests work for nonzero finite positive sums. On those tori the tests
apply off the pole to positive powers of
$(-\Delta)^{-1}$ on mean-zero functions. See [§7](../paper/flat-surfaces.pdf#page=8)
and the end of [§18](../paper/flat-surfaces.pdf#page=23). The absolute
size of an inverse power at the pole may be infinite. We leave open
the extension to mixtures in Theorem 1.6.

## Geometry behind the signs

At a planar farthest point surrounded by three shortest lifts,
nonpositive radial derivatives force the gradient to vanish. A fixed
direction of nonzero derivative therefore suffices at each excluded
shape. [Theorem 8.1](../paper/flat-surfaces.pdf#page=8) also confines
the minima of positive sums to two strips with a possible boundary
point. The equality cases in the mirror comparisons matter.

The higher-dimensional test in [§9](../paper/flat-surfaces.pdf#page=11)
takes $q\perp u$ and a line $q+vu$ of shortest representatives
carrying a gradient parallel to $u$. Then
$$
\langle q+vu,\nabla\Theta_s(q+vu)\rangle
  =v\,\frac{d}{dv}\Theta_s(q+vu).
$$
A nonzero line derivative at $v=0$ gives a radial rise on one side,
including an interval just before the endpoint by continuity. The
**sign** of the displacement can be fixed across times. Its magnitude
need not be uniform. Other cases exhibit a positive radial derivative
directly.

* [Type A](../paper/flat-surfaces.pdf#page=12) uses a determinant of
  two Neumann heat kernels to order the Gaussian masses $H_m(j)$
  on consecutive residue classes. [The dual case](../paper/flat-surfaces.pdf#page=16)
  compares a ratio of two circle integrals with a ratio of slopes.
  The two estimates overlap at $s=8$.
* [Type D](../paper/flat-surfaces.pdf#page=13) uses the extra reflection
  in dimension four to eliminate the alternating circle derivative.
  For the half-integral extensions there is a second identity at
  $D_8^+=E_8$. The vanishing of this particular test in dimension
  eight requires a different direction there.
* [Types E₆, E₇ and E₈](../paper/flat-surfaces.pdf#page=13) use a line
  in the minimizing cell with signs $+,-,+$, respectively. On
  [the two distinct duals](../paper/flat-surfaces.pdf#page=18)
  the radial derivative itself is positive.

## The three-coordinate calculation

Use $\Lambda_{k,d}=\Pi\{z\in\mathbb Z^n:\sum z_i\equiv0\bmod k\}$
for $kd=n$, with $\Pi$ the orthogonal projection to the zero-sum
hyperplane. The dual exchanges $k$ and $d$. The root and weight
cases have $d=1$ and $k=1$, respectively.

For $k,d\ge2$ and $n\ge10$,
[Proposition 16.1](../paper/flat-surfaces.pdf#page=18) uses the
first three entries of the point and direction
$$
q=(1,1,-2,0,\ldots,0)/3,\qquad u=\Pi(1,1,1,0,\ldots,0).
$$
Set $L=n-3$. The negative of the directional derivative has the
sign of each of $T_{k,d}(s)$ and $T_{d,k}(\pi^2/s)$, where
$$
T_{k,d}(s)=
\sum_{b\equiv1\bmod k}(L+3b)e^{-s(L+3b)^2/(3nL)}H_L(b).
$$
In the image sum the factor is $H_3(0)-H_3(1)>0$ after subtracting
a symmetric term. In the frequency sum the two nonzero residue
classes contribute equally. This reduces the entire problem to
$s\ge\pi$.

For $L\ge140$, [§17](../paper/flat-surfaces.pdf#page=20) matches
negative terms near multiples of $L$ to positive terms near zero.
The remainder is controlled by log concavity of Gaussian convolution
coefficients and an entropy bound. For the other 438 ordered pairs
with $10\le n\le142$, two separate finite proofs are available.

1. [Rational bounds](../verify/check_flat_intermediate.py) compare
   the negative part to one or two retained positive terms.
   The worst upper bounds, rounded up, are 0.95291 for $k=2$,
   $3.14\le s\le4$, 0.94826 for $k=2$, $s\ge4$, and 0.92526
   for $k\ge3$, $s\ge3.14$. All include the omitted tail.
2. [Interval products](../verify/audit_flat_intermediate.py) work
   directly in $z=e^{-s}$ on 24 subintervals per pair. The normalized
   lower bound is greater than 12 in each of the 10,512 comparisons.
   This check uses neither of the block ratio estimates.
3. [A separate diagnostic](../verify/audit_flat_exchange.py) tests
   both full sums and both reduced sums against one another 1,796
   times, including the vanishing cases in dimensions seven and
   eight. The samples check the reduction and its signs.

The [smaller cases](../paper/flat-surfaces.pdf#page=22) use
$\Lambda_{2,2}\simeq\mathbb Z^3$, $E_7,E_7^*,E_8$ and two
five-dimensional tests. For $n=6,k=2$ it is important to use
the radial test at $(3,1,0,0,-1,-3)/6$. The three-coordinate
point does not admit the same two-sided minimizing variation.

## Finite sums and error control

The cutoff is strict. Count zero whenever it lies in the ellipsoid.
The first column of counts uses vectors at squared distance less
than 5 from the specified point. The second uses frequencies at
squared norm less than 11.

| Lattice | Images | Frequencies |
|---|---:|---:|
| $E_6$ | 375 | 10,423 |
| $E_7$ | 930 | 26,393 |
| $E_8$ | 2,596 | 56,881 |
| $E_6^*$ | 1,152 | 4,159 |
| $E_7^*$ | 1,690 | 14,673 |
| $\Lambda_{2,3}$ | 368 | 1,703 |
| $\Lambda_{3,2}$ | 237 | 2,343 |

Use images for $s\ge9/2$ and frequencies for $s\le9/2$.
After removing the relevant first exponential, the tail is below
$1/100$ in either range. The first shell in an image sum can
cancel. The calculations retain the first **nonzero** coefficient.

* [Root calculation](../verify/check_flat_roots.py) and
  [dual calculation](../verify/check_flat_duals.py) complete squares
  over the rationals. They bound the finite sums with Bernstein
  coefficients or signed coefficient estimates.
* [Root orbit check](../verify/audit_flat_roots.py) and
  [dual orbit check](../verify/audit_flat_duals.py) enumerate dominant
  labels and apply simple reflections. They bound the tails by
  one-dimensional sums and use interval evaluation on 5,120 pieces.
* [Parity products](../verify/check_flat_parity.py) use the realization
  inside $E_8$ or its projection. They share target coefficients and
  sine bounds with the first calculation. Their construction of the
  lattice sums is separate.
* In dimension five the two intermediate-lattice programs compare the
  tables by enumeration in a projected basis and by residue classes
  in six coordinates. The [table checker](../verify/check_printed_tables.py)
  reads back the polynomials, bounds, counts and finite comparison rows
  from the manuscript.

## Independent changes of sign

In an orthonormal basis suppose the lattice admits each coordinate
reflection. Write $2\pi R_i$ for its primitive axial periods. The
difference between a period and its reflection in coordinate $i$
has to be an integral multiple of this axial period. Every coordinate
is therefore a multiple of $\pi R_i$. The lattice is determined by
which lists of odd coordinates are allowed. They form a binary linear
code acting on a product of circles by half-periods.

[Section 19](../paper/flat-surfaces.pdf#page=23) uses
$x_i=t/R_i^2$ and $a_i=\pi^2/(4x_i)$. Let $P(x)$ be the downward
log slope at $\pi/2$ for the circle density of period $2\pi$, and
$Q(x)$ the corresponding three-sphere slope. The three steps are as
follows.

1. **One simultaneous shift.** For [three circles](../paper/flat-surfaces.pdf#page=25)
   the convexity of the log endpoint ratio and the triangular identity
   rule out unequal radii. For [four or more](../paper/flat-surfaces.pdf#page=26)
   the all-equatorial point is on a cut hyperplane. The row sums of the
   Hessian multiplied by the times $x_i$ must agree. Lemma 21.1 shows
   the row with smallest time exceeds that with largest if the times
   differ. Only four identical circles work, by §13. For two circles
   the squared-radius ratio must be one or three, up to interchange.
2. **All even shifts.** Set only two angles at the equator and the
   rest at zero. The [two-row identity](../paper/flat-surfaces.pdf#page=28)
   and strict concavity of $1/\theta_3(4x)^2$ force at most two
   distinct radii. For an unequal pair $x<y$, Lemma 22.2 forces
   $y<3x$. At the test point $(2/3,1/3,1/3)$ in units of a long
   half-period, correcting parity among those three coordinates
   costs $1/3$ in squared distance. An outside coordinate costs at
   least $x/y>1/3$. This justifies using the whole local line of
   shortest representatives from §11. Only the equal four-circle
   case survives.
3. **General shifts.** Represent the code by columns over the binary
   field. [Lemma 23.1](../paper/flat-surfaces.pdf#page=30) retains every
   column in a chosen subspace. Set omitted coordinates at the
   equator. Each omitted derivative vanishes since within each fiber
   its two signs occur equally often. The resulting restrictions
   and rotations of equal pairs leave disjoint parity conditions
   on sets of four. If two such sets overlap, the proof reduces
   the union to the six-circle obstruction, to $E_7^*$ or $E_8$,
   or to the three-coordinate test with an explicit extra factor.

The [rational comparison](../verify/check_flat_coordinates.py)
in §21 uses 300 intervals for the two functions of $y$ and 350
intervals for each of four rows in $x$. A [second calculation](../verify/audit_flat_coordinates.py)
bounds the derivative in (34) from the Fourier series on 1,188,000
boxes. It uses monotonicity to reach $x=0$ by a one-sided limit.
These two calculations cover the whole middle range. The early
and late estimates use analytic inequalities.

The same program compares 924 values of the tests for selected
radii and times in two expansions. [The binary check](../verify/audit_flat_codes.py)
covers 2,068 sets of odd-weight columns containing the standard
basis through rank five. It also constructs the exceptional simple
systems in the seven- and eight-column cases. These are diagnostics
for the general argument. See the [short calculation record](../submission/verification/flat-coordinates.txt).

## Reproduction

Run from the repository root with Python 3.12 and the dependencies in
[requirements-papers.txt](../verify/requirements-papers.txt). Keep
assertions enabled. The [complete suite](../verify/run_paper_checks.py)
runs the following checks as part of its 76 commands.

```text
python verify/check_flat_surfaces.py
python verify/audit_flat_surfaces.py
python verify/check_flat_reflections.py
python verify/audit_flat_edges.py
python verify/check_flat_roots.py
python verify/audit_flat_roots.py
python verify/check_flat_parity.py
python verify/check_flat_duals.py
python verify/audit_flat_duals.py
python verify/check_flat_intermediate.py
python verify/audit_flat_intermediate.py
python verify/audit_flat_exchange.py
python verify/check_flat_coordinates.py
python verify/audit_flat_coordinates.py
python verify/audit_flat_codes.py
```

The first command samples the two planar expansions with mpmath.
The [other planar comparison](../verify/audit_flat_surfaces.py)
encloses 270 values at 90 choices, and the [reflection calculation](../verify/check_flat_reflections.py)
compares 1,320 pairs at 330 points. [Direct and Fourier checks](../verify/audit_flat_edges.py)
of the analytic root cases give 1,071 type A and 198 type D comparisons.
The dual orbit program includes 460 checks of classical derivatives.
These diagnostics are separate from the proofs for continuous parameters.
The flat results are outside the project's Lean formalization.
