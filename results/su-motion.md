# Two moving points on central edges of SU(n)

[Paper](../paper/su-motion.pdf) · [Source](../paper/su-motion.tex) · [Sign verifier](../verify/check_su_motion.py) · [Figure](../verify/check_su_motion_plot.py)

**Computer-assisted theorem.** On SU(4) through SU(12) the
minimum of the corrected heat profile on every nonsymmetric
inner edge moves strictly toward the perpendicular projection as
physical time increases. The point where the winding mean equals
its index moves in the same direction, staying farther from the
projection. The result covers every positive time and all 25 left
edges, with inversion giving the other 25.

The subsequent [order theorem](su-order.md) proves uniqueness of
each location over the entire edge in every degree. Its strict
increase of the winding mean is in the spatial variable. The
additional comparison and strict motion in time here use the
finite-degree estimates.

The [growing-degree paper](su-saddle.md) treats a positive fraction
of the left edges for $2T/(n-1)\ge4+\epsilon$, with $\epsilon>0$
fixed and degree sufficiently large. It also gives uniform
expansions and the spacing of adjacent mixed zeros.

The [first correction paper](su-bulk.md) adds all regular
compact sets in the scaled variables. In combination the two
large-degree results give strict motion on every nonsymmetric
inner edge on compact scaled time ranges avoiding the transition.

The subsequent [critical analysis](su-critical.md) includes the
transition, giving all edges on every compact subinterval of
positive scaled time in sufficiently large degree.

The [all-time extension](su-times.md) removes the restriction
to compact intervals, with a nonexplicit degree threshold
independent of time. The two proofs leave a possible finite
set of degrees above 12.

## What moves

Use inverse time $T=\pi^2/t$, put $m=n-1$, take $1\le j<m/2$
and set $p=j/m$. For heat from the identity at fraction $D$
of the edge from vertex j to j+1 define

$$
U(T,D)=\partial_D\log\!\big(e^{Tm(D-p)^2/n} F(T,D)\big),\qquad
H(T,D)=-\tfrac12\partial_T U(T,D)=j-\mathbb E L_j.
$$

The [all-degree sign theorem](su-projections.md) reaches $D=p$.
Here the test is on the **other** interval $p\le D\le1/2$.
Write $d(T)$ for the zero of U and $e(T)$ for the zero of H
in that interval. Theorem 1.1 proves

$$
p<d(T)<e(T)<1/2,\qquad d'(T)>0,\qquad e'(T)>0 .
$$

In particular **E[Lⱼ] < j at the moving minimum**.
Both locations start at p. As T tends to infinity the second
reaches the midpoint while the first tends to the unique solution
of $1-\xi-\pi\xi(1-\xi)\cot(\pi\xi)=p$ between p and 1/2.
For instance in SU(4) at T = 8 the locations are 0.346317
and 0.396291 to within 0.000001.

At any fixed interior D the corrected slope U has a unique
maximum in inverse time. It crosses zero later exactly when
$D<\xi$. Theorem 2.1 gives an interpolation between the two
motions. The zero of the weighted integral
$\int_0^T s^a H(s,D)\,ds$ moves strictly through $(p,e(T))$
as $a$ increases from −1 to infinity. At $a=0$ it gives d.
At $a=1$ and $a=2$ logarithms enter the rates of approach to
the midpoint.

## What the calculation proves

On the entire rectangle Theorem 1.2 gives $H_D<0$ and strict
increase of $\max(1,(T/(2n))^{9/4}) H(T,D)$ in T.
The latter starts at zero for $D=p$ and ends at zero for $D=1/2$.
It gives the sign of $H_T$ at every zero and hence strict motion
of e. Integrating gives d and the ordering. Root tracking is
unnecessary for this argument.

1. For $T\le0.9n$ the character proof bounds all remaining
   representations by a finite product over the possible column
   heights. After division by the leading term the bounds are
   largest at a single endpoint in each degree.
2. For $T\ge0.9n$ the script collects the lifts as exact
   polynomials in T and the free coordinate. Jacobi's determinant
   identity gives two recurrences. Every omitted term, including
   derivatives, is bounded by Cauchy estimates and a product of
   one-dimensional Gaussian tails.
3. On 225 rectangles in $(n/T,D)$ the tests reduce to Bernstein
   coefficients of the interpolants of two cubic expressions.
   The verifier requires each coefficient to exceed 700 times
   the sum of the lift and interpolation error bounds.
4. For $T\ge512n$ the shortest term is polynomial in $n/T$ after
   normalization. Each sign expression has a factor $n/T$.
   One remaining coefficient at the limiting corner is zero by
   the midpoint cancellation. All other coefficients stay strictly
   positive after subtracting a linear error allowance.

## Reproduce

Use Python 3.12 with python-flint 0.9.0 and mpmath 1.3.0.
From the repository root run

```text
python verify/check_su_motion.py
python verify/check_su_motion_plot.py
```

Expect 1,419,955 strict Bernstein tests over both regions.
Every sign comparison uses integers or real balls at 1152 bits in
the main check. The second script brackets 66 locations for
Figure 1 using separate evaluations at 270 bits, with lift tails.
Its lines give twice T followed by the two rounded locations
in millionths.

The verifier accepts a list of degrees for a partial run.
For an additional, slower check, pass `--direct` to compare every
required lift polynomial against independent expansion by column
subsets from [the earlier audit](../verify/audit_su_projections.py).
By default the comparison uses costs zero and one. The full comparison
matched all 4,206 nonzero rows across the nine degrees.

| Degree | Maximum cost | Nonzero cofactor rows |
| ---: | ---: | ---: |
| 4 | 12 | 112 |
| 5 | 13 | 191 |
| 6 | 15 | 276 |
| 7 | 16 | 331 |
| 8 | 18 | 422 |
| 9 | 20 | 525 |
| 10 | 22 | 638 |
| 11 | 24 | 763 |
| 12 | 27 | 948 |

This certificate is separate from the [Lean proof](../lean/README.md)
on the first segment through its projection. Neither the general degree extension of
the moving-point theorem nor a formal verification of these sign
certificates is claimed.

## Independent point checks

[Fourier check](../verify/check_su_motion_fourier.py) · [Extraction](../verify/edge_fourier.py)

The separate ball calculation checks 4,818 points in degrees
12, 13, 16, 18, 21, 24, 28 and 32, and 570 vertex evaluations
in degrees 2 through 16 on the listed grid. It evaluates the
full determinants at roots of unity, with Gaussian tail bounds
and exact division by the sum of winding aliases. See Section 8
of the [growing-degree paper](../paper/su-saddle.pdf) for the
bounds. These checks do not interpolate and do not extend
the finite-degree certificate.
