# Total positivity of the edge law and a Hessian inequality on SU(n)

[Paper](../paper/su-order.pdf) · [Source](../paper/su-order.tex) · [Exact checks](../verify/check_su_order.py)

Fix any $n\ge2$, $m=n-1$, $T=\pi^2/t>0$, and $m$ turns $y$.
Append a final turn $-D$, remove the mean, exponentiate in turns
and multiply by the central element of index $j$. Let $F_j(D)$
be the heat from the identity there, with metric $-\operatorname{tr}(UV)$
and generator $\Delta$. For every real $D$, including collisions,

$$
\partial_T\partial_D^2\log F_j(D)>-2m/n.
$$

The constant is sharp in each degree. This is the commuting
direction obtained by moving a single angle and recentering.
It covers every base point of SU(n) by conjugation. The
[matrix time derivative paper](heat-hessian.md) proves the
sharp comparison in all directions and shows that the vector
of winding means is a gradient diffeomorphism.

## The probability statement

Put $S=\sum y_l$ and $A_k=e^{-T(k+D-S)^2/n}F_k$.
At the positive tilts $b_i$ from the zeros of the size $m$
series, write $v_i$ for $D$ plus the mean of $k$ under weights
$A_k b_i^k$. This quantity is independent of $D$. Put

$$
\tau_{ji}(D)=\sum_{k>j}(k+D-v_i)(A_k/A_j)b_i^{k-j}.
$$

For $L_j$ with cumulative probabilities $r_{ji}=-\tau_{ji}'$
we obtain

$$
\mathbb E L_j=\frac{m(j+D)+S}{n}
   +\frac12\partial_T\partial_D\log F_j,\qquad
\partial_D\mathbb E L_j=\sum_i\tau_{ji}''>0 .
$$

Theorem 2.1 gives strict total positivity of **both** the densities
$g_{ji}=\tau_{ji}''$ and the masses $r_{ji}-r_{j,i-1}$, with
turns and labels increasing. Every ordered square minor is positive,
including repeated turns using consecutive derivative rows starting
at order zero. In particular every cumulative probability has
strictly negative derivative. One may sample the law by taking the
first threshold above $j+D$ from ordered real thresholds $W_i$
with densities $g_{0i}$ and means $v_i$.

Equation (25) inserts the second derivatives of all the ratios
$A_l/A_j$ on either side of the density columns. Equation (26)
gives strictly negative Schwarzian derivative for each ratio of
two different winding coefficients.

## Consequences on the central edges

For $y=0$ and $1\le j<m$, **there is exactly one point on the
whole edge where the mean equals j**. The corrected heat
$e^{Tm(D-j/m)^2/n}F_j(D)$ has exactly one critical point on the edge,
a strict minimum. Generally the two points differ. Both are real analytic in inverse time. The independent
[projection theorem](su-projections.md) puts both strictly to
the right of $j/m$ on each left edge, with the opposite statement
on the right. Combining the results recovers the strict inequality
$\mathbb E L_1<1$ through the first projection for all $n\ge4$.

The [moving points paper](su-motion.md) also orders the two
locations and proves strict motion in time in degrees 4 through 12.
The [Lean proof](../lean/README.md) of the first segment uses a
different argument. The total positivity theorem here is analytic.

## Proof map and exact checks

1. Section 2 uses the [Gaussian zero theorem](../paper/su-projections.pdf)
   and the neighboring Wronskians to express the time derivative
   by the pinned tails. The term $S/n$ matters for nonzero fixed turns.
2. In Section 3 two extra source slots give two columns per cell
   in a basis for the null space on each finite interval.
   Both the unsigned cofactors and the evaluated, sign-corrected
   columns are totally nonnegative. Complementary minors factor
   the two adjacent determinants through a period-two matrix.
3. Section 4 uses [Lam and Pylyavskyy, Theorem 5.5](https://arxiv.org/pdf/0812.0840#page=21).
   The factors belonging to any selected roots can be put last.
   The simultaneous quotient columns use a single consecutive
   block. Removing the largest root determines the orientation
   by induction.
4. The binomial walk in Section 5 converges to the Gaussian.
   Translation of the sources gives the linear column and the
   pinned quotients at confluence. In Section 6 a Wronskian
   zero would force dependence against arbitrarily distant
   Gaussian columns. Their derivatives span by Vandermonde.
   Integrating density minors over ordered intervals gives
   the mass minors.

With Python 3.12 and python-flint 0.9.0, run

```sh
python verify/check_su_order.py
```

Twelve examples for n = 2 through 7 and bandwidths L = 2, 4
give 33,600 exact solid-minor checks and 9,858 polynomial
comparisons at integer nodes. The number of nodes exceeds the
degree in each identity. The factor check uses exact rational
arithmetic for all 1,013 nonempty subsets of the roots in examples
with one through nine factors. It checks the change of order,
the quotient identities, simultaneous support and the strict
sign of the coefficient determinant for decreasing roots.
These finite checks are independent of the analytic proof.
