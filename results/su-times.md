# Motion on the central edges of SU(n) at all heat times

[Paper](../paper/su-times.pdf) · [LaTeX](../paper/su-times.tex) · [Verifier](../verify/check_su_times.py)

## Result

Let $m=n-1$, $p=j/m$ and $s=\pi^2/(mt)$. On the edge from
central vertex $j$ to $j+1$ write $d_j$ for the minimum point
of the heat kernel divided by the shortest Gaussian. Let
$e_j$ be the zero of the winding deficit $H_j=j-\mathbb E L_j$.
Both points are unique by [angular order](su-order.md).

For all sufficiently large degrees there is strict motion
**at every positive time** on every nonsymmetric inner edge.
On the left, $1\le j<m/2$, the result is

$$
 p<d_j<e_j<1/2,\qquad \partial_s d_j>0,\qquad \partial_s e_j>0.
$$

In physical heat time both move toward the perpendicular
projection. The right edges follow by inversion, and the midpoint
on a symmetric edge stays fixed. The threshold in degree is
independent of time and nonexplicit. The [finite motion proof](su-motion.md)
covers degrees 4 through 12. A possible finite set of degrees
above 12 remains open for the motion question. The separate
[sign at the projection](su-projections.md) holds in every degree.

## Quantitative results

Both endpoint theorems in the draft are uniform in **all**
$n\ge4$ and $1\le j<m/2$. Here the time variable is $s$.
At zero, with $a=\pi^2(1+1/n)$, put
$W=2\pi(n/m)\sin(2\pi p)e^{-a/s}$. Then

$$
 d_j-p\sim W/s,\quad e_j-p\sim aW/s^2,\quad
 \partial_s d_j\sim aW/s^3,\quad \partial_s e_j\sim a^2 W/s^4.
$$

At infinity the location and velocity of the mixed zero satisfy

$$
 \frac12-e_j=\frac{1-2p}{2s}\left(1+\frac{1/2+2/m}{s}
 +o(s^{-1})\right),\qquad
 \partial_s e_j=\frac{1-2p}{2s^2}\left(1+\frac{1+4/m}{s}
 +o(s^{-1})\right).
$$

Let $\xi$ denote the limiting minimum and $C$ the positive
coefficient in Theorem 1.3. The positive root of
$d_*^2+2Cd_*/s=\xi^2$ approximates $d_j$ with relative
error tending to zero. It does the same for the remaining
distance $\xi-d_j$ and the velocity. When $p$ tends to zero,
$\xi\sim\sqrt{3p}/\pi$ and $C\to1/4$. The quadratic captures
the change at $s\sqrt{p}$ of order one.

## A sharp time bound

For sufficiently large degrees, the mixed zero has already
passed the final position of the minimum at $s=2$. Indeed
$d_j(s)<\xi(p)<e_j(2)$ for every $s>0$. Let
$b_j^\infty=e_j^{-1}(\xi(p))$. Theorem 7.1 gives

$
2-b_j^\infty\sim\frac{\pi}{2\sqrt{3}}\sqrt{p}\qquad(p\to0).
$

Thus no constant smaller than 2 works for all the large degrees.
The script separately checks the comparison at $s=2$ on every
left inner edge in degrees 4 through 48. It finds the reverse
inequality on every left inner edge in degrees 4–11, on labels
1 and 2 in degree 12, and on label 1 in degrees 13–16.
There is no reversal among the tested labels in degrees 17–48.
The possible existence of further exceptions is open.

## Proof dependencies and points to check

1. [Critical motion](su-critical.md) supplies the compact
   interval theorem. That argument also uses the
   [first correction](su-bulk.md) and [small-label estimates](su-saddle.md).
   The two new endpoint estimates give a single threshold
   for the full time interval. Integrating the mixed derivative
   gives strict motion of the minimum from that of the mixed zero.
2. Section 3 compares the unmarked winding zeros with the
   [continuous row](winding-limit.md). The limiting first
   eigenvalue is $\pi^4$ in reciprocal scaled time. Check the
   loss in passing from the norm to one label, reconstruction
   with derivatives, calibration at zero turn, and the match to
   the first character. Uniform absolute errors alone would
   miss the exponentially small motion.
3. The gap force in Section 4 has nonpositive off-diagonal
   derivatives and zero column sums. Check the column signs
   after fixing the distinguished gap, the comparison on a
   half-line and the clipped products at the first and last
   gaps. Section 5 differentiates the estimate on two spatial
   scales to obtain the force to the next order.
4. Section 6 recovers the coefficients at the mixed zero.
   In the normalized sum the derivative from the next gap is
   $-64$. Check the sign after implicit differentiation and
   the handling of one step from the midpoint. For turns
   approaching zero, check the ratio normalization and the
   error from omitting the far boundary, especially when $s$
   grows arbitrarily fast.

5. At the transition in Section 7 the comparison
   $P(g,2D)<D^2(3-2D)<1-D-\pi D(1-D)\cot(\pi D)$ uses
   the half-integer law reweighted by $M^2-1/4$ at variance
   $1/4$. Check the inversion on the lower side of the
   critical window and the constant in the limiting time.

## Reproduction

Use Python 3.12 and the pinned verification dependencies.

```text
python -m pip install -r verify/requirements-winding.txt
python verify/check_su_times.py
```

The four table rows and the 529 transition signs use the determinant
code in [edge_fourier.py](../verify/edge_fourier.py) and the
heat derivatives in [check_su_bulk.py](../verify/check_su_bulk.py).
There are 272 cases with two root brackets and two velocities
each, comparing every left inner edge in degrees 4, 5, 7, 8,
12, 16, 24, 32 and 48 at $s=3/8,1/2,16,32$. The script checks
the integer rounding in both tables. In the first table the
velocity comparisons use the derivatives of the leading
location formulas. In the second table the mixed zero
comparisons test the second terms alone.

The four rows illustrate an analytic argument. The classification
in degrees 4–48 at the single time $s=2$ uses interval arithmetic. This research
draft uses AI-generated proofs, writing and checks. It awaits
independent review. The [Lean proof](../lean/README.md)
covers the separate finite first-edge result.
