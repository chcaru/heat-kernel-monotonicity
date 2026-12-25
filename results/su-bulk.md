# The first correction to heat on the central edges of SU(n)

[Paper](../paper/su-bulk.pdf) · [LaTeX](../paper/su-bulk.tex) · [Interval checks](../verify/check_su_bulk.py)

Let $m=n-1$, $p=j/m$ and $s=\pi^2/(mt)$. On the central edge
from $j$ to $j+1$, the minimum $d_m$ of the Gaussian-corrected
profile and the zero $e_m$ of the winding deficit $j-\mathbb E L_j$
are unique by [the order theorem](su-order.md).

For $0<j<m/2$ both points move toward the projection $p$ as
heat time increases. The new proof covers **every such edge in
large degree** for $s$ in any compact subset of $(0,\infty)$
avoiding $2$. Above $2$ this uses the [small-label result](su-saddle.md)
near the end of the range. The new argument by itself applies
on regular compact sets, including $s=2$ away from the endpoints
in $p$. Inversion gives the opposite edges.

The theorem allows $p$ a single mesh step from the midpoint.
There is no explicit degree threshold. The subsequent
[critical analysis](su-critical.md) treats the joint limit
$(p,s)\to(0,2)$ and completes the compact scaled time intervals.
Uniformity at both ends of the time axis is a separate issue. The [earlier finite theorem](su-motion.md)
covers every time for degrees four through twelve.

## Computing the limiting curves

Use the half-integer distribution and notation of
[the winding paper](winding-limit.md). The weights for $M$ are
proportional to $\exp(-gM^2/2+yM)$. For given $g,v$ choose the
tilt $y$ so that $2\mathbb E M=v$. Put

$$
P(g,v)=\frac{\operatorname{Cov}(M,M^2)}{2\operatorname{Var} M},
\qquad S(g,v)=\frac1{2\operatorname{Var} M}.
$$

Solve $P(g,v)=p$, $S(g,v)=s$. Then the limiting zero
is $e=v/2$ and the limiting minimum $d$ is the unique root in $D$ of

$$
\int_0^s P(g(p,u),v(p,u)-2D)\,du=0.
$$

On the regular left half both locations $x=d,e$ obey the same
first correction, uniformly up to either regular symmetry point,

$$
x_m=x-\frac{S(g,v-2x)}{m}\partial_s x
+ O\!\left(m^{-1-\eta}p(1-2p)\right),
\qquad 0<\eta<1/6.
$$

In particular the finite location is slightly behind the
limiting one in scaled inverse time. Its velocity in that time
is positive. The factor multiplying the error keeps the comparison
strict even where the leading correction is of order $1/m^2$.

## Independent review

1. Lemma 3.1 controls discrete derivatives. Check the lower
   gap bound before using the equations for high differences,
   the product estimate in (22), and the interpolation of
   individual zero errors.
2. Lemma 4.1 uses a fixed mean at each zero of a lower determinant.
   Check the normalization of the random exponent and why the
   iterative approximation permits differentiation in $D$.
3. Section 5 obtains the first correction from one coefficient
   ratio. Check the shifted half-integer in (34), the constant
   term of the elliptic equation and the vanishing of the
   integration constant in (36).
4. Compare the two symmetric mesh sites in Section 6. Absolute
   errors alone would be insufficient nearest the middle edge.
5. Proposition 7.1 uses [the spectral transform](theta-string.md).
   It leads to convergence in absolute integral over **all**
   positive times for the mixed derivative and its angular
   derivative at interior parameters. The motion theorem does
   not require this spectral input.

## Reproduction

Run `python verify/check_su_bulk.py` with Python 3.12,
python-flint 0.9.0 and SymPy. This checks the two symbolic
cancellations, two spectral integrals to absolute error below
$10^{-23}$, the table, and both locations with their velocity
signs in 690 cases. The grid includes degrees 8, 9, 16, 17, 24,
32, 33, 48 and 64 at six times each, including the transition.
The proof does not extrapolate from these checks.

This research draft uses AI-generated arguments, writing and
computations. It awaits independent review. The
[Lean project](../lean/README.md) concerns the finite first edge
comparison and its sharp bounds.
