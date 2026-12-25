# Third derivatives of bridge probabilities and a time inequality on compact symmetric spaces

[Paper](../paper/gap-derivatives.pdf) · [Source](../paper/gap-derivatives.tex) · [Verification program](../verify/check_gap_derivatives.py)

## The result on SU(n)

Put $U=\pi^2/t$ and use the [covariance of the winding statistics](winding-flow.md).
At fixed $g$ the function $4U^2\mathcal N_g(U)$ decreases strictly
in $U$. Off the cut its limit is zero. On the cut its limit is
the product of the two extreme multiplicities in a shortest
traceless list of turns. The earlier pointwise lower bound follows
from the new time comparison.

One can also **keep the winding means fixed** and move the endpoint.
The same strict decrease holds along this curve. In particular, on
the edge from the $j$-th to the $(j+1)$-st central vertex the point
where $\mathbb E L_j=j$ has that property at every time. Here the
limit is $j(n-1-j)$. Equation (33) bounds the speed of the point.
It leaves the direction of motion open in the remaining degrees
between [the finite proof](su-motion.md) and [the large degree result](su-times.md).

More generally let $j<k$ be the least and greatest indices of
the vertices of any face. Minimize $U\partial_U Q_c$ on the face.
At all times the unique minimizer belongs to the edge joining
those two vertices. Its image under the [map of winding means](heat-hessian.md)
is the point a fraction $j/(j+n-k)$ along that edge. Both the
minimum and the scaled covariance at the minimizer decrease
strictly to $j(n-k)$.

## The geometry

Write $f(t)=\log K_t(o,y)$, $c=|\rho|^2$ and $h=\mathrm{Scal}/6$.
For generator $\Delta$ the inequality

$$
             t^2 f'''(t)+4t f''(t)+2 f'(t)\le 2c
$$

holds at every point and every positive time exactly on simply
connected compact symmetric spaces whose longest restricted roots
have multiplicity at least two on each factor. The expression on the
left appears by differentiating the second derivative estimate
in [the heat and bridges paper](time-concavity.md) after multiplication
by the square of inverse time.

For heat averaged over isotropy orbits at arbitrary endpoints
Theorem 4.1 gives the same derivative bound, a sharp upper bound
and the exact short-time coefficient. The power counts the
vanishing affine roots with their half multiplicities. A shared
wall counts once. Opposite walls corresponding to the same
finite root count separately.

For these statements $c$ can be decreased to
$c-\sigma(c-h)$ with $\sigma=0.51883521977\ldots$.
This is the best constant for the indicated local third
derivative test. The question of optimality for heat is open
when $c>h$. Section 6 also gives a short proof for the optimal
shift $h$ of the ordinary scalar concavity theorem. That
argument at the cut can subtract a smaller power.

## Why the graph argument matters

For a Euclidean bridge in a simplex with nonobtuse dihedral
angles, use all the gaps at both ends as independent variables,
including changes in total size. The negative Hessian and the
third derivative of the log probability of staying in the
linearly changing simplex are completely positive. Each tensor
is a sum of powers of linear forms with nonnegative coefficients.
An interval rules out the corresponding alternating fourth
derivative test. A limit gives a result on the determinant
of the exponential kernel in ordinary successive differences.

The proof integrates out the interior of a finite network
simultaneously. Each size is the weighted average of its
neighbors. This cancels the extra terms in the equation for
changes of the gaps. The same argument works for a discrete
Gaussian free field with boundary heights and for suitable
inverse-square potentials.

## Audit and reproduction

Use Python with python-flint 0.9.0 from the repository root.

```powershell
python verify/check_gap_derivatives.py
```

The checks bracket the minimizer and value in (15), then test
81 interval Hessians, 324 slices of the third derivative, 500
sphere cases with times, 324 SU(n) orbit cases and 30 edge cases.
The program includes truncation bounds. It checks matrix
inequalities implied by complete positivity. The decomposition
of the tensors is proved analytically by cone preservation.

Check the degenerate convolution in Lemma 2.2, the angular
factor and normal determinant in Lemma 5.1, and the choice of
variables in the Hessian in Theorem 7.1. The winding application
uses the covariance identity in the winding paper and strict
positivity of the matrix in the heat Hessian paper.
This AI-generated research draft awaits independent review.
The Lean verification of the first-foot theorem is separate.
