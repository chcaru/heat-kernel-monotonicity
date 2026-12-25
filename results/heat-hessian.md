# Strict monotonicity of the matrix Harnack expression on compact symmetric spaces

[Paper](../paper/heat-hessian.pdf) · [LaTeX](../paper/heat-hessian.tex) · [Verifier](../verify/check_heat_hessian.py)

## The geometric classification

Use generator $\Delta$. For heat from a point the following condition is exact.

$$
\partial_t\left(\operatorname{Hess}_M\log K_t(o,\cdot)
                     +\frac{g}{2t}\right)\prec0
\qquad\text{at every point and every }t>0.
$$

It holds exactly on simply connected compact symmetric spaces
with longest restricted root multiplicity at least two on each
irreducible factor. The weak time derivative inequality just
at regular points for all sufficiently small times already
forces the condition. The proof of necessity only needs rays
before the cut.

In the positive cases the strict estimate holds for heat from
a point or from one isotropy orbit. It holds for both the
Riemannian Hessian and the Euclidean Hessian in exponential
coordinates on the entire tangent space. Integrating to
infinite heat time recovers the strict matrix Harnack bound
for these solutions.

## What this gives on SU(n)

Use trace metric, angles in turns and $U=\pi^2/t$.
Subtract the mean of the entries of $x$ before exponentiating
to get a diagonal special unitary matrix. Write $F_U(x)$
for heat from the identity there. For every nonconstant $z$,

$$
\partial_U\nabla_x^2\log F_U(x)[z,z]>-2|z-\bar z\mathbf 1|^2.
$$

This resolves the question about all torus directions left
by the [winding order paper](su-order.md). The vector of $n$
winding means, with each coordinate used in turn as the moving
one, is the gradient of a strongly convex function on the
trace-zero space. It maps every affine Weyl alcove and each
of its faces diffeomorphically onto itself. This gives a
second proof of uniqueness of the point where the winding
mean reaches $j$ on an inner central edge. Its location
relative to the projection still uses the
[comparison at every foot](su-projections.md).

## How the argument works

- Sections 2–3 turn a step of the radial bridge into a Gaussian
  convolution on a simplex. A synchronous coupling preserves
  the order of the scaled gaps. Its infinitesimal version
  gives the signs of transition rates in a system of matrix
  equations for third derivatives.
- Section 4 varies the initial and final scales independently.
  The two resulting Hessian inequalities are (23) and (24).
  The second also gives a common proof in Section 8 of the
  [sharp shift for scalar time concavity](time-concavity.md).
- Section 5 deals with strictness. Near several walls at once,
  a weighted sum of the vertex inequalities and the integral
  along each wall normal control all singular terms. Then a
  Gaussian lower barrier gives positive definiteness at
  regular and singular points.
- Section 7 orders every consecutive eigenangle gap of the
  group bridge by the corresponding gap of a matched
  Euclidean Hermitian bridge. It also compares all affine
  gaps between different durations in a changed clock.
- Section 10 gives an order of covariance matrices for tilted
  orbital measures. In the unitary case the tilt is the
  Harish-Chandra–Itzykson–Zuber density.

## Reproduction

Use Python 3.12 and python-flint 0.9.0, with the
[sphere and root utilities](../verify/check_time_concavity.py)
in the same directory as the verifier.

```sh
python verify/check_heat_hessian.py
```

The program checks 2,744 off-diagonal signs and 478 potential
matrices on 40 root systems. It tests 140 spherical Hessians
and a failure on the two-sphere. Independent character sums
with tail bounds check 144 heat Hessians on SU(3) through SU(5),
528 matrices for a moving source and 176 for a scaled endpoint.
The unitary orbital integral supplies another 168 matrices
in sizes 2–8. All positive definiteness checks use real ball
elimination.

The computations check specific inputs. The proofs are
analytic and await independent review. The
[Lean development](../lean/README.md) verifies the first
central edge by a separate argument.
