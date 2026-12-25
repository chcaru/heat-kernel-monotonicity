# Heat kernel concavity and Brownian bridge comparison on compact symmetric spaces

[Paper](../paper/time-concavity.pdf) · [LaTeX](../paper/time-concavity.tex) · [Verifier](../verify/check_time_concavity.py)

## Classification

Use Riemannian volume and generator $\Delta$. At a fixed point
$y$ a distance $r$ from the pole write, with $T=1/t$,

$$
Q_b(T,y)=\log((4\pi t)^{d/2}K_t(o,y))+r^2/(4t)-bt .
$$

Here $d$ is the dimension and $c=|\rho|^2$ uses the half sum
of positive restricted roots with multiplicities, normalized so
that the curvature frequencies are $|\alpha(X)|$.

Theorems 1.1 and 1.2 give the following equivalences among
connected compact symmetric spaces of positive dimension.

* The space is simply connected and every irreducible factor
  has longest restricted root multiplicity at least two.
* $Q_c$ is increasing in $T$ at every point.
* $Q_c$ is concave in $T$ at every point.
* After multiplication by the square root exponential
  Jacobian, the corrected density has its maximum at the pole.
* Every Brownian bridge from the pole can be coupled to the
  Euclidean bridge of matching dimension, time and endpoint
  distance with its entire distance process bounded above by
  the Euclidean one.
* The bridge satisfies the Euclidean second moment upper
  bound at every interior time.

For example, all simply connected compact Lie groups with
bi-invariant metric satisfy the conditions, even though the
[spatial monotonicity classification](../paper/classification.pdf) gives
different answers for different groups. The two-sphere fails
locally near a conjugate point. Real projective three-space
fails because two ordinary lifts compete at the cut.

## Stronger statements

In Theorem 1.3 the coupling works in the order defined by the
positive span of the simple roots. In SU(n) it gives **strict
majorization** of the shortest traceless logarithmic eigenangles
by the eigenvalues of a traceless Hermitian bridge to the
matching logarithm. All partial sums of the largest $k$ entries,
$1\le k<n$, satisfy the comparison simultaneously at every
interior time, almost surely. The proof matches the driving
noises in reverse time. In simple-root coordinates the resulting
linear equation preserves the positive cone. In Euclidean norm
its homogeneous part contracts.

For monotonicity in $T$ the optimal shift is
$h=\mathrm{Scal}/6$. The proof uses an identity between two
logarithmic time derivatives and a second moment gap. For the
joint Hessian and the cut-point result, Theorems 1.4 and 1.5
work for $b\ge c-\eta_*(c-h)$ where
$\eta_*\approx0.5465949596$. The sharpness assertion for
$\eta_*$ concerns the Euclidean potential kernels with **two
free endpoints**. It leaves the optimal shift for concavity
of the fixed-pole kernel open when $c>h$.

At a cut point of nullity $m$, subtracting
$(m/4)\log(T/(4\pi))$ from $Q_b$ still gives a strictly
increasing, strictly concave function of $T$. Its limiting
exponential is the volume of the family of shortest initial
velocities divided by the square root Jacobian with vanishing
factors omitted. On SU(n) this implies a strict lower bound
for the [winding covariance](winding-flow.md) at all times.

## Checks

Use Python 3.12 and python-flint 0.9.0.

```sh
python verify/check_time_concavity.py
```

The verifier brackets the unique minimizer in Proposition 3.1.
It checks 128 interior Hessians, 32 antipodal bounds, 72
positive and six negative second moment gaps by interval
arithmetic. It integrates two zonal kernels by trigonometric
polynomial multiplication for the bridge test. The integrated
mass is compared with a separate calculation of the endpoint
density. The errors include the omitted spherical harmonics.

The rational part checks 160 matrices on 40 root systems for
the two properties used in the coupling. Multiplicity choices
test the algebra and need not correspond to manifolds.
These computations test the formulas at finite sets of inputs.
The proofs are analytic and await independent review.
