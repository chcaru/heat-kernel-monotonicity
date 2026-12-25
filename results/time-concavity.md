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

For both monotonicity and concavity in $T$ the optimal shift
at a fixed pole is $h=\mathrm{Scal}/6$. This covers **every
endpoint**, including the cut locus. The two proofs use
different information.

- For monotonicity an identity connects two logarithmic time
  derivatives to a second moment gap.
- For concavity in type A, Proposition 7.1 uses the energy of
  a path starting at zero after a change of clock. It gives a
  quantitative curvature bound involving a weighted second
  moment. A telescoping product in the spherical expansion
  covers the overlapping time range, uniformly in rank.
- In rank one and types $C,BC$ under the geometric hypothesis,
  Section 8 proves a lattice inequality for the radial paths.
  Theorem 1.6 orders each coordinate at all times simultaneously
  as the inverse duration and terminal coordinates increase.
  The clock is $u=1/T-1/(T+s)$ and the scale factor on the
  radial position is $T+s$. This includes the ordered principal
  angles on quaternionic Grassmannians. The comparison also
  proves the sharp time curvature sign in these cases.
- For group factors $c=h$, so the joint Hessian result
  already gives the optimal shift.

For the joint Hessian and removal of the full leading cut-locus
power, Theorems 1.4 and 1.5 work for $b\ge c-\eta_*(c-h)$ where
$\eta_*\approx0.5465949596$. The sharpness assertion for
$\eta_*$ concerns the Euclidean potential kernels with **two
free endpoints**. This is a stronger property than concavity
in $T$ at a fixed point.

In this range of shifts, let $m$ be the nullity of the
exponential at a shortest vector, $p=m/2$ and

$
R_b(T,y)=Q_b(T,y)-p\log(T/(4\pi)).
$

Then $R_b'>0$ and $R_b''\le -(R_b')^2/(p+2TR_b')<0$.
The limiting exponential of $R_b$ is the volume of the family
of shortest initial velocities divided by the square root
Jacobian with vanishing factors omitted. This gives a strict
all-time upper bound with the sharp leading coefficient.
For SU(n) it implies the strict lower bound for the
[winding covariance](winding-flow.md) at all times.

**Revision history.** The proof in fbfbabb and ccf5658 used
a single scale and subtracted only half the logarithmic term.
Revision afd5dde corrected the limit and withdrew the full
bound. The new proof uses two independent endpoint scales
$u,v$. At fixed $y$ it gives joint concavity of
$Q_b(uv,y)-p\log v$. Taking $u=1$ proves the full assertion
in inverse time. Taking $u=v$ gives only the earlier half-power
correction as a concave function of the square root of inverse
time. From inverse time 32 to 128 at the antipode of the unit
3-sphere, the increments are 1.39106 for $Q_c$, 0.69792 for
the half-power correction and 0.00477 for $R_c$.

The [matrix time derivative paper](heat-hessian.md) gives a
common proof of sharp scalar concavity across the root systems
and a second coupling that compares each simple-root gap.

## Checks

Use Python 3.12 and python-flint 0.9.0.

```sh
python verify/check_time_concavity.py
python verify/check_changed_clock.py
```

The verifier brackets the unique minimizer in Proposition 3.1.
It checks 128 interior Hessians with independent scales, 32 antipodal
bounds and determinant inequalities, 72
positive and six negative second moment gaps by interval
arithmetic. It integrates two zonal kernels by trigonometric
polynomial multiplication for the bridge test. The integrated
mass is compared with a separate calculation of the endpoint
density. The errors include the omitted spherical harmonics.

The rational part checks 160 matrices on 40 root systems for
the two properties used in the coupling. Multiplicity choices
test the algebra and need not correspond to manifolds.
It also compares the type-A formulas with the ordinary Weyl
dimensions and Casimir eigenvalues on 84 AII and 16 EIV modes.
All 160 spherical points pass the sharp curvature test. For
135 points the check substitutes the larger Euclidean moment
in Proposition 7.1. This strengthening is numerical only.

The [rank-two verifier](../verify/check_changed_clock.py)
constructs spherical polynomials for quaternionic two-planes
directly from the radial generator. It checks 840 norms by
exact integration, 72 curvature signs and 360 comparisons
of the inverse-time derivative at ordered positions, with
spectral tails included.

These computations test the formulas at finite sets of inputs.
The proofs are analytic and await independent review.
