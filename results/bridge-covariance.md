# Sharp covariance comparison for Dirichlet bridges and ground states

[Paper](../paper/bridge-covariance.pdf) · [Source](../paper/bridge-covariance.tex) · [Verification](../verify/check_bridge_covariance.py)

## A one-dimensional extremal process

Fix a duration T and the diameter D of an open convex domain. Use
generator Δ. Take any Brownian bridge between interior points,
condition it to stay in the domain and weight it by the exponential
of minus the time integral of a spatially convex potential.

For two 1-Lipschitz functions observed at any two times, the absolute
covariance is at most that of the coordinate of the bridge from zero
to zero in (−D/2,D/2) with zero potential. That one model attains
the bound simultaneously for all pairs. Thin products approximate
the bound in every fixed dimension.

This gives three sharp consequences.

* The operator norm of the mixed derivative of log Dirichlet heat
  in the two endpoints is bounded by the central interval value
  B_D(T) in equation (4). This is strictly less than 1/(2T).
* For the probability distribution given by the squared normalized
  ground state, every 1-Lipschitz observable has variance at most
  D²(1/12 − 1/(2π²)).
* For a 1-Lipschitz perturbation f of the potential, the negative
  second derivative of the first Dirichlet eigenvalue with respect
  to the coefficient of f is at most D⁴(15 − π²)/(24π⁴) at zero.

The paper bounds absolute covariances. The integrated bound uses
absolute time weights. It does not establish positive semidefinite
order of process covariance kernels for arbitrary signed weights.

## Proof audit

1. Theorem 2.1 converts a modulus of log concavity into a sharp
   covariance bound. Lemma 2.2 supplies the sign used when pairing
   the two tails of an asymmetric measure by **equal first
   moments**. Check both signs after integration by parts in (13).
   The reduction to a segment preserves the mean of the second
   observable.
2. Section 3 uses the [Andrews–Clutterbuck modulus method](https://arxiv.org/abs/1006.1686)
   and [Ni’s kernel comparison](https://arxiv.org/abs/1107.2351).
   The conditional mean on the interval is concave on the positive
   half by the sign of the second derivative of the bridge drift.
   Reflection coupling bounds changes in a conditional expectation.
3. Theorem 1.1 conditions at the earlier observation. For the endpoint
   version two free Gaussian segments give a covariance derivative.
   The killed segments at the same length change it by an exponentially
   small error on interior compact sets.
4. Section 5 takes the stationary limit, then evaluates the reduced
   resolvent on the interval to compute the response constant.

## Reproduce

From the repository root with Python and python-flint 0.9.0 run

```powershell
python verify/check_bridge_covariance.py
```

The program checks 864 static inequalities by rational integration,
280 two-time comparisons by interval spectral expansions, 15 central
mixed derivatives by both images and eigenfunctions, and two
stationary formulas by spectral sums with tails. The finite checks
are separate from the proof. The draft is AI-generated, has no
formal certificate and awaits independent review.
