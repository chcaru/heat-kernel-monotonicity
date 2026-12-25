# A covariance formula for heat on SU(n) and transport of winding laws

[Paper](../paper/winding-flow.pdf) · [LaTeX](../paper/winding-flow.tex) · [Verifier](../verify/check_winding_flow.py)

## Main identity

Use generator $\Delta$, the trace metric, Riemannian volume,
$T=\pi^2/t$, $d=n^2-1$ and $\kappa=nd/12$. For all $n\ge2$,
$T>0$ and $g\in\mathrm{SU}(n)$ put

$$
Q_g(T)=\log\big((4\pi t)^{d/2}K_t(g)\big)
        -\kappa t+\mathrm{dist}(1,g)^2/(4t).
$$

Theorem 1.1 gives

$$
Q_g''(T)=-4\mathcal N_g(T)<0,\qquad
Q_g'(T)=4\int_T^\infty\mathcal N_g(u)\,du>0.
$$

The positive quantity is the covariance of two increasing
weight sequences applied to the same conditioned Bernoulli
family. Before the cut, $Q_g$ tends to the log of the inverse
square root Jacobian. At a cut point with smallest and largest
turns of multiplicities $r,l$, respectively,
$4T^2\mathcal N_g(T)\to rl$. The [symmetric space classification](time-concavity.md)
strengthens this to $4T^2\mathcal N_g(T)>rl$ at every finite $T>0$.
The proof uses **both** endpoint scales in Theorems 1.4–1.5
of that paper. Restricting to equal scales loses a factor of two.

The two ingredients that fix the constant are the constant
Laurent coefficient of the bilinear KP equation in Lemma 3.1
and the cancellation over triples of labels in Lemma 4.1.
The [zero theorem and adjacent equations](su-projections.md)
are the determinant inputs.

## Transport and order

Theorem 1.2 gives opposite heat equations for the two weights.
A logistic matrix connects the equations on consecutive rows of
zeros. Its column differences form a strictly totally positive
Markov kernel. Theorem 1.3 gives a strict comparison of
[threshold laws](su-order.md) in convex order at two times.
A row of the time-dependent transition matrix mixes the earlier
labels to keep the means equal. The positive changes in the call
payoffs sum locally to the heat curvature, with the constants
in (2) and (15).

Theorem 8.1 expresses the individual changes in terms of the
threshold values, lower row and lower velocities alone. It
identifies a matrix monotone function of the tilt whose divided
differences have strictly positive minors of all orders.

For the central edges, $H_j=j-\mathbb E L_j$ satisfies
$\partial_T H_j=2\partial_D\mathcal N_g$. A spatial sign at
the zero is still needed to prove the remaining cases of
[all-time motion](su-times.md). The covariance alone gives
no such sign.

## Reproduction

Use Python 3.12 and python-flint 0.9.0 from the repository root.

```sh
python verify/check_winding_flow.py
```

The rational tests enumerate fixed-cardinality laws in sizes
2 through 9. They cover 240 entries of the transport equation,
240 conditioning identities, 204 call values, 36 variances,
1,296 divided differences and 204 closed equations.

At 548-bit working precision the second test brackets 396 zeros
in the original Gaussian Wronskians. It compares 396 interval
evaluations of the covariance against direct inverse-time
derivatives by [Fourier inversion](../verify/edge_fourier.py).
The parameters are $2\le n\le9$, $T\in\{3,7,16\}$,
$D\in\{0,1/4,1/2\}$ and $0\le j<n$. The intervals overlap
with relative discrepancy below $2^{-90}$ in every case.
The computations test the analytic proof at individual values.
This paper has no Lean verification or independent peer review.
