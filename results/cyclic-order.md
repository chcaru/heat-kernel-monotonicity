# Cyclic variation and order-preserving couplings for circle heat zeros

[Manuscript](../paper/cyclic-order.pdf) · [Source](../paper/cyclic-order.tex) · [Graph checks](../verify/check_cyclic_order.py) · [Mode and determinant checks](../verify/check_cyclic_modes.py)

## What is sharp

On points of a circle of circumference $2a$, let $L$ be the graph
Laplacian with off-diagonal weights $k(d(i,j))$. Measure a list $v$
by half the sum $V(v)$ of absolute consecutive differences, including
the last to first. The best $c$ in
$V(\exp(-tL)v)\le \exp(-nct)V(v)$, uniformly over every finite
sample of distinct sites, is

$$
c=k(a)-2U(k)
$$

where $U$ is total upward variation on $(0,a]$. A rate of
$\inf k$ works exactly for nonincreasing kernels. Section 2 gives
the exact finite graph answer, also for directed weights. Sampling
only regular polygons can miss growth.

For decreasing weights an Euler step is an average of maps that
collapse arcs to members of those arcs. The bounded solution of a
second-order equation retains a decomposition by compositions of
these maps, even after transposition. Symmetry of the local
first-order generator is essential to the transpose argument.
The transfer itself can be nonsymmetric.

## Application to heat rows

Compare the probability vectors of adjacent zero spacings divided
by the period. For a fixed $b$, test the signed mass of the difference
on unions of at most $b$ arcs. One simultaneous coupling works for
every $b$, from single arcs to total variation.

* Theorem 6.1 gives an explicit comparison at all positive times.
* Theorem 7.1 compares the entire infinite rows. Corollary 7.2
  gives a strict velocity inequality at every positive time.
  Half the velocity increments form another probability vector.
* Theorem 9.1 gives sharp asymptotics of the **best** discrepancy
  ratio over all pairs of heat determinants. In reciprocal time
  compare $s$ to $s+t$, with $s$ large. The error is uniform over
  $t>0$, including arbitrarily short intervals. Every $b$ has the
  same expansion through order $q_s^{n-1}$, where
  $q_s=\exp(-\pi^2s)$. The limiting term is the total variation
  distance between opposite rows of a fixed convolution. The first
  correction is positive and has order $q_s^2$ for fixed $t$.
* At order $q_s^{n-1}$ the transfer depends on the first character
  of the terminal turns. Its contribution to the optimal comparison
  vanishes when $n$ is two modulo four and is strictly positive
  otherwise. The proof of strictness uses a lognormal moment
  identity in Lemma 9.3. The contribution refers to the difference
  from the explicit regular-grid matrix in (15).

The global bound in Theorem 6.1 need not be optimal. For the sharp
expansion the relevant comparisons are actual pairs of heat rows.
Section 9 uses the uniform expansion and local recovery from
[the zero classification](../paper/zero-contraction.pdf), Sections
7 and 8. The leading convolution there has rates
$\pi^2 k(n-k)$ on the Fourier modes.

## Reproduction

From the repository root with Python 3.12, python-flint 0.9.0,
NumPy 2.4.4, SciPy 1.17.1 and mpmath 1.3.0 run

```text
python verify/check_cyclic_order.py
python verify/check_cyclic_modes.py
```

1. The first script checks 10,287 weighted graphs, including 816
   negative exponents. Its eleven-site example has exponent
   $-5981/5000$. It verifies 40 rational mixture certificates in
   a discrete second-order model. Twelve of the twenty prefix
   products are nonsymmetric.
2. The second script checks 5,130,128 indicator inequalities in
   degrees 4 through 10 by integer arithmetic. It uses rational
   polynomial coefficients to check 170,632 terms in the scalar
   equations and 3,157 mode identities through degree 80.
3. The numerical part checks the parity formula in 305 cases. It
   differentiates the original, untransformed Gaussian determinant
   by cofactors for twenty further comparisons. The matrix
   $J_{s+t}J_s^{-1}$ from these derivatives agrees with (20)
   to within 2.5 percent of the size of its first spectrum-dependent
   term in maximum entry norm in these tests. The numerical checks
   are diagnostics and supply no proof of the error bound.

The [Lean statement](../lean/GapStatement.lean) covers strict growth
and pointwise velocity order for an ordered trajectory under explicit
period, force and limit hypotheses. The [proof](../lean/FirstFoot/VelocityStrict.lean)
uses one periodic image and bounds the tails by a summable stiffness.
It avoids differentiating an infinite force sum. The [verification
guide](../lean/README.md) explains the audit. The graph results,
determinant identification and asymptotic expansion are analytic.

To build the paper run `pdflatex -no-shell-escape cyclic-order.tex`
three times in the paper directory.
