# Critical motion on the central edges of SU(n) and Painlevé II

[Paper](../paper/su-critical.pdf) · [LaTeX](../paper/su-critical.tex) · [Verifier](../verify/check_su_critical.py)

## Result

For $m=n-1$, $s=\pi^2/(mt)$ and $p=j/m$, let $d_j$ minimize
the heat profile corrected by the shortest Gaussian. Let $e_j$
be the zero of the winding deficit $H_j=j-\mathbb E L_j$.
Existence and uniqueness follow from [angular order](su-order.md).
On every fixed compact interval of positive $s$, in sufficiently
large degree, **every** $1\le j<m/2$ satisfies

$$
p<d_j<e_j<1/2,\qquad \partial_s d_j>0,\qquad \partial_s e_j>0.
$$

The opposite edges follow by inversion. In physical heat time
both points move strictly toward the projection. The symmetric
edge stays fixed. The degree threshold depends on the interval
and is not explicit.

The [all-time paper](su-times.md) adds both endpoints and
obtains a threshold independent of scaled time.

The missing case in the previous arguments was the joint limit
$p\to0,\ s\to2$. Here the two locations have different scales.
Put $\tau=m^{2/3}(s-2)$ and let $V_i(\tau)$ be the positive
generalized Hastings–McLeod solution of

$$
V_i''=2V_i^3-\tau V_i-i-1/2 .
$$

Equivalently use argument $-\tau$ and parameter $i+1/2$ in
[Buckingham and Liechty, equations (1.16)–(1.18)](https://arxiv.org/pdf/1709.07141#page=5).
Let $E_j=(V_{j-1}+V_j)/4$. The draft proves the following
relative equivalents in the joint limit for all $1\le j=o(m)$.

$$
e_j\sim m^{-1/3} E_j(\tau),\quad
\partial_s e_j\sim m^{1/3} E_j'(\tau),\qquad
d_j\sim 12p/\pi^2,\quad \partial_s d_j\sim 6p/\pi^2.
$$

At the first edge and $s=2$ the limiting coefficient
$m^{1/3}e_1$ is approximately $0.38694621$. Extrapolating the
cubic formula for growing labels to this fixed label would give
$2^{-4/3}\approx0.39685$. Formula (35) compares the two
descriptions as $|\tau|+j^{2/3}$ grows, including their
derivatives.

## How to review the argument

1. The [unmarked winding paper](winding-limit.md) supplies the
   energy and the cubic scaling of the continuum parameters.
   Check the powers of $m$ in (12) and the exceptional gap
   at label zero.
2. Lemma 3.1 uses a fixed mean at each zero of the lower
   determinant to solve for nearby coefficient ratios. Check
   the weights in (23), both surviving terms in (25), and
   the time derivative bound on the remainder.
3. In Proposition 4.1 the order of the velocities gives
   positivity. The finite energy condition eliminates a possible
   translation of the time argument. Check (28)–(29) and
   how the equation for label zero follows from the next one.
4. In Section 5.2 the leading velocities coincide on the
   upper side. Check the two weighted maxima for the differences
   in place of subtracting approximate velocities. Section 6
   then matches the formulas using relative errors.
5. The minimum uses the integral in
   [the first correction paper](su-bulk.md). That paper and
   [the small-label expansion](su-saddle.md) are also needed
   for the conclusion away from the critical corner. This is
   a growing-degree result. The [finite motion proof](su-motion.md)
   treats all positive times in degrees 4 through 12.

## Checks

Use Python 3.12 and `verify/requirements-winding.txt`.

```text
python -m pip install -r verify/requirements-winding.txt
python verify/check_su_critical.py
```

The solver proposes values and slopes. Interval arithmetic
bounds the residual of four piecewise polynomials on 2,048
intervals. Comparison in the differential equation controls
the solution errors independently of the solver's tolerance.
The script checks the 150 curve coordinates and 18 observations
in Figure 1. It encloses both roots and both velocities in 18
cases using degrees 28 and 65, labels 1 through 3 and three
values of $\tau$. These checks illustrate the analytic proof.

This research draft uses AI-generated arguments, writing and
checks. It has no independent peer review or Lean formalization.
The [Lean project](../lean/README.md) covers the separate
finite first-edge inequality and sharp bounds.
