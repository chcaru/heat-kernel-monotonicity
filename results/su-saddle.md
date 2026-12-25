# A moving angle and large winding numbers on SU(n)

[Paper](../paper/su-saddle.pdf) · [Source](../paper/su-saddle.tex) · [Checks](../verify/check_su_saddle.py)

For $m=n-1$, $T=\pi^2/t$ and $p=j/m$, take the edge from
central vertex $j$ to vertex $j+1$ with moving turn $D$.
Remove the shortest Gaussian by putting
$\widetilde F_j=e^{Tm(D-p)^2/n}F_j$.
Let $d_j$ minimize this corrected heat. Let $e_j$ be the zero of
$H_j=-\partial_T\partial_D\log\widetilde F_j/2=j-\mathbb E L_j$.
The [global order paper](su-order.md) proves uniqueness at all times.

## A growing range of edges

Fix any $\epsilon>0$. For all sufficiently large degrees, for
$1\le j\le p_0(n-1)$ with $p_0>0$ sufficiently small, and for
**every** $c=2T/(n-1)\ge4+\epsilon$,

$$
p<d_j<e_j<1/2,\qquad d_j'(T)>0,\quad e_j'(T)>0.
$$

Also $(T\partial_T+2)H_j>0$ on the entire left half of the edge.
In physical time both locations move toward the projection.
All constants can depend on $\epsilon$. The proof gives existence
of $p_0$ and a degree threshold. It does not give numerical
values for them. The earlier [finite-degree theorem](su-motion.md)
covers **all** times for degrees 4 through 12. The [first
correction paper](su-bulk.md) covers interior fractions at
the transition and, together with this theorem, all edges
on compact scaled time ranges avoiding the transition. The [critical analysis](su-critical.md)
includes the transition on compact intervals of scaled time.

Set $r=(1-\sqrt{1-4/c})/2$, $\delta=1-2r$,
$a=\delta/(1-r)^2$ and $b=(1-r)((1-r)^3+r^3)/\delta^2$.
Uniformly down to arbitrarily small heat time,

$$
 e_j=\delta/2+2rbp-\frac{4r^2}{am}+O(rp^2),\qquad
 e_{j+1}-e_j=\frac{2rb}{m}(1+O(p)).
$$

The spacing estimate uses a uniform analytic interpolation plus
a fluctuation correction common to the neighboring indices.
Subtracting the individual estimates would give too large an error.
For $p\to0$ at fixed $c$, the minimum is asymptotic to
$3cp/\pi^2$. When $r=o(\sqrt p)$ it is asymptotic to
$\sqrt{3p}/\pi$. Equation (4) covers the transition.

## Why the contour matters

1. The integer lift expansion gives the Cauchy determinant in
   Lemma 3.1. At coincident turns compare [Ochiai, (14)–(15)](https://arxiv.org/pdf/hep-th/9512009#page=7).
   One rational factor retains the moving angle at collisions.
2. Lemma 4.1 chooses an analytic contour so that the exponent
   including the average interaction is quadratic. The remaining
   interaction is a quadratic form in centered traces of a
   Gaussian Hermitian matrix. For a related real change of
   variables see [Shcherbina](https://arxiv.org/abs/1310.7835).
3. Section 5 bounds those traces and isolates the variance term.
   Section 6 controls all other shifts and the nonlocal contour
   pieces **relative to the rare coefficient**. The derivative
   estimates keep the scale $r+D$ near the corner.
4. Theorem 7.1 locates log zeros to additive error tending to
   zero via consecutive winding ratios. Under a tilt at one such
   ratio the centered winding has weights proportional to
   $\exp(uk)q^{k(k-1)/2}$ up to vanishing total variation error.
   For $j=o(m)$ it approaches a two-site law. For fixed small
   positive $j/m$ in the limit and fixed scaled time it is a
   discrete Gaussian. Compare the fixed-index Hermite regime of
   [Buckingham and Liechty, Theorem 1.2](https://arxiv.org/pdf/1707.07211#page=6).
   The winding distribution and the derivative law $L_j$ are distinct.

## Reproduction

Use Python 3.12, python-flint 0.9.0 and SymPy 1.14.0.

```sh
python verify/check_su_saddle.py
python verify/check_su_motion_fourier.py
```

The first check verifies 11 symbolic identities, then uses the
[Fourier code](../verify/edge_fourier.py) on the full Gaussian
determinant. The ball calculation brackets 60 mixed zeros in
degrees 12, 20, 32, 48 and 64, checks 420 points in the time
inequality and compares 120 log winding ratios with the leading
term. It takes several minutes. Newton iteration only proposes
brackets. The second check covers 4,818 independent grid points
and 570 vertex evaluations for the [earlier motion paper](su-motion.md).
The scripts check selected finite data. The growing-degree
theorems use no numerical inputs.

## The full transition at coincident endpoints

The [winding transition paper](winding-limit.md) gives the full drift
profile and the integer-scale phase on regular compact sets when
all endpoints coincide. The moving-angle expansion here also handles
nonzero displacement and controls time derivatives near the end of a
period. The two papers address different ranges of the parameters.
