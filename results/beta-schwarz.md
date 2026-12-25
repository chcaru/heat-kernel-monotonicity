# Schwarzian signs and ratios of derivatives for tilted beta means

[Paper](../paper/beta-schwarz.pdf) · [Source](../paper/beta-schwarz.tex) · [Algebra](../verify/check_beta_schwarz.py) · [Plot and roots](../verify/check_beta_schwarz_plot.py) · [Limits](../verify/check_beta_limits.py)

These functions arise in the short-time limit of the real
thresholds of the [SU(n) edge law](su-order.md). The proof
here works directly from the scalar equation for all positive
real beta parameters.

For $a,b>0$, put $n=a+b$, $m=n-1$. For $V$ distributed as
$\mathrm{Beta}(a,b)$, let $M_a(s)=\mathbb E e^{-sV}$ and

$$
f_a(s)=-s(\log M_a)'(s),\qquad P_a(s)=f_a'(s).
$$

The subscript keeps $n$ fixed. Thus $f_a$ is $s$ times the tilted
mean. It is also an affine transformation of the contiguous
Kummer ratio in equation (3).

## The sign boundaries

Theorem 1.1 classifies the Schwarzian $f'''/f'-3(f''/f')^2/2$.

| Tilt | Parameter | Schwarzian in increasing tilt |
| --- | --- | --- |
| Positive | $b=1$ or $b\ge2$ | Strictly negative |
| Positive | $1<b<2$ | Negative then positive |
| Positive | $0<b<1$ | Negative with a double pole, then positive beyond a single zero |
| Negative | $a\ge1$ | Strictly negative |
| Negative | $0<a<1$ | Positive then negative |

At zero the Schwarzian is strictly negative. All sign changes
are simple. The integer parameters skip the interval $1<b<2$.

The derivative $P_a$ is a survival function exactly when $a,b\ge1$.
The corresponding distribution has mean $a-b$ and, except when
$a=b=1$, infinite variance. For $1\le a<c\le n-1$, the ratio
$P_c/P_a$ has exactly one critical point on the positive
half-line, a strict maximum. Its behavior on the negative half-line
depends on $a+c$.

| Condition | Negative crossings | Positive crossings | Negative critical points of ratio |
| --- | ---: | ---: | ---: |
| $a+c\le n-1$ | 1 | 0 | 1 minimum |
| $n-1<a+c<n+1$ | 1 | 1 | 1 minimum |
| $a+c\ge n+1$ | 0 | 1 | 0 |

Crossings compare $P_a$ with $P_c$. For integers the middle row
means $a+c=n$. At $n=4$ the two crossings for labels 1 and 3 are
at opposite tilts with magnitude between 9.695890 and 9.695891.
The corresponding extrema of the ratio are at different distances
from the origin. Corollary 6.1 also treats the derivative of
$\log P_a$ in $a$ at fixed $n$.

## Escape rates

For fixed $1\le A<C$ and $n=1+A+C-\epsilon$, as $\epsilon$
decreases to zero, the positive crossing for $(A,C)$ is at

$$
4AC/\epsilon+5/2-2(A+C)+O(\epsilon).
$$

The negative crossing for $(n-C,n-A)$ is its reflection, while
the minimum of that ratio is at distance
$6AC/\epsilon+3-3(A+C)+O(\epsilon)$ from zero. Its depth below
one is asymptotic to $(C-A)\epsilon^3/(108A^2C^2)$.

The Schwarzian zeros escape on a logarithmic scale.
Theorem 7.2 gives all constants. As $b=1-\epsilon$ approaches
one from below at fixed $a$, the positive pole and zero are
both at distances asymptotic to $\log(1/\epsilon)$.
The gap grows like $4\log\log(1/\epsilon)$.

## Proof and checks

Sections 2–3 start from the tilted integral. The key step is the
two-equation system (11) for the negative Schwarzian and an
auxiliary function. Check the quadratic identity at the boundary
and the direction of crossing on both sides of the pole.

Section 4 uses the Schwarzian sign until a separate inequality
takes over. Section 5 gives a different proof for the reflected
ratio. The difficult sign is Lemma 5.1. The two boundary tests
reduce to elementary arithmetic in Table 1. Section 7 keeps the
exponentially small terms at the two degenerate parameters
before taking a limit in the second shape.

Run with Python 3.12, SymPy 1.14.0 and python-flint 0.9.0.

```sh
python verify/check_beta_schwarz.py
python verify/check_beta_schwarz_plot.py
python verify/check_beta_limits.py
```

- The algebra script checks 39 identities and reconstructs the
  polynomial directly from the differential equations. It reads
  all 14 rows back from TeX and checks both substitutions.
  Of the 144 coefficients, 135 are positive and nine are zero.
- The plot script computes the first four tilted moments using
  Kummer functions in ball arithmetic. It checks 438 plot points
  and all 12 intervals of width one millionth in Table 3.
- The last script evaluates the moments and their shape
  derivatives by a separate Taylor sum with an exponential
  remainder bound. It checks 13,824 overlaps and 2,754 shape
  tests on a finite grid. It also checks 90 brackets for
  Table 2 and 30 for Proposition 7.1, using ball arithmetic
  and including parameter distances as small as exp(−480)
  in the logarithmic regime.

The finite tests are consistency checks. The zero counts and
asymptotic statements are proved analytically.
