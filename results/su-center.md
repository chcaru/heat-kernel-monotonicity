# The first central element in degrees four through 48

[Combined manuscript](../paper/su-n-heat-kernel.pdf) · [Proof map](su-uniform.md) · [Shared source](../paper/su-center-sections.tex)

In the normalization −tr(XY), generator Δ, put z₁ = exp(2πi/n) I,
T = π²/t and b = nt. Section numbers below refer to the combined paper.
The sign of G in Section 16 is **opposite** to that of ∂ₜ Kₜ(z₁).

[Corollary 2.3 of the positive fraction paper](su-linear.md)
gives another analytic proof of uniqueness on the initial time
interval 0 < b ≤ b₊ for n ≥ 8. It leaves later times to be checked.

| Degree | T ≤ n | Middle range in T | Later values of T |
| --- | --- | --- | --- |
| 4 | G < 0 | G < 0 on [n,11n] | G < 0 by Section 8 |
| 5–17 | G > 0 | On [n,11n] a single simple zero, from positive to negative | G < 0 by Section 8 |
| 18–48 | G > 0 | G > 0 on [n,9n/4] | Sections 8–9 give a single simple zero, from positive to negative |

In degree four the first central point is a strict spatial local
minimum at all positive times. The rise along a minimizing geodesic
in Appendix A takes place elsewhere. There is also an analytic
proof. The two lifts of −I under SU(4) → SO(6) are exchanged by
inversion, so their common heat density equals the downstairs density
there. Corollary 3.5 of the combined paper uses the positive definite
Hessian downstairs. Section 10 of the [short note](../paper/su-uniform.pdf)
instead differentiates the semigroup identity. The calculation
recorded here is an additional check in this degree.

For n ≥ 5 the change of spatial type at z₁ and the nearby critical manifolds follow from the time
derivative, cubic and quartic terms as in Section 15. The proof for
n ≥ 49 is in the [other part of the proof map](su-uniform.md).

## Reproduction

Use Python 3.12 and python-flint 0.9.0 from the repository root.

```
python verify/check_su_center.py
python verify/audit_su_center.py
```

Both commands accept an optional list of degrees, for example
`python verify/check_su_center.py 4 5 6`. Distinct degrees can run in
separate processes. The [proof program](../verify/check_su_center.py)
imports the polynomial sign check from [the edge proof](../verify/check_su_edge.py).
The first step checks all 45 long-time estimates at 192 bits.
The largest bound B/L is below 0.637. It then uses 320 + 12n bits
for n ≤ 17 or 192 + 4n bits otherwise, with another 4N₀ bits for
the change of polynomial basis and subdivision. The sign test
includes the infinite Gaussian tail, the interpolation error on
the entire panel and the radii of the coefficient enclosures.

## Brackets and spatial derivatives

Each row uses the whole T bracket of width 3 × 10⁻⁸ specified
by the integers in Section 16. G′ is strictly negative there.
The entries are enclosing balls for τₙ and the third and fourth
derivatives of the log kernel along the edge, in parameter D,
at D = 0. The spatial derivative bounds allow every T in the bracket.

| n | τₙ | Third derivative | Fourth derivative |
| ---: | ---: | ---: | ---: |
| 5 | 1.05490780 ± 1.73e-9 | -7.63 ± 2.13e-3 | 9.4 ± 0.0487 |
| 6 | 0.647672807 ± 8.69e-10 | -39.69 ± 1.67e-3 | 124.6 ± 0.0530 |
| 7 | 0.452385767 ± 7.80e-10 | -105.89 ± 4.48e-3 | 5.69e+2 ± 0.448 |
| 8 | 0.336927881 ± 3.74e-10 | -217.48 ± 5.25e-3 | 1.693e+3 ± 0.448 |
| 9 | 0.261624460 ± 2.67e-10 | -386.2 ± 0.0196 | 3.978e+3 ± 0.664 |
| 10 | 0.2094029508 ± 7.18e-11 | -623.9 ± 0.0467 | 8.045e+3 ± 0.830 |
| 11 | 0.1715680208 ± 8.89e-11 | -942.4 ± 0.0140 | 1.465e+4 ± 5.42 |
| 12 | 0.1432232289 ± 7.81e-11 | -1353.7 ± 0.0493 | 2.471e+4 ± 2.40 |
| 13 | 0.1214134731 ± 2.95e-11 | -1869.8 ± 0.0227 | 3.925e+4 ± 3.78 |
| 14 | 0.1042600422 ± 1.90e-11 | -2502.6 ± 0.0566 | 5.947e+4 ± 2.84 |
| 15 | 0.0905184148 ± 5.12e-11 | -3264.0 ± 0.0328 | 8.669e+4 ± 7.12 |
| 16 | 0.0793360015 ± 5.94e-11 | -4166.1 ± 0.0629 | 1.2240e+5 ± 9.28 |
| 17 | 0.07011204446 ± 8.68e-12 | -5220.8 ± 0.0731 | 1.6819e+5 ± 6.99 |

## Panel record

The run covered 159 closed panels, 8,911 interpolation node evaluations
including shared endpoints and 4,623 terminal intervals.
A tuple K/N₀/2ρ/leaves gives the image cutoff, interpolation degree,
twice the ellipse parameter and number of terminal intervals.
Each line starts with n and proceeds in order of increasing T.

For n ≤ 17 the starting cuts are n times 1, 2, 3, 5, 7, 9 and 11.
In each of degrees 5–17 remove the interior of the zero bracket and
use its two endpoints as additional cuts. The bracket itself uses
direct differentiation and interval evaluation. For n ≥ 18 the
cuts are n times 1, 3/2 and 9/4.

```
 4  3/24/6/5  2/16/7/1  2/16/11/5  2/16/15/8  2/16/24/8  2/24/13/8
 5  3/32/8/13  2/16/21/11  2/16/8/2  2/24/7/7  2/24/9/8  2/24/13/8  2/24/18/8
 6  3/24/7/5  2/24/11/15  2/24/11/6  2/24/8/7  2/24/11/8  2/24/17/8  2/32/13/8
 7  3/24/7/7  2/24/6/5  2/24/12/13  2/32/9/10  2/24/14/11  2/32/12/16  2/32/17/16
 8  3/32/5/8  2/24/6/4  2/24/15/18  2/32/9/6  2/32/9/16  2/32/14/16  2/32/24/16
 9  2/32/6/9  2/24/6/5  2/32/11/22  2/24/18/4  2/32/11/16  2/32/20/16  2/40/17/16
10  2/32/7/11  2/24/6/5  2/40/10/30  2/24/20/2  2/40/9/15  2/40/13/16  2/40/22/16
11  2/40/5/12  2/24/6/5  2/40/7/17  2/32/14/16  2/40/11/14  2/40/17/16  2/48/16/16
12  2/40/6/15  2/24/7/6  2/40/7/16  2/32/19/22  2/40/13/11  2/48/12/16  2/48/21/16
13  2/48/5/18  2/24/7/6  2/40/8/16  2/40/19/30  2/40/15/7  2/48/15/18  2/56/16/32
14  2/48/6/19  2/24/7/6  2/48/6/19  2/56/11/36  2/40/17/2  2/56/12/26  2/56/21/32
15  2/56/5/22  2/32/5/7  2/48/7/23  2/56/9/32  2/40/22/18  2/56/13/16  2/64/16/32
16  2/56/6/23  2/32/5/7  2/48/8/27  2/56/10/32  2/48/20/29  2/48/24/15  2/64/21/32
17  2/64/5/26  2/32/6/7  2/56/6/29  2/56/11/32  2/56/23/34  2/56/17/8  2/72/16/32
18  2/48/7/27  2/24/7/4
19  2/48/7/30  2/32/5/5
20  2/56/6/34  2/32/5/6
21  2/56/7/36  2/32/5/6
22  2/64/6/38  2/32/5/6
23  2/64/7/41  2/32/5/6
24  2/72/6/46  2/32/6/6
25  2/72/7/50  2/32/6/6
26  2/80/7/56  2/40/5/6
27  2/80/8/59  2/40/5/7
28  2/88/7/64  2/40/5/8
29  2/88/8/67  2/40/5/8
30  2/96/7/72  2/40/5/9
31  2/104/7/75  2/40/5/10
32  2/104/8/78  2/48/4/11
33  2/112/7/82  2/48/4/11
34  3/120/7/89  2/48/5/11
35  3/128/7/96  2/48/5/11
36  3/128/8/103  2/48/5/12
37  3/136/8/109  2/56/4/13
38  3/144/7/116  2/56/4/13
39  3/152/7/122  2/56/4/14
40  3/160/7/127  2/56/5/15
41  3/168/7/134  2/56/5/15
42  3/176/7/139  2/64/4/17
43  3/176/8/145  2/64/4/17
44  3/184/8/150  2/64/4/17
45  3/192/8/154  2/64/5/18
46  3/200/8/159  2/64/5/18
47  3/208/8/165  2/72/4/18
48  3/216/8/175  2/72/4/19
```

## Spectral cross-check

At T = n the [audit](../verify/audit_su_center.py) compares the
determinant derivative with a character sum through Casimir 10n.
It visits 48,038 highest weights across 45 degrees. The largest
relative discrepancy, including the ball radii in the comparison,
is below 1.54 × 10⁻¹², in degree 48.

For the tail, bound the heat trace at 7/n by a product of sums
along fundamental-weight rays. Dimensions are submultiplicative
and the Casimir is superadditive on dominant weights. On each
ray the ratio of consecutive terms decreases, so the ratio at
step 40 bounds the rest by a geometric sum. Multiply the trace
bound by 10n exp(−10(π²−7)), using monotonicity of
x exp(−(π²−7)x/n) for x ≥ 10n. Every discrepancy lies below
this tail bound. This second test checks the normalization, sign
and derivative formula at one time per degree. It shares the
determinant code with the proof and cannot verify the intervals
on its own.
