# Special unitary groups from degree 5 through 48

The computer-assisted part of [Theorem 1.1](../paper/su-n-heat-kernel.pdf) uses
[check_su_edge.py](../verify/check_su_edge.py). The short-time and
large-degree estimates are proved in the [paper](../paper/su-n-heat-kernel.tex).
For the late-time test, (25) is below 9/10 for every degree listed.
In Appendix B, T = π²/t and m = n−1. The boundaries are n, 2m, 3m, 4m, 6m,
followed in the first six rows by 10m, 16m, 24m.

Each entry lists K, N, 2ρ and the number of terminal intervals in that order.
A degree-N interpolant uses N+1 node values. Every terminal interval passed
the strict polynomial comparison including image, arithmetic and interpolation
errors. There were 194 interpolants, 15,714 node values and 6,995 terminal
intervals. For example, the ellipse used to bound complex time in the first
interval of the final row has ρ = 3. For semiaxes a and b and center c
the bound uses 1 + b²/(c²−a²) for the squared ratio of the modulus to the real part.

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| ---: | --- | --- | --- | --- | --- | --- | --- |
| 5 | 3, 24, 7, 4 | 2, 16, 11, 1 | 2, 16, 12, 2 | 2, 24, 9, 8 | 2, 32, 11, 16 | 2, 48, 10, 32 | 2, 56, 15, 32 |
| 6 | 3, 24, 8, 4 | 2, 16, 12, 2 | 2, 16, 13, 3 | 2, 24, 10, 8 | 2, 40, 9, 16 | 2, 56, 10, 32 | 2, 64, 16, 32 |
| 7 | 3, 24, 9, 6 | 2, 24, 7, 2 | 2, 16, 16, 4 | 2, 24, 14, 8 | 2, 40, 11, 17 | 2, 56, 14, 32 | 2, 80, 13, 64 |
| 8 | 3, 32, 6, 7 | 2, 24, 7, 2 | 2, 24, 8, 4 | 2, 32, 8, 11 | 2, 48, 9, 32 | 2, 64, 13, 32 | 2, 88, 14, 64 |
| 9 | 3, 32, 7, 10 | 2, 24, 7, 3 | 2, 24, 8, 4 | 2, 32, 9, 16 | 2, 56, 8, 32 | 2, 72, 13, 58 | 2, 104, 13, 64 |
| 10 | 3, 32, 8, 11 | 2, 24, 7, 3 | 2, 24, 9, 6 | 2, 32, 12, 16 | 2, 56, 10, 32 | 2, 80, 13, 64 | 2, 112, 14, 65 |
| 11 | 3, 40, 6, 12 | 2, 24, 8, 3 | 2, 24, 9, 7 | 2, 40, 8, 16 | — | — | — |
| 12 | 3, 40, 7, 15 | 2, 24, 8, 3 | 2, 24, 10, 8 | 2, 40, 9, 16 | — | — | — |
| 13 | 3, 48, 6, 18 | 2, 32, 6, 4 | 2, 24, 13, 8 | 2, 48, 7, 16 | — | — | — |
| 14 | 3, 48, 7, 19 | 2, 32, 6, 5 | 2, 32, 7, 8 | 2, 48, 8, 16 | — | — | — |
| 15 | 3, 56, 6, 22 | 2, 32, 6, 6 | 2, 32, 8, 8 | 2, 48, 9, 20 | — | — | — |
| 16 | 3, 56, 6, 24 | 2, 32, 6, 6 | 2, 32, 8, 8 | 2, 56, 7, 27 | — | — | — |
| 17 | 3, 64, 6, 26 | 2, 32, 7, 6 | 2, 32, 9, 8 | 2, 56, 8, 32 | — | — | — |
| 18 | 3, 64, 7, 29 | 2, 32, 7, 6 | 2, 32, 10, 10 | 2, 56, 9, 32 | — | — | — |
| 19 | 3, 72, 6, 34 | 2, 40, 5, 6 | 2, 40, 7, 13 | 2, 64, 8, 32 | — | — | — |
| 20 | 3, 80, 5, 37 | 2, 40, 5, 7 | 2, 40, 7, 14 | 2, 64, 8, 32 | — | — | — |
| 21 | 3, 80, 6, 40 | 2, 40, 6, 7 | 2, 40, 8, 15 | 2, 72, 7, 32 | — | — | — |
| 22 | 3, 88, 6, 43 | 2, 40, 6, 7 | 2, 40, 8, 16 | 2, 72, 8, 32 | — | — | — |
| 23 | 3, 96, 6, 46 | 2, 40, 6, 8 | 2, 40, 9, 16 | 2, 72, 9, 32 | — | — | — |
| 24 | 3, 104, 5, 49 | 2, 40, 7, 9 | 2, 48, 7, 16 | 2, 80, 7, 32 | — | — | — |
| 25 | 3, 104, 6, 54 | 2, 48, 5, 9 | 2, 48, 7, 16 | 2, 80, 8, 32 | — | — | — |
| 26 | 3, 112, 6, 60 | 2, 48, 5, 10 | 2, 48, 7, 16 | 2, 88, 7, 32 | — | — | — |
| 27 | 3, 120, 6, 65 | 2, 48, 5, 10 | 2, 48, 8, 16 | 2, 88, 8, 32 | — | — | — |
| 28 | 3, 128, 6, 69 | 2, 48, 6, 11 | 2, 48, 9, 16 | 2, 96, 7, 32 | — | — | — |
| 29 | 3, 136, 6, 75 | 2, 48, 6, 11 | 2, 56, 6, 16 | 2, 96, 8, 40 | — | — | — |
| 30 | 3, 144, 5, 80 | 2, 56, 5, 11 | 2, 56, 7, 16 | 2, 104, 7, 49 | — | — | — |
| 31 | 3, 152, 5, 85 | 2, 56, 5, 11 | 2, 56, 7, 16 | 2, 104, 7, 55 | — | — | — |
| 32 | 3, 160, 5, 88 | 2, 56, 5, 12 | 2, 56, 8, 16 | 2, 112, 7, 60 | — | — | — |
| 33 | 3, 168, 5, 93 | 2, 56, 5, 12 | 2, 64, 6, 16 | 2, 112, 7, 64 | — | — | — |
| 34 | 3, 176, 6, 97 | 2, 56, 6, 13 | 2, 64, 6, 20 | 2, 112, 8, 64 | — | — | — |
| 35 | 3, 184, 6, 103 | 2, 64, 5, 13 | 2, 64, 7, 22 | 2, 120, 7, 64 | — | — | — |
| 36 | 3, 192, 6, 112 | 2, 64, 5, 13 | 2, 64, 7, 25 | 2, 120, 8, 64 | — | — | — |
| 37 | 3, 200, 6, 119 | 2, 64, 5, 14 | 2, 64, 8, 27 | 2, 128, 7, 64 | — | — | — |
| 38 | 3, 216, 5, 126 | 2, 64, 5, 14 | 2, 72, 6, 28 | 2, 128, 8, 64 | — | — | — |
| 39 | 3, 224, 5, 134 | 2, 64, 5, 14 | 2, 72, 6, 30 | 2, 136, 7, 64 | — | — | — |
| 40 | 3, 232, 6, 140 | 2, 72, 5, 14 | 2, 72, 7, 31 | 2, 144, 6, 64 | — | — | — |
| 41 | 3, 240, 6, 148 | 2, 72, 5, 14 | 2, 72, 7, 32 | 2, 144, 7, 64 | — | — | — |
| 42 | 3, 256, 5, 154 | 2, 72, 5, 15 | 2, 80, 6, 32 | 2, 152, 6, 64 | — | — | — |
| 43 | 3, 264, 6, 160 | 2, 72, 5, 16 | 2, 80, 6, 32 | 2, 152, 7, 64 | — | — | — |
| 44 | 3, 272, 6, 166 | 2, 72, 5, 17 | 2, 80, 7, 32 | 2, 160, 6, 64 | — | — | — |
| 45 | 3, 288, 5, 172 | 2, 80, 5, 18 | 2, 80, 7, 32 | 2, 160, 7, 64 | — | — | — |
| 46 | 3, 296, 6, 177 | 2, 80, 5, 18 | 2, 88, 6, 32 | 2, 168, 6, 64 | — | — | — |
| 47 | 4, 312, 5, 182 | 2, 80, 5, 19 | 2, 88, 6, 32 | 2, 168, 7, 64 | — | — | — |
| 48 | 4, 320, 6, 189 | 2, 80, 5, 19 | 2, 88, 6, 32 | 2, 176, 6, 64 | — | — | — |

## Reproduction

The run used Python 3.12 and python-flint 0.9.0. Degree lists can be split
across processes. The first command is sufficient for the interval proof.

```
python verify/check_su_edge.py
python verify/audit_su_edge.py
python verify/audit_su_edge.py --profile
```

The [second program](../verify/audit_su_edge.py) uses
[the earlier character calculation](../verify/check_extended.py) at T = n.
The finite sums range up to Casimir 10n. Their differences from the determinant
were below the computed bounds on the discarded characters in all 44 cases.
The comparison covers 47,973 highest weights, counting the trivial weight once
per degree. The largest observed relative difference was about 1.54 × 10⁻¹².
This checks signs and scale at the join. It shares the determinant implementation
and does not certify the full time intervals a second time.

## Checking the asymptotic slope

With the profile option, the undifferentiated determinant uses a binomial
expansion and a longer Fourier sum. The differentiated determinant uses the
proof routine. Here z = 2π²/(mt). The errors are absolute differences from
the normalized slope F′/(nF) at the foot in Corollary 6.3, rounded for display.

| n | z | Slope | Leading term error | Two-term error |
| ---: | ---: | ---: | ---: | ---: |
| 12 | 5 | −0.805293 | 0.904839 | 0.566101 |
| 12 | 8 | −2.102237 | 2.607895 | 2.233454 |
| 12 | 12 | −3.349670 | 5.360462 | 6.419130 |
| 24 | 5 | −1.169325 | 0.540807 | 0.162686 |
| 24 | 8 | −3.076361 | 1.633771 | 0.681657 |
| 24 | 12 | −5.152174 | 3.557958 | 2.075759 |
| 48 | 5 | −1.410285 | 0.299846 | 0.044416 |
| 48 | 8 | −3.771390 | 0.938742 | 0.194340 |
| 48 | 12 | −6.572611 | 2.137521 | 0.619405 |

The expansion is asymptotic. The correction increases the error for n = 12
and z = 12. At fixed z the two-term error is O(1/m²) as m tends to infinity.
These examples include small degrees outside the asymptotic range.
