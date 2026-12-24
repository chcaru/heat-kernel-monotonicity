# One edge detects heat kernel increase on SU(n)

[Paper](../paper/su-fixed.pdf) · [Source](../paper/su-fixed.tex) · [Classical groups paper](../paper/su-n-heat-kernel.pdf) · [Analytic proof of the geodesic result](su-uniform.md)

For the metric −tr(XY) and heat generator Δ, put zₖ = exp(2πik/n) I
and Y = diag(1/n, …, 1/n, 1/n − 1). Along the edge from z₁ to z₂ put

```
F(D) = K_t(z₁ exp(2πi D Y)),    D₀ = 1/(n−1).
```

**F′(D₀) < 0 for every n ≥ 4 and t > 0.** The prime is a spatial
derivative along the edge. For the minimizing logarithm in Section 1
the radial derivative at the endpoint equals (D − D₀)F′(D).
It vanishes at D₀. Choose D just below D₀ and then move a little
back along the minimizing geodesic to obtain a rise before the
endpoint. The choices may depend on n and t.

This resolves the question about the original edge left by the
[combined manuscript](https://github.com/chcaru/heat-kernel-monotonicity/blob/eb6ae12237edbbde03768df9e9f4336c7365d864/paper/su-n-heat-kernel.pdf).
The existence of a rise already had an analytic proof by cases.
The [first-foot paper](su-mean.md) subsequently gave a structural
proof by establishing strict decrease of the logarithmic slope
in inverse time.

## Inputs and ranges

* Degree four uses Appendix A of the combined manuscript.
* Degrees 5–48 use Sections 6–7 and the [interval proof](su-edge.md)
  of Appendix B. This is distinct from the [central transition](su-center.md).
* For n ≥ 49 write b = nt, T = π²/t. Proposition 6.1 of the combined
  manuscript handles T ≥ 6(n−1). Section 2 of the new paper continues
  the sign through b = 4.84 for 49 ≤ n ≤ 76 and b = 5.05 for n ≥ 77.
  The key step is to bound the gradient of a Dirichlet kernel with
  a rank-one source before averaging over its orbit.
* Sections 3–4 compare the edge derivative with the time derivative
  at z₁. The third moment is signed inside each representation.
  The determinant calculation of its squared norm uses five consecutive
  sizes on a single lattice. Two elementary moment identities use
  [Sections 2 and 4 of the central peaks paper](../paper/su-peaks.pdf).
  The asymptotic peak theorem is unnecessary here.
* The finite comparison ends at the smaller of 17 and log n + 9/2.
  Translation cancellation and the spectral tail handle later times.

## Reproduction

Run from the repository root with Python 3.12 and python-flint 0.9.0.

```
python verify/check_su_fixed.py
python verify/audit_su_fixed.py
```

The [first program](../verify/check_su_fixed.py) checks the geometric
endpoints and all nine rows of Section 4.2, comprising 172 closed
ranges of b with degree bounds. The degree ranges in two rows meet at
n = 98. Arithmetic uses 192-bit Arb balls. Floating point proposes
rational vectors only. Every strict comparison, including each
printed lower bound, is checked against the actual rational proposal.
The smallest certified margin across the rows exceeds 0.00419 in
the normalization of equation (4). These checks bound the formulas
uniformly over the ranges and require no interpolation of heat values.
Run [the earlier calculation](su-edge.md) separately for degrees 5–48.

The [second program](../verify/audit_su_fixed.py) gives 1,364 exact
character checks by branching and 42 exact checks of the cubic identity
by enumerating finite symmetric ensembles. These diagnostics check the
algebra in Section 3. They give no control of the infinite sums on
their own. Independent mathematical review is still needed.
