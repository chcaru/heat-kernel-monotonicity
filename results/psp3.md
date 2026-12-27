# A unique time of geodesic heat kernel decrease on adjoint spaces of type C₃

[Paper](../paper/psp3.pdf) · [Source](../paper/psp3.tex)

Use the generator Δ, angles in radians and the metric in Section 9.
A good time means nonincrease on every minimizing geodesic from
the pole. At each time certified below the derivative is strictly
negative at every interior point of each nonconstant segment.

## What the certificates cover

For PSp(3) the only good time lies strictly between
0.3720387024543639 and 0.3720387024543640. The signs at both
ends were computed from a spectral expression and a wrapped
Gaussian expression. The two enclosures at each end intersect.
The proof of the short-time sign uses the three nearest terms
and an explicit tail bound. Above the short-time range the
8,597 retained spectral weights give 1,788 Bernstein coefficients.
The first negative index is 943, with indexing from zero. The
analytic tail is smaller than the sign margin also after the
differentiation used in the crossing argument.

The spatial test treats the closed time bracket and the entire
polytope of minimizing logarithms. With 176 cosine products the
first proof closed 1,011 tetrahedra at maximum depth 21.
The integer calculation used a separate Laurent division, 103
products and a different triangulation. It closed 747 tetrahedra
at maximum depth 23. Both check the level and curvature bounds.

Each of the six adjoint spaces below has exactly one good time
in $(0,\infty)$. It lies strictly between $L$ and $L+10^{-14}$.
Two fixed paths end at the same cut point. Their endpoint derivatives
are opposite in sign whenever the scalar derivative $S(t)$ is nonzero.
One path has a rise before the endpoint for every earlier time, the
other for every later time.

| Local type | $(m,\ell)$ | $L$ | Spherical weights | First cover (depth) | Second cover (depth) |
| --- | --- | --- | ---: | ---: | ---: |
| CI | (1, 1) | 0.34312699828628 | 380 | 2,360 (21) | 1,478 (20) |
| AIII | (2, 1) | 0.28483637843474 | 432 | 3,315 (22) | 2,188 (22) |
| Group | (2, 2) | 0.37203870245436 | 422 | 887 (17) | 596 (14) |
| DIII | (4, 1) | 0.21277627172794 | 430 | 6,796 (25) | 4,041 (24) |
| CII | (4, 3) | 0.30951317063628 | 390 | 731 (16) | 473 (14) |
| EVII | (8, 1) | 0.14050464852273 | 489 | 38,595 (30) | 18,677 (28) |

These covers use the wider $10^{-14}$ brackets even in the group row.

## Excluding earlier times

The spectral test in Section 9 covers $[1/8,\infty)$. Two estimates
extend it down to zero, including for the five nongroup spaces.

* Up to time $1/64$, compare the two lifts of the common cut point.
  Only one is conjugate. Upper and lower solutions of the radial heat
  equation bound the two values and a third value farther along the
  same flat. Hamilton's matrix estimate turns these into a derivative
  bound $tS(t)/K_t(\pi E)<-2/125$.
* On $[1/64,1/8]$, a Pieri recurrence evaluates just the value and
  derivative needed from each spherical polynomial. Out of 3,414,229
  nonconstant weights through eigenvalue 36,000, the quotient keeps
  1,707,225. For each space all 36,001 Bernstein coefficients are
  below $-10^{-74}$. The omitted tail is smaller than $10^{-84}$.

## Reproduction

Run from the repository root with Python 3.12.10 and the pinned dependencies.

```
python -m pip install -r verify/requirements-papers.txt
python verify/check_psp3.py
python verify/audit_psp3.py
python verify/check_c3.py
python verify/audit_c3.py
python verify/audit_c3_signs.py
python verify/check_c3_bounds.py
python verify/check_c3_early.py
python verify/audit_c3_early.py
```

* [Group calculation](../verify/check_psp3.py) and
  [integer check](../verify/audit_psp3.py) verify the more precise
  time, the crossing and both spatial covers for PSp(3). The latter
  uses only the standard library.
* [All cases](../verify/check_c3.py) uses reflection strings and
  the dimension product. Arb enclosures on boxes yield 52,684
  terminal tetrahedra.
* [Polynomial check](../verify/audit_c3.py) recovers all 2,543
  spherical terms by exact integration of monomials using the
  generator. It compares all their coefficients, including the
  constant frequencies, with the first calculation.
* [Integer sign check](../verify/audit_c3_signs.py) takes the
  polynomial inputs directly without calling the primary calculation.
  The enlarged interval $0\le q\le 882497/10^6$ yields the same
  six changes of sign by integer arithmetic in $\mathbb Z[\sqrt2]$.
  The endpoint brackets, levels, angular Hessians, splitting and
  ratio tests also pass. The second spatial proof uses point values
  and Taylor estimates on the Hessian. It closes 27,453 tetrahedra.
* [Short-time constants](../verify/check_c3_bounds.py) checks the
  scalar inequalities, matching conditions and rounding for all six
  derivative bounds. Section 10 proves the heat equation comparison.
* [Pieri recurrence](../verify/check_c3_early.py) uses the dimension
  product and integer polynomial shifts. It compares values and
  derivatives with all 2,543 earlier cosine expansions.
  [Transposed recurrence](../verify/audit_c3_early.py) uses a different
  order of raising parts, obtains masses by self-adjointness and checks
  a second interval with 640-bit balls. The exact coefficient lists have
  matching digests in every case. Both calculations use the same Pieri
  identity and analytic tail estimate.

The sign programs share the analytic geometry and infinite-tail
majorants. The different implementations help detect errors.
The paper has not undergone peer review or formal verification. The table checker
in [check_printed_tables.py](../verify/check_printed_tables.py) compares
the paper with the program inputs and can also check all six pairs
of digests and all 216,006 strict signs in the recorded output.
