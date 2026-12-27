# Numerical reproduction for 01 and 02

Run these commands in the extracted pair root with Python 3.12 in a new virtual environment. Use a new directory for the full run. The program creates it. All proof scripts need normal Python assertions enabled. Use a UTF-8 console or set `PYTHONUTF8=1`.

```text
python -m pip install -r verify/requirements-papers.txt
python verify/check_su4_interval.py
python verify/check_su4_pieri.py
python verify/check_su4_figure.py
python verify/run_pair.py --full --jobs 3 --output ../pair-logs
python verify/check_pair_tables.py --logs ../pair-logs
python verify/recheck_su_panels.py --jobs 4
```

The interval and Pieri checks for 01 are included in the full run. The separate figure command tests all 21 plotted values and their rounding. The full run launches 14 commands for 01, 13 for 02 and both long interval sweeps, then compares the records to the manuscript sources. It saves one log per command with hashes and exit codes in `report.json`. Without `--full` the two long sweeps and the log comparisons are omitted. Reproduce against the complete release including `paper/`. The intermediate source revision alone has no typeset tables.

## Reading the results

- `check_su4_interval.py` gives rational endpoint and derivative estimates. `check_su4_pieri.py` tests individual values via exterior powers. `check_heat_normalization.py` compares absolutely normalized lattice and character sums with both tails bounded. These checks of 01 are additional evidence. Its Lean proof takes no numerical input.
- For 02 the sign calculations use `check_su_center.py` and `check_su_edge.py`. They test closed intervals with bounds on omitted images, interpolation and arithmetic, plus direct interval evaluation on crossing brackets. `audit_su_center.py` and `audit_su_edge.py` check the determinant normalization against a truncated character sum with a tail estimate at a specific time. The profile and residual samples by themselves cannot prove a sign across times.
- `audit_su_analytic.py` checks the ten rational comparisons. `audit_su_middle.py` checks the five polynomial inequalities on each of nine ranges. `audit_su_low.py` and `audit_su_low_exact.py` test low degrees by different character formulas. The supporting files include previously used calculations because the current checks import them.
- `check_pair_tables.py` compares table entries, bracket integers, character codes, the illustrated values, and the primary interval logs. The edge and center tuples in `results/` are the first algorithm's parameters and counts. Timing is irrelevant.

## Second interval implementation

`recheck_su_panels.py` takes the suggested cutoff, degree and ellipse from the tabulations. It reconstructs the coverage, including the 13 brackets, from the degree and the manuscript. It imports neither sweep. It computes the same determinants using the recurrence in Taylor order, evaluates the Laurent polynomial on a half-step grid of size divisible by four and strictly greater than \(nK+1\), and sums the coefficient by conjugate pairing. The bracket calculation uses five shifts on each side, a separate second derivative expansion and series division for logarithmic derivatives.

On each interpolation panel it uses 96 more working bits and the roots of the Chebyshev polynomial of degree \(N+3\). This gives a degree \(N+2\) interpolant. Cosines alias up to sign or vanish on these nodes, so the same geometric tail estimate applies with that degree. The midpoint polynomial \(P\) and the total error \(\delta\) are checked via the coefficients of
\((1+s)^{N+2}(P((s-1)/(s+1))-\delta)\) on \(s\ge0\). Strict coefficient signs cover the endpoints as well. Subdivision splits this half-line by \(s=1+u\) and \(s=1/(1+u)\), with the denominator cleared.

Use `--which center 5 14` for a small example. This is a second implementation within the same internal audit. The two programs share the mathematical reduction, analytic bounds, proposed panel parameters and FLINT. Neither is a formal verification of those reductions or of FLINT.
