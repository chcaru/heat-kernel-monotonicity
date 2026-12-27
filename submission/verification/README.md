# How to read the verification records

Start with [the three main answers](review.txt). They concern the winding
law, the heat equation with a point source, and the identity linking the
mean to the time derivative of the spatial slope. The [degree-four
answer](witness.txt) checks the example in Proposition C.7 of paper 01.
The transcripts record tests of particular statements and calculations.
They do not establish priority or replace independent mathematical review.

Run the commands below from the source root. In the seven-paper packet
extract `sources.zip` first. The catalogue already contains the source tree.
`SUBMISSION.md` maps the statements to the papers. `lean/README.md` gives
the build steps and limits of the formal proofs.

## What Lean checked

The first three propositions in `submission/ReviewQuestions.lean` use
mathlib alone. The independent degree-four statement in
`submission/SU4/Question.lean` imports those definitions and mathlib.
The scripts compile the statements without the project's libraries
on the search path, then compile the answers with the libraries.

```text
python submission/check_questions.py --fresh
python submission/check_witness.py --fresh
```

The degree-four proof checks the six finite rows, differentiates the
series under uniform bounds and proves the moving-minimum and slope
claims at every time at least 3/2. It needs no numerical log as input.
The decimal brackets and the whole-ray claims of paper 06 use separate
calculations.

| Cumulative audit | Last layer added |
|---|---|
| [FirstFoot](first-foot.txt) | Winding mean, projection signs and the first-edge comparison |
| [MatrixHeat](matrix-heat.txt) | Haar probability, existence, uniqueness and lengths |
| [MetricHeat](metric-heat.txt) | Smooth metric, coordinate Laplacian and rising minimizing intervals |
| [CommonRay](common-ray.txt) | One ray above a positive time cutoff and positive mixtures |
| [SmallRanks](small-ranks.txt) | Degrees two and three and the full SU(n) dichotomy |
| [AnalyticMix](analytic-mix.txt) | Analyticity and limits for mixtures |
| [FootCurvature](foot-curvature.txt) | Widths on the first edge |
| [JointRays](joint-rays.txt) | Common intervals for inverse powers |

Three fresh runs of each cumulative audit and of the [direct reference
check](proof-paths.txt) gave matching transcripts after line-ending
normalization. The last cumulative audit counts 12,339 declarations in
1,177 modules. Its axiom walk visits 80,308 constants and reports only
`propext`, `Classical.choice` and `Quot.sound`. The direct check inspects
1,577 named references in the proof terms. The three standalone main
answers were replayed three times as well. The degree-four build was
checked in three trees, including the import with the negative control.

The [external checks](external-kernels.txt) use the 19 original reader
modules. Lean and Lean4Lean replay the full imports. Nanoda checks the
export from all logical declarations and their dependencies. It accepted
81,325 declarations and rejected a deliberately corrupted copy of
`FirstFootStatement.conclusion`. The [main answers](review.txt) and
[degree-four answer](witness.txt) have their own imports and counts.
See `verify/EXTERNAL.md` for tool revisions, commands, coverage and the
negative control. Replaying one proof with three checkers exercises
different implementations of the proof rules.

## Numerical and algebraic checks

The lead suite ran 80 commands per pass, including both long SU sweeps
and a comparison of the printed tables to the calculation logs. The
catalogue adds 75 commands per pass. Each suite ran three times. All
exit codes were zero. Across each set of three runs, 78 lead logs and
69 additional logs were byte-identical. The others differed in elapsed
times. The checks include finite proofs and illustrative experiments.
Consult the script and its corresponding paper for the role of a result.

| Short record | What to compare |
|---|---|
| [SU(4)](su4-pieri.txt) | Exterior-power calculation of two Haar densities, radius brackets and time brackets |
| [Lattices](flat-roots.txt) | Reflection, parity, intermediate lattice and dual estimates |
| [Circle products](flat-coordinates.txt) | Coordinate signs, binary projections and direct Fourier estimates |
| [Sphere products](sphere-codes.txt) | Equatorial comparisons and tests for antipodal subgroups |

The offline guide has its own check, `python submission/check_profile.py`.
In three runs, the exterior-power, determinant and Gaussian-lift
calculations agreed on the displayed rounding of 612 densities.
The derivative checks cover those samples and both ends of five
minimum brackets.

The ZIPs retain one complete log set per included suite, with a
`report.json` of program and output hashes. For the lead suite, use
the outer `checks` directory or the catalogue's `checks/lead`. For the
additional suite, use `checks/related` in the catalogue. The following
commands take one or more log directories in place of the example
names.

```text
python submission/compare_runs.py lead1 lead2 lead3
python submission/compare_runs.py --related extra1 extra2 extra3
```

The comparison checks the command lists, programs, outputs and exit
codes. It normalizes line endings and replaces only the elapsed times
in eight named outputs, checking the expected line patterns and counts.
The SHA-256 digests below cover the resulting sorted log manifests.
Use `--expect` followed by the corresponding digest to check a single
run or a repeat comparison.

| Suite | SHA-256 |
|---|---|
| 80 lead commands | `77ab1a8d9b5c5a6f3fa2c7d52c4e4ad0ccdac58e622b455753ff514d8fee579a` |
| 75 additional commands | `003b0718c69de814aebcc8a18050c4d4b9e4dc36ca82c38a2052a31ae0b7442d` |

## Manuscripts and packaging

The [PDF comparison](preprints.txt) covers 57 papers and 867 pages.
Three rebuilds were compared with the tracked copies, including a
clean checkout. The comparison checks text, every rendered page,
outlines, links and font embedding. Git checks verify historical paths
locally. They do not establish that an unpublished revision is public.
The source includes `submission/check_revisions.py` for checking printed
code references against the cited editions.

Use `python submission/check_packet.py PATH-TO-ZIP` to check an archive
without running any of its code. Use the checker from a trusted source
and add `--git .` in a full checkout to compare the archive with its
recorded revision. A manifest tests integrity. It does not authenticate
the sender or imply acceptance by a journal or preprint service.
