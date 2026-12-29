# Checks for the two v1.0 preprints

[Theorems and scope](VERIFY.md) · [Lean build](lean/README.md) · [External checkers](verify/EXTERNAL.md) · [Numerical checks](verify/README.md)

Both papers cite [`2beb5eb2ec42cea2e1e3a80d663b9ac8ed7e7f5a`](https://github.com/chcaru/heat-kernel-monotonicity/tree/2beb5eb2ec42cea2e1e3a80d663b9ac8ed7e7f5a/su-pair). The release has the same Lean sources, certificate tables, numerical programs, inputs and build scripts. Inserting the revision into the two TeX files and rebuilding the PDFs did not change any mathematical text. The focused ZIP places the tagged `su-pair/` directory under `su-pair-v1.0/`.

## Proofs

The verification used Lean and mathlib 4.32.2. A detached checkout started with empty project build output and an existing cache of the nine dependencies at their locked revisions. It advanced through the proof commits. We checked that the shared SU(n), classical and spin sources used for the respective replays match the cited revision.

A second build started with empty project output in an extracted candidate archive. Its 2,128 Lean files and three Lean build inputs matched the release. The build logs account for all 2,058 modules in the twelve default library targets. Only `propext`, `Classical.choice` and `Quot.sound` were permitted in the proof audits.

- **Shared SU(n) proofs.** The eight libraries contained 1,177 project modules and 12,339 declarations. The [dependency walk](lean/ProofAudit.lean) reached 80,308 constants. We checked [1,577 direct theorem references](verify/check_proof_paths.py) and 19 reader files with 195 statements. Fresh Lean kernel replays passed for `FirstFoot`, `MatrixHeat`, `MetricHeat` and `SmallRanks`. The standalone questions and SU(4) example also passed their fresh checks.
- **Classical groups.** The [classical audit](lean/ClassicalAudit.lean) covered all 816 `ClassicalGroups` modules including the root, 76 selected statements and 52 proof paths. The combined project imports in this walk had 1,912 modules and 22,919 declarations, with 103,805 reachable constants. Paths from `first_center` reached the three groups of exact certificates for each of the nine degrees 5–13.
- **Spin cover.** The [spin audit](lean/SpinAudit.lean) covered all 63 `SpinCover` modules including the root, 47 statements and 24 paths. Its project imports had 1,385 modules and 15,979 declarations, with 93,943 reachable constants. These libraries overlap.

### Replaying the terms

Lean's `leanchecker --fresh` and Lean4Lean each [replayed the classical and spin libraries](verify/check_classical.py) from an empty environment. For each Lean4Lean run the entry point was a separate file containing one import of the target library. All 76 classical and 47 spin statements appeared in their respective Lean4Lean and Nanoda logs.

| Entry point | Nanoda declarations | Lean4Lean declarations |
|---|---:|---:|
| Shared SU(n) readers | 81,325 | 436,010 |
| Standalone review answers | 81,287 | 435,872 |
| Review answers with SU(4) | 82,123 | 436,463 |
| ClassicalGroups | 99,489 | 768,186 |
| SpinCover | 67,968 | 761,397 |

Nanoda checks exported declarations and their dependencies. Lean4Lean checks the import closure, including unused declarations. Each Nanoda run also rejected an export with a proof replaced by its type. The targets were `FirstFootStatement.conclusion`, `Polar.specialOrthogonal` and `Spin.spin_cold`. The checkers examine the same proofs. They do not decide whether a formal definition captures the intended mathematics.

## Numerical checks

The [full suite](verify/run_pair.py) ran with Python 3.12.10 and the [pinned packages](verify/requirements-papers.txt). All 30 commands passed twice. The outputs agreed after removing the elapsed times for the panel calculations. The [table checks](verify/check_pair_tables.py) reproduced the parameters, subdivisions and 39 enclosures at the 13 transition brackets. The [second implementation](verify/recheck_su_panels.py) checked the closed panels with a shifted Fourier grid and a different interpolation and positivity test.

| Calculation | Degrees | Panels | Primary nodes / leaves | Second nodes / leaves |
|---|---:|---:|---:|---:|
| Central | 4–48 | 159 | 8,911 / 4,623 | 9,229 / 159 |
| Edge | 5–48 | 194 | 15,714 / 6,995 | 16,102 / 208 |

The second calculation also checked the derivative and both spatial signs in each crossing bracket. Both interval implementations rely on common analytic bounds and FLINT. Neither is an input to the main Lean transition theorem.

The separate [power series check](verify/check_central_certificates.py) reconstructed 27 coefficient tables in degrees 5–13. All 17,694 exact comparisons and 4,506 boundary tests passed, as did the endpoint, spatial, tail and late-time checks. This cross-check shares the determinant identity with the Lean proof.

For paper 01 the [figure calculation](verify/check_su4_figure.py) reproduced the 21 plotted values and the two marked values. The Lean proof establishes the increase and a strict lower bound on the gain without the plotted data.

## Papers and distribution

The [paper build](verify/build_papers.py) ran three pdfLaTeX passes per paper with MiKTeX 25.12, checked cross-references, citations, metadata, embedded fonts and links, and rendered all 114 pages. The 54-page and 60-page PDFs both reproduced byte for byte on the same installation. The source archive was compared file by file to Git. Companion links point to the other PDF in the same release. Compare the files with `SHA256SUMS.txt` on the [release page](https://github.com/chcaru/heat-kernel-monotonicity/releases/tag/su-pair-v1.0).

These are internal reproducibility checks. They do not establish originality, validate every step in the written arguments or constitute independent peer review.
