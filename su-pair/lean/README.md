# Checking the Lean proofs of papers 01 and 02

Start with [the questions](../submission/ReviewQuestions.lean) and [the explicit SU(4) interval](../submission/SU4/Question.lean). The first file uses mathlib alone. The second imports it and mathlib. The two check scripts elaborate these files with the project's own library removed from the search path before compiling the proofs.

## Build and audit

Use Git, elan and Python 3.12. Enter the directory containing this file. Lean and mathlib are pinned at 4.32.2. Keep `lake-manifest.json` unchanged. The first build needs a network connection for dependencies or a populated cache for the exact locked versions. Use a short local path with room for mathlib and the build. Do not reuse old project `.olean` files.

```text
lake exe cache get
lake build JointRays HeatKernel ProofAudit
lake env lean Audit.lean
lake env lean Bounds.lean
cd ..
python submission/check_questions.py --fresh
python submission/check_witness.py --fresh
python verify/check_first_foot.py --fresh
python verify/check_matrix_heat.py --fresh
python verify/check_metric_heat.py --fresh
python verify/check_small_ranks.py --fresh
python verify/check_joint_rays.py
python verify/check_proof_paths.py
```

A scratch replay can take substantially longer than a normal build. Check the exit code of each command. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The joint library check audits the eight shared SU(n) proof libraries. The last program inspects references in theorem bodies. [Additional checker instructions](../verify/EXTERNAL.md) include the pinned Lean4Lean and Nanoda builds, reader exports and negative controls.

## Classical and spin proofs in 02

From the same pair root, after the commands above, use two new log directories.

```text
python -u verify/check_classical.py --output ../classical-logs
python -u verify/check_classical.py --spin --output ../spin-logs
```

Each command builds its target and [ProofAudit](ProofAudit.lean), checks that the audit imports every file in that library and checks the axiom report for every selected statement. The kernel-expression walk starts at every declaration of the listed project libraries in that import tree and follows types and values. Its only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. A separate walk through proof bodies checks that specified results occur upstream. A dependency records use, without asserting logical necessity.

| Target | Statement and dependency checks | Selected theorems | Paths |
|---|---|---:|---:|
| [ClassicalGroups](ClassicalGroups.lean) | [ClassicalAudit](ClassicalAudit.lean) | 76 | 52 |
| [SpinCover](SpinCover.lean) | [SpinAudit](SpinAudit.lean) | 47 | 24 |

These targets have overlapping imports. `SpinCover` needs only part of `ClassicalGroups`. Their declaration counts must not be added. The log names are `classical-audit.log` and `spin-audit.log`. On success the driver writes `report.json`. Additional `--fresh`, `--nanoda` and `--lean4lean` options are described in the [replay guide](../verify/EXTERNAL.md).

### Build cost

The development includes several thousand Lean files. Some certificates run large exact integer computations inside the kernel. A cold build can take many hours. In particular [Sign13](ClassicalGroups/Sign13.lean) and [Endpoints13](ClassicalGroups/Endpoints13.lean) may be quiet for over an hour on a fast workstation. Keep the build cache within the same verified checkout. If memory is constrained, run one check at a time with `LEAN_NUM_THREADS=2` set in the environment. The Lake package cache, generated files and optional exports require substantial disk space.

## Scope boundary

Use the [theorem map](../VERIFY.md) to compare hypotheses with the papers. The independent SU question files are written in elementary matrix and calculus terms. The other targets give their own definitions of groups, kernels, metrics, critical sets and orbits. Inspect these definitions along with the conclusions. The small files [HeatKernel](HeatKernel.lean) and [Bounds](Bounds.lean) supply additional local checks of selected inequalities.

The formal proofs do not test priority, editorial conclusions, illustration decimals, the full written proof by cases, external probability results or the interval software. The paper's mathematical interpretation of the models and the arguments outside formal scope remain subject to review.
