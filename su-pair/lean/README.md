# Checking the SU(n) statements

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

A scratch replay can take substantially longer than a normal build. Check the exit code of each command. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The joint library check audits the full import closure. The last program inspects references in theorem bodies. [Additional checker instructions](../verify/EXTERNAL.md) include the pinned Lean4Lean and Nanoda builds, reader exports and negative controls.

## Scope boundary

- In 01 start with `Review.Winding.answer`, `Review.Geodesic.link`, `MetricStatement.main` and `Review.Geodesic.answer`. The projected segment results are in `IndexedStatement`, `CycleStatement`, `IntegerStatement` and `SharpStatement`. The SU(4) example is `Review.Four.answer`.
- In 02 inspect `DegreeStatement.shape`, `strict` and `main`. The high-degree part uses the proof from 01. The small files `HeatKernel.lean` and `Bounds.lean` supply separate local checks of selected inequalities.
- The verification uses all eight existing libraries because `ReviewAnswers.lean` imports `JointRays`. The complete export also checks all 19 reader modules. Some declarations are unrelated to the two claims of interest. A declaration count is not a count of manuscript results.
- The independent formulations test a mathematical specification. Machine checks still depend on that specification, the implementation of the checker and imports. They do not verify priority, editorial conclusions, the optional illustration decimals, the proofs for other groups, the proof by cases or the interval computations. See the scope statements in the papers.
