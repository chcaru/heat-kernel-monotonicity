# Rechecking the proof terms

[The main audit](../lean/README.md#build-and-audit) checks the named results,
the axiom closure of the eight proof libraries and the references in the
proof of the rise. This additional test gives the **same proof terms** to
three kernel implementations. Start with the [winding inequality](../lean/FirstFootStatement.lean)
and the [geodesic theorem](../lean/MetricStatement.lean), then see
[the exact SU(n) classification](../lean/DegreeStatement.lean),
[the common-interval criterion](../lean/CommonStatement.lean) and
[the joint inverse power comparison](../lean/OrderStatement.lean).
Read the statements
before relying on any of the counts below.

## Reproduce

Use Python 3.12, Git, elan, Cargo and a Rust toolchain. Start with a
fresh checkout of this project, fetch the mathlib cache and build the
proof as in the main audit. No external checker is needed for the ordinary
Lean build. The following commands build the optional tools in a new
sibling directory. Run them one at a time.

```text
mkdir ../heat-tools
git clone https://github.com/digama0/lean4lean.git ../heat-tools/lean4lean
git -C ../heat-tools/lean4lean checkout --detach 779c51fdea49c57c60f8039703605faae126b17f
git clone https://github.com/leanprover/lean4export.git ../heat-tools/lean4export
git -C ../heat-tools/lean4export checkout --detach 86e4a339507466921dc8c5417c8cb1de1ce7df60
git clone https://github.com/ammkrn/nanoda_lib.git ../heat-tools/nanoda
git -C ../heat-tools/nanoda checkout --detach 7aa17cf6d5aca6a298db935f5a317076db2d1e25
cd ../heat-tools/lean4lean
lake build lean4lean
cd ../lean4export
lake build lean4export
cd ../nanoda
cargo build --release --locked
```

Return to the root of the heat kernel project. Use a new output directory.
Allow several GB of disk space in addition to the tools and mathlib.
The complete replays can take much longer than the export. Set `--jobs 1`
to run the Rust checker with one thread.

```text
python -u verify/check_external_kernels.py --tools ../heat-tools --output ../heat-replay
```

The [driver](check_external_kernels.py) checks the three Git revisions
and their tracked files. It expects local binaries built from those
sources with the usual target directories. It does not authenticate
binaries. The project pins Lean and mathlib at v4.32.2.

## A second set of statements

To check the [mathlib-only problem definitions](../submission/ReviewQuestions.lean)
and [their proofs](../submission/ReviewAnswers.lean), use the same tools
with a separate output directory.

```text
python -u submission/check_questions.py --tools ../heat-tools --output ../heat-review
```

This run replaces the nineteen readers with the two files above
and `FirstFootStatement.lean` for the negative control. It still
includes all eight proof libraries. The first file is elaborated
with the project's own build removed from the Lean search path.
The second file uses the project to prove `Review.Winding.answer`,
`Review.Geodesic.answer` and `Review.Geodesic.link`. The three
answers and the original winding conclusion must all appear in
the Nanoda and Lean4Lean reports. For a Lean-only replay without
the additional tools, run `python submission/check_questions.py --fresh`.

## The explicit degree-four example

Use the same tool directory to check the additional
[statement](../submission/SU4/Question.lean) and its
[proof](../submission/SU4/Answer.lean).

```text
python -u submission/check_witness.py --tools ../heat-tools --output ../heat-witness
```

This checks the preceding three answers together with `Review.Four.answer`.
The statement imports only mathlib and `ReviewQuestions`. The build adds
27 files for the example, including its statement and answer. It exports
all of them and keeps the same negative control. The proof uses no external
numerical data. Run `python submission/check_witness.py --fresh` for a
fresh Lean kernel replay without the other tools.

## What goes to each checker

1. Compile unmodified copies of all 19 `*Statement.lean` files, check
   the 195 named axiom reports, then import the readers and `JointRays`
   together in `HeatStatements.lean`.
2. For [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25)
   the [export driver](ExportProject.lean) uses
   [lean4export](https://github.com/leanprover/lean4export/tree/86e4a339507466921dc8c5417c8cb1de1ce7df60)
   to follow dependencies from every logical declaration in the eight
   proof libraries and the readers. It checks that every root was visited.
   The Rust checker must accept the entire export with no skipped axioms
   or pretty printer errors. Its configuration allows only `propext`,
   `Classical.choice` and `Quot.sound`. Check `checked.txt` for the
   statements it read, including all 195 reader theorems and both
   endpoints of every [checked proof reference](check_proof_paths.py).
   There are 1,168 distinct theorems in this union.
3. Run a negative control on a temporary copy of the export. Substitute the
   type of `FirstFootStatement.conclusion` for its proof term. The proposition
   itself inhabits `Prop` and cannot prove the inequality. Require the pinned
   checker to reject this file with a type mismatch. The driver removes
   the invalid copy after the expected failure and keeps `negative.log`.
4. Separately, `leanchecker --fresh` and
   [Lean4Lean](https://github.com/digama0/lean4lean/tree/779c51fdea49c57c60f8039703605faae126b17f)
   replay the compiled import tree of `HeatStatements` from an empty
   environment. Check each exit status, the fresh replay markers and the
   Lean4Lean report. The driver also requires a theorem entry in the
   Lean4Lean log for each of the 1,168 names.

## Reading the counts

| Count | What it counts |
|---:|---|
| 12,339 | All declarations in the 1,177 project modules, including generated entries |
| 240 | All declarations in the 19 reader files |
| 12 | Partial runtime companions generated by Lean for recursive definitions |
| 12,567 | Logical roots for export, including every theorem in the project and readers |
| 81,325 | Declarations checked by Nanoda after following the dependencies of these roots in the recorded run |
| 436,010 | Declarations checked by Lean4Lean across the complete imports, including unused dependencies |

The 12 excluded entries end in `._unsafe_rec`. They have executable
bodies for evaluation. The exporter requires the corresponding logical
definitions to be present and checks that none of these companions is
reached by the export. It rejects any other partial, unsafe or axiomatic
project declaration. The ordinary [axiom walk](../lean/ProofAudit.lean)
starts even from generated entries. Its count of 80,308 reachable
constants concerns just the eight libraries. The exported data also
cover the readers, and the exporter includes entire inductive families.
The full import replays include unused declarations from dependencies.
These counts therefore answer different questions.

[The recorded run](../submission/verification/external-kernels.txt) is
a reproducibility check. Lean4Lean follows the C++ implementation
closely and can share its errors. Nanoda reads a serialized environment
produced by Lean. None of these tools checks whether the formal statements
express the intended mathematics, the narrative arguments outside
[formal scope](../lean/README.md#scope-boundary), or the interval programs
for the companion papers. Those need separate review.
