# Reproducing paper 03

**Geodesic heat kernel monotonicity on compact symmetric spaces**

Chris Caruso · December 2026 · v2.0

[Paper](https://github.com/chcaru/heat-kernel-monotonicity/releases/download/classification-v2.0/03-classification.pdf) · [Lean statements](https://github.com/chcaru/heat-kernel-monotonicity/blob/d88f91ad8838a7aa5eb24b8310699d0a93ff367c/symmetric/lean/ClassificationStatement.lean) · [Reading guide](https://github.com/chcaru/heat-kernel-monotonicity/blob/d88f91ad8838a7aa5eb24b8310699d0a93ff367c/symmetric/STATEMENTS.md) · [Claim index](https://github.com/chcaru/heat-kernel-monotonicity/blob/classification-v2.0/symmetric/CLAIMS.md) · [Proof map](https://github.com/chcaru/heat-kernel-monotonicity/blob/classification-v2.0/symmetric/MANIFOLD.md) · [Release](https://github.com/chcaru/heat-kernel-monotonicity/releases/tag/classification-v2.0)

## What to inspect first

Theorems 1.1–1.3 and 12.1 concern compact connected globally Riemannian symmetric spaces. Start with `from_roots` for probability volume, `from_volume` for ordinary Riemannian volume and `from_lattice` for the direct construction from an arbitrary lattice. The first two take a smooth Riemannian metric and global point symmetries. They construct the distance and the point-source heat kernel. They quantify over every solution to the stated heat equation. The [hypothesis map](https://github.com/chcaru/heat-kernel-monotonicity/blob/classification-v2.0/symmetric/HYPOTHESES.md) explains how the inputs of the [earlier conditional result](https://github.com/chcaru/heat-kernel-monotonicity/releases/tag/classification-v1.0) are obtained or avoided.

For Lemma 11.1 read `from_face`. The estimate controls the remainder and its first tangential derivative on a fixed interval. The three-plane calculation is in `from_cancellation`, `oriented_unit` and `oriented_limit`. The [separate Lean checks](https://github.com/chcaru/heat-kernel-monotonicity/blob/d88f91ad8838a7aa5eb24b8310699d0a93ff367c/symmetric/verify/ReviewClaims.lean) spell out the time conditions, metric, geometry and heat equation for the main classification.

The [proof and primary test revision](https://github.com/chcaru/heat-kernel-monotonicity/tree/d88f91ad8838a7aa5eb24b8310699d0a93ff367c) is `d88f91ad8838a7aa5eb24b8310699d0a93ff367c`. Use the **classification-v2.0** tag or its focused ZIP for the matching preprint, this guide and the packaging scripts. Papers 01 and 02 have a separate build and release.

## 1. Prepare a clean directory

Download the four assets of the release together. In their directory run `sha256sum -c SHA256SUMS` or compare the three hashes with PowerShell `Get-FileHash`. Unpack `classification-v2.0-sources.zip` into a new directory. Work from the extracted folder that contains `SOURCE.json`, `symmetric/` and `verify/`. A short path helps on Windows.

```text
python symmetric/verify/bundle.py --check
```

This checks 4,034 source files, including the PDF and this guide. A second digest covers the mathematical files, tests and dependency specifications from the cited revision. For a complete Git checkout at the release tag, skip the inventory command and use the same paths below. To regenerate the four assets from committed blobs, run `python symmetric/verify/bundle.py --revision classification-v2.0 --out ../paper03-assets` in that checkout. The destination must be new. The supplementary geometry checks, worked examples and export audit in §5 belong to the release tag.

Install Git, elan and Python 3.12. Use a virtual environment if desired. For the PDF check also install pdfLaTeX with amsart, geometry, amsmath, amsthm, amssymb, mathtools, booktabs, microtype, color and hyperref. The Python requirements include SymPy for the arithmetic and PyMuPDF for inspecting the document.

```text
python -m pip install -r symmetric/verify/requirements.txt
cd symmetric/lean
lake exe cache get
cd ../..
```

The toolchain file selects Lean 4.32.2. The [Lake manifest](https://github.com/chcaru/heat-kernel-monotonicity/blob/d88f91ad8838a7aa5eb24b8310699d0a93ff367c/symmetric/lean/lake-manifest.json) fixes mathlib at `905b95818eb32af7874a58b427f50c1711a5e96c` and records the transitive dependencies. Keep the locked versions. Elan, Lake and pip fetch external dependencies. The ZIP includes the full project sources and dependency specifications without local build caches.

Allow several hours for the first build. The independent replays need additional time and several GB of free disk space. To limit concurrent work, set `LEAN_NUM_THREADS=1` in the environment before running Lake or the Python drivers. In PowerShell use `$env:LEAN_NUM_THREADS = "1"`. Run the checks in order on a machine with adequate memory.

## 2. Build, audit and replay

```text
python -X utf8 -u symmetric/verify/check.py --fresh
```

Expect the last line `Paper 03 checks passed.` The driver checks the source and import inventory, builds the project, audits the declarations and their dependencies, runs the tests below and replays the imports of `PolarHeat` with Lean's kernel in a fresh environment. Omit `--fresh` to skip that last replay. Section 4 replays the reader module too.

| Check | Expected result |
| --- | --- |
| Project inventory, including the umbrella | 3,998 modules, 24,865 declarations, 18,968 theorem entries |
| Axiom walk from the project | 101,700 reachable constants, only `propext`, `Classical.choice` and `Quot.sound` |
| Individual axiom checks | 1,320 project declarations and 196 reader theorems |
| [Statement inventory](https://github.com/chcaru/heat-kernel-monotonicity/blob/d88f91ad8838a7aa5eb24b8310699d0a93ff367c/symmetric/verify/statement-scope.tsv) | 1,679 rows for 17 public statements, 98 [source hashes](https://github.com/chcaru/heat-kernel-monotonicity/blob/d88f91ad8838a7aa5eb24b8310699d0a93ff367c/symmetric/verify/statement-sources.sha256) |
| [Compiled proof routes](https://github.com/chcaru/heat-kernel-monotonicity/blob/d88f91ad8838a7aa5eb24b8310699d0a93ff367c/symmetric/verify/reader-routes.tsv) | 415 direct references and 150 selected longer paths from the reader theorems |
| Additional dependency checks | 3,470 distinct verified dependencies in `Dependencies.lean` |

The project count includes generated and private declarations. Adding the reader gives 19,166 theorem entries with 19,035 distinct names. The traversal checks that the repeated entries agree in both type and proof. These figures describe the compiled project. They do not count mathematical results.

The 19 examples in `ReviewClaims.lean` include three complete proposed types, each checked by supplying the compiled theorem with all arguments exposed. In a temporary copy, changing an allowed covering degree and replacing injectivity by surjectivity must cause four specific type errors. Four further controls check detection of a changed statement reference, an omitted proof reference, a wrong repetition count and a definition allowing time zero. The older conditional statements serve as controls for the detection of extra hypotheses.

After the main driver finishes, run the [30 geometry checks](https://github.com/chcaru/heat-kernel-monotonicity/blob/classification-v2.0/symmetric/verify/ReviewModels.lean) from `symmetric/lean`.

```text
lake env lean ../verify/ReviewModels.lean
```

They compare the curvature and Hessian formulas in charts, the product splitting criterion, the root and multiplicity data behind Table 1, the quotient fibers, the off-cut coefficient and the oriented three-plane model. In that model, changing the frame by an element of SO(3) preserves orientation. For the unit convention in the paper a rotation through angle π has length one in a single coordinate plane. The geometry checks and the checks of proposed types use the same Lean environment as the proof.

The [two worked examples](https://github.com/chcaru/heat-kernel-monotonicity/blob/classification-v2.0/symmetric/verify/ReviewApplications.lean) use these results with ordinary Riemannian volume. Run them in the same directory.

```text
lake env lean ../verify/ReviewApplications.lean
```

* `Paper03Use.ordinary` proves that a time which works at one pole works at every pole. The choice of pole can therefore depend on the time. If the resulting set of times is infinite, strict decrease holds at every pole and positive time.
* `Paper03Use.quotient` constructs the kernel on the metric quotient by an arbitrary full lattice. It proves the orthogonal sum criterion and extracts the positive endpoint derivative along one fixed segment in the excluded cases.

Both examples print the same three axioms listed above. They apply the compiled results and are separate from the 196 reader theorems.

To inspect the Lean stages of the main driver separately, change to `symmetric/lean` and run

```text
lake build
lake env lean Audit.lean
lake env lean -o .lake/build/lib/lean/ClassificationStatement.olean ClassificationStatement.lean
lake env lean ../verify/ReviewClaims.lean
lake env lean StatementAudit.lean
lake env lean Dependencies.lean
lake env leanchecker --fresh --verbose PolarHeat
```

The Python driver also compares the reports with the committed inventories and exercises the controls. For the arithmetic alone, run these commands from the archive root.

```text
python -X utf8 verify/check_classification.py
python -X utf8 verify/audit_classification.py
python -X utf8 verify/check_global.py
python -X utf8 symmetric/exceptional.py
python -X utf8 symmetric/exceptional.py --orbits
python -X utf8 symmetric/verify/cross_terms.py
```

The first two use different constructions of the exceptional data. The second also evaluates the B₃ correction. The global program tests 30 acute triangles and 24,322 cut configurations in 9,867 weighted binary spaces, including 6,082 cases with additional nearest lifts. The next two compare regenerated E₆, E₇ and E₈ data with the Lean files. The last checks the cross terms in the B₃ transport calculation. Finite tests supplement the general proofs.

## 3. Rebuild the preprint

```text
python -X utf8 symmetric/verify/paper.py
```

The driver runs three isolated pdfLaTeX passes with shell escape disabled. It checks log diagnostics, metadata, page bounds, internal destinations, the set of external URLs and the cited proof revision. It compares the [claim index](https://github.com/chcaru/heat-kernel-monotonicity/blob/classification-v2.0/symmetric/CLAIMS.md) with the 16 numbered results in the release PDF and the locations of all 196 reader theorems. It does not contact the linked sites. Use `--identical` to require identical bytes. The release run used pdfTeX 1.40.28 from MiKTeX 25.12, Python 3.12.10, PyMuPDF 1.27.2.3 and SymPy 1.14.0. Other TeX installations and fonts can change the bytes.

The release PDF has 25 pages, 134 internal links and 27 distinct external destinations. Its SHA-256 is `27ed2170b81dad40f5804b511f197e242cd4ed85eabdab3590060c8cdf1c4dfa`.

## 4. Additional kernel implementations

For the additional kernel implementations use Cargo, a Rust toolchain, Git and elan. Build the pinned tools in an empty sibling directory. Run these commands from the archive root, one line at a time.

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

Return to the archive root. Choose an output directory that does not yet exist.

```text
python -X utf8 -u symmetric/verify/check_external_kernels.py --tools ../heat-tools --output ../paper03-replay --jobs 2 --sequential
```

The driver checks Git revisions and tracked tool sources. It expects binaries built from those sources. Use a new output directory on every run. With `--sequential`, the full replays finish before the export. Use `--jobs 1` to limit Nanoda to a single worker.

The driver recompiles the reader separately. Lean's `leanchecker` and Lean4Lean replay the full import graph of the project and that reader, including unused imports. The recorded Lean4Lean run checked 468,370 declarations.

The export through lean4export follows logical dependencies. The project and 201 reader declarations supply 25,055 entries for export after excluding 11 generated runtime companions. The exported dependency closure contains 102,740 distinct constants. The exporter checks that each excluded runtime companion has a corresponding logical definition and that none is referenced in the export. Nanoda, written in Rust, checks the exported terms. Both Lean4Lean and Nanoda must identify all 1,502 selected theorems and 14 selected definitions. Nanoda must report only the same three axioms. It must also reject each of 14 separate copies in which one specified reader proof has been replaced by its proposition.

## 5. Check the exported dependencies

From the archive root, after §4, run the [export audit](https://github.com/chcaru/heat-kernel-monotonicity/blob/classification-v2.0/symmetric/verify/audit_export.py) with ordinary Python. It reads the exported expressions directly and requires no further packages.

```text
python -X utf8 symmetric/verify/audit_export.py ../paper03-replay/HeatStatements.ndjson
```

The audit reconstructs each selected axiom closure, the statement inventories and the dependency paths. It compares a SHA-256 digest of 141,966 local references from 23,625 proof and definition bodies. For a row-by-row comparison, also capture the output of `lake env lean StatementAudit.lean` from `symmetric/lean` as UTF-8 text and pass that file to the command above with `--lean-report`.

### Comparing declaration counts

* Removing 131 repeated theorem entries and 11 runtime companions from the 24,865 project declarations leaves 24,723 distinct logical declarations. The 201 reader declarations bring this to 24,924.
* From the project alone the exported expressions reach 101,689 constants, matching the project walk after removing the 11 helpers. The reader adds 201 declarations and one library theorem, `Matrix.finiteDimensional`.
* The exporter also includes 849 further recursors for inductive types, bringing the total to 102,740. The full import replays cover additional library material.

The script follows references to constants. Nanoda checks types. The script does not attempt to implement a kernel.

These checks test the formal declarations. The implementations share some inputs and conventions. Assessing how the definitions correspond to the mathematics and reviewing the written arguments remain separate tasks. This AI-generated preprint has not undergone independent peer review.
