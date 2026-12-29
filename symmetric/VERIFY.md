# Reproducing paper 03

**Geodesic heat kernel monotonicity on compact symmetric spaces**

Chris Caruso · December 2026 · v1.0

[Paper](https://github.com/chcaru/heat-kernel-monotonicity/releases/download/classification-v1.0/03-classification.pdf) · [Reader statements](https://github.com/chcaru/heat-kernel-monotonicity/blob/6a06407e36956850e4ac4c61eac5025c4249815b/symmetric/lean/ClassificationStatement.lean) · [Hypotheses](https://github.com/chcaru/heat-kernel-monotonicity/blob/classification-v1.0/symmetric/HYPOTHESES.md)

Read the statements before interpreting any counts. **The flat-torus theorem is verified for arbitrary full lattices. The result for general symmetric spaces is conditional.** The geometric structures, analytic data and local face hypotheses in `symmetric/HYPOTHESES.md` are genuine mathematical obligations. The written proof in the PDF uses classical Riemannian geometry and heat analysis. The kernel checks do not establish those inputs for all manifolds or verify every line of the manuscript.

The immutable [proof and test source revision](https://github.com/chcaru/heat-kernel-monotonicity/tree/6a06407e36956850e4ac4c61eac5025c4249815b) is `6a06407e36956850e4ac4c61eac5025c4249815b`. Use the **classification-v1.0** tag or focused source archive for the matching preprint and this guide. The numbered SU preprints and their Lean project are independent of these commands.

## 1. Prepare the environment

Use a fresh directory. Verify `SHA256SUMS` beside the assets using `sha256sum -c SHA256SUMS` or compare the output of PowerShell `Get-FileHash`. Unpack the focused ZIP. Start in its root, the directory containing `symmetric/` and `verify/`. The full repository at the release tag has the same paths.

The archive includes a per-file inventory in `SOURCE.json`. Run `python symmetric/verify/bundle.py --check` from its unpacked root to compare each source file. From a complete Git checkout, `python symmetric/verify/bundle.py --revision classification-v1.0 --out ../paper03-assets` regenerates the four assets in a new directory directly from committed blobs.

Install Git, elan, Python 3.12 and pdfLaTeX. The TeX source uses amsart, geometry, amsmath, amsthm, amssymb, mathtools, booktabs, microtype and hyperref. Use a Python virtual environment if desired. Only the document check imports PyMuPDF. The exact arithmetic audit needs SymPy.

```text
python -m pip install -r symmetric/verify/requirements.txt
cd symmetric/lean
lake exe cache get
cd ../..
```

The toolchain file selects Lean 4.32.2. The Lake manifest fixes mathlib at `905b95818eb32af7874a58b427f50c1711a5e96c` and records the transitive Git dependencies. Use those revisions. The ZIP includes the project sources, dependency specifications and tests. Elan, Lake and pip fetch external dependencies. No local build cache is distributed. The initial build requires several GB of disk and RAM. To limit concurrent builds set `LEAN_NUM_THREADS` in the environment, for example to 5.

## 2. Build and audit

```text
python -X utf8 symmetric/verify/check.py --fresh
```

The script checks the import inventory, scans for proof bypasses, builds the project, runs the axiom walk, checks the three reader statements and 17 transitive dependencies, runs the exact scripts and requests an empty-environment Lean replay. Omit `--fresh` to skip that last replay. To run only the Lean steps, change to `symmetric/lean` and run

```text
lake build
lake env lean Audit.lean
lake env lean ClassificationStatement.lean
lake env lean Dependencies.lean
lake env leanchecker --fresh --verbose PolarHeat
```

The audit starts at **587 project modules** including the umbrella, **6,971 declarations** and **4,823 theorem entries**. Generated and private declarations are included. The walk visits 66,587 constants. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`. Reader statements and audit utilities are outside that project count. The counts measure the compiled project, including intermediate results. They do not count distinct mathematical claims.

Run just the arithmetic checks from the archive root with

```text
python verify/check_classification.py
python verify/audit_classification.py
python verify/check_global.py
python symmetric/exceptional.py
python symmetric/exceptional.py --orbits
```

The first two use different constructions of the exceptional data. The second also evaluates the B₃ correction. The global program samples 30 acute triangles and 24,322 cut configurations in 9,867 weighted binary spaces, including 6,082 cases with additional nearest lifts. The last two commands compare regenerated E₆, E₇ and E₈ data with the Lean files. Finite samples cannot establish the quantified classification.

## 3. Rebuild the preprint

```text
python -X utf8 symmetric/verify/paper.py
```

The driver runs three isolated pdfLaTeX passes with shell escape disabled. It checks log diagnostics, metadata, page bounds, internal destinations, external link targets and the cited proof revision. To insist on the released bytes, add `--identical`. The reference run used pdfTeX 1.40.28 from MiKTeX 25.12, Python 3.12.10, PyMuPDF 1.27.2.3 and SymPy 1.14.0. Different TeX distributions and fonts can change the PDF bytes. The release PDF has 24 pages. Its SHA-256 is `1f5fbd042c83e388cf0ad359e4bf60c838a7ea5fa0bc87a1367b6e3eff681cf8`.

## 4. Optional independent implementations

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
python -X utf8 -u symmetric/verify/check_external_kernels.py --tools ../heat-tools --output ../paper03-replay
```

The driver verifies the Git revisions and tracked tool sources. It expects binaries built from those sources. It compiles the reader separately, replays the complete import graph including that reader through Lean and Lean4Lean, and checks an export through Nanoda. The two full replays include unused imported material. The export instead starts with 6,976 logical roots, including seven reader declarations. It excludes two generated runtime companions and checks that no exported declaration depends on them. The recorded export has 67,326 declarations including dependencies. The Rust checker must also reject a separate copy with a deliberately ill-typed proof of `ClassificationStatement.torus`. Use `--jobs 1` for single-threaded Nanoda.

Different kernels can share implementation assumptions. These runs test the terms and the declared dependencies. Mathematical review of the definitions, their applicability and the written proof is still necessary.
