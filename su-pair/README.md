# Heat kernels on classical groups

**Two preprints, version 1.0-rc1 · December 2026 · Chris Caruso**

1. [Heat kernel increase along minimizing geodesics on SU(n) for every n ≥ 4 and every positive time](paper/su-projections.pdf) · [TeX](paper/su-projections.tex)
2. [Geodesic monotonicity of heat kernels on compact classical groups](paper/su-n-heat-kernel.pdf) · [TeX](paper/su-n-heat-kernel.tex) and [central sections](paper/su-center-sections.tex)

Both papers use Haar probability and the full Laplacian. Paper 01 proves the rise using projected edges and winding means. Paper 02 gives a classification and studies critical sets and a central transition. Its Lean verification for high degrees uses 01. Both papers disclose extensive AI involvement. Checks here are internal and cover the statements listed in the [verification map](VERIFY.md).

## Reproduce the results

Start in the directory containing this README. In the repository the directory is `su-pair/`. In an extracted distribution it contains `paper/`, `lean/`, `verify/`, `results/` and `submission/`. The last directory contains Lean problem statements, proofs and their checkers. The three TeX files are sufficient to typeset the two papers. All figures use TikZ.

- For the mathematical specification, read [ReviewQuestions.lean](submission/ReviewQuestions.lean) and [SU4/Question.lean](submission/SU4/Question.lean) first. Follow [the Lean build](lean/README.md) and, optionally, [the three proof-term checks](verify/EXTERNAL.md). All projects and dependencies are pinned by the toolchain file and Lake manifest. Cached packages must match these revisions.
- For the figures, tables and interval computations use [the numerical guide](verify/README.md). For a quick example run the first two commands below in a new Python 3.12 environment. The SU(4) check does not require Lean or TeX.
- To build both papers, also install pdfLaTeX with the AMS classes, AMS math and symbols, geometry, microtype, booktabs, PGF/TikZ and hyperref. The third command runs three passes with shell escape off, reads the logs, checks references, metadata, bookmarks, embedded fonts and links, and renders all pages.

```text
python -m pip install -r verify/requirements-papers.txt
python verify/check_su4_figure.py
python verify/build_papers.py --output ../pair-pdfs
```

Use a new output directory. Add `--match` to check identical bytes on the same TeX installation (MiKTeX 25.12, pdfTeX 1.40.28). Other TeX installations may lay out pages or serialize the PDF differently. No figure files or private repository history are required.

## Version references

- Verification sources for the mathematical results and primary and secondary sign calculations are in revision `2058282b1d0cc6558dff0881da5d05ad6a0d160d`. The complete release includes the manuscript tables they read.
- Paper 01 and its figure checker are in revision `7d2533e8389f7d3bf8e5040f962c613dd0e7b741`. Paper 02 identifies this exact version in its bibliography.
- Earlier versions and overlapping drafts are cited in the papers. The repository home is [chcaru/heat-kernel-monotonicity](https://github.com/chcaru/heat-kernel-monotonicity/). Use the files together from this version, including the result tables. The older files at the top level of a historical checkout have different scope and numbering.

The [existing software license](LICENSE) accompanies the code. No new license is selected for the preprints in this distribution.
