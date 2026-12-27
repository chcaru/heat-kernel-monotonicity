# Companion catalogue

Start with [the seven geodesic monotonicity papers](../SUBMISSION.md).
For the rest of the collection, extract `heat-kernel-catalogue.zip`
and open `index.html`. Search by topic, filename or words from an
abstract. Each entry links to its PDF, TeX source and any accompanying
proof notes. Bookmark a paper by adding its filename stem to the URL,
for example `index.html#su-projections`. Search, links within the
archive and form fields work offline. If copying is blocked, the
page selects the text for manual copying. The text files in `fields/`
also work without JavaScript. Open `proof.html` for a walkthrough of the
SU(n) proof, exact Lean excerpts and the SU(4) example at six times.
Run `python submission/check_profile.py` to verify the sample data.

The numbering is for navigation. All 57 PDFs and their sources remain
in `paper/`. The [inventory](INVENTORY.md) gives page counts and
the [research guide](../PAPERS.md) gives the longer mathematical review.
The 45 draft forms are working material for the author. Check overlap and
the current literature before deciding which questions merit separate
submissions. No priority or peer review is claimed.

## Reading order

| Numbers | Focus | Where to start |
|---|---|---|
| 01–07 | Geodesic decrease | [01](../paper/su-projections.pdf) for the winding bound, [02](../paper/su-n-heat-kernel.pdf) for the SU(n) dichotomy, [06](../paper/short-rises.pdf) for simultaneous intervals. |
| 08–14 | Heat and bridges | [08](../paper/time-concavity.pdf) for the shift and cut locus, [09](../paper/bridge-covariance.pdf) and [10](../paper/character-ratios.pdf) for the two comparisons. Read [14](../paper/cutoff.pdf) independently for the cutoff profiles. |
| 15–21 | Circle heat and zeros | Read [17](../paper/zero-contraction.pdf) before [18](../paper/cyclic-order.pdf). Check the strict minor results together in [19](../paper/winding-tp.pdf) and [20](../paper/strict-hurwitz.pdf). |
| 22–27 | Winding laws | [22](../paper/winding-averages.pdf) uses adjacent pairs to test beta scale mixtures. [27](../paper/cut-expansion.pdf) treats convergence at the cut uniformly in degree. |
| 28–34 | Centers and moving points | Read [34](../paper/su-times.pdf) with [33](../paper/su-critical.pdf) and the [finite-degree paper](../paper/su-motion.pdf). Their quantifiers differ from those in 01. |
| 35–40 | Four-point inequalities | Compare [35](../paper/rank-one.pdf) with [36](../paper/price-products.pdf) before separating the rank-one argument. The short- and large-time theorems have different hypotheses. [39](../paper/price-su3.pdf) covers every time on SU(3). |
| 41–45 | Grassmannians and spheres | [42](../paper/moving-zeros.pdf) settles the two-plane case discussed in [41](../paper/heat-profiles.pdf). The time comparison in [44](../paper/antipodal.pdf) differs from the spatial conclusion of 05. |
| 46–57 | Earlier or supporting work | These twelve papers have abstracts and pairing notes. The catalogue omits separate forms because of shared arguments, inclusion in later work or superseded claims. |

Two distinctions matter for review.

* At the first projection the mean bound in 01 holds in **every**
  degree at least four and at **every** positive time. The strict
  motion of two points as time varies is a different assertion. It is
  proved in [51](../paper/su-motion.pdf) for degrees 4–12 and in
  [34](../paper/su-times.pdf) for all sufficiently large degrees,
  with no explicit threshold. An intermediate range may remain.
* In [08](../paper/time-concavity.pdf) check the [two-scale
  calculation](../results/time-concavity.md) at the cut. The full
  power uses the larger shift specified there when $c>h$. The
  optimal shift for concavity alone need not give the stated bound
  for the full power.

## Evidence

The detailed mathematical check concentrates on 01–07. The
[formal scope](../lean/README.md#scope-boundary) lists results outside
Lean. The build and PDF checks apply to all 57. The numerical reports
include both rigorous finite enclosures and exploratory tests. The
[results](../results/) and the script headers state what a given
calculation checks. Repeating a calculation tests reproducibility.
It cannot establish the reductions, analytic tails or novelty by itself.

The [additional suite](run_companion_checks.py) lists 75 commands.
For example, the [matrix test](../verify/check_price_su3.py) enters
the SU(3) proof, while the [spectral samples](../verify/check_rank_one.py)
illustrate an analytic argument. The earlier exploratory PyTorch scan
is outside both suites. The [main suite](../verify/run_paper_checks.py)
runs 80 commands, including the [SU(4) exterior-power check](../verify/check_su4_pieri.py),
the [calculations for tori](../results/flat-surfaces.md) and three proofs
of the [spherical comparisons](../results/isolated.md#subgroups-of-coordinate-antipodes).
The [short transcripts](verification/README.md) explain how the
independent checks relate to the proofs.

## Form fields

Titles, author names and abstracts come from the TeX sources. We use
plain-text mathematical symbols in the forms. The suggested URL slugs
are unique within this collection. Their availability on alphaXiv has
not been reserved. Editorial comments and reader questions stay out of
the forms.

The proposed byline is Chris Caruso. Use the
[alphaXiv AI Track](https://www.alphaxiv.org/docs/submission-policy)
and check the [metadata requirements](https://www.alphaxiv.org/docs/mcp).
The draft disclosures treat selection of the main problem as mixed in
01–07 and attribute the follow-on problems in 08–45 to AI. All drafts
attribute literature work, experiments, analysis and writing to AI.
The listed tool is GPT-6.3 in Codex. Check each entry against the actual
contributions and complete tool history, including earlier work. Confirm
the byline, attribution, rights, consent, originality and any previous
versions before submission. The builder neither signs an agreement nor
publishes a paper.

## Local build

Use Python 3.12 in a full, clean checkout. Run from the repository
root. For a catalogue without execution logs omit both log options
and the two commands that generate them. Use new paths for outputs.

```text
python -m pip install -r verify/requirements-papers.txt
python submission/prepare_catalogue.py
python verify/run_paper_checks.py --full --jobs 3 --output ../heat-checks
python submission/run_companion_checks.py --jobs 3 --output ../other-checks
python submission/prepare_catalogue.py --lead-logs ../heat-checks --logs ../other-checks --output output/pdf/research-catalogue
python submission/check_packet.py output/pdf/research-catalogue/heat-kernel-catalogue.zip --git .
```

Reuse the complete outputs of the seven-paper checks if the revision
passes the builder's checks. The catalogue includes the tracked tree
at the revision in `START-HERE.txt`, the local index, generated forms,
a manifest and any supplied reports. Each report records interpreter
and package versions, script hashes, return codes and log hashes.
The [archive checker](check_packet.py) uses the Python standard library.
Omit `--git .` when the repository is unavailable. For an independent
integrity check obtain the ZIP digest separately from its sender.
