"""Build the separate author catalogue. See submission/RELATED.md.

The catalogue contains an unmodified copy of the tracked tree, including
the 57 PDFs. It adds a local HTML index and draft fields for 45 papers.
No PDF is modified and no account or network operation is performed.
"""
from __future__ import annotations

import argparse
from html import escape
import json
from pathlib import Path
import re
import sys

from related import EXTRA, RELATED
from run_companion_checks import CHECKS

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verify"))
import prepare_alphaxiv as main  # noqa: E402

LEAD = {
    "su-projections": "Start here for the winding inequality, the sign of the slope and "
    "the formal passage to a minimizing geodesic. See the scope in Appendix F.",
    "su-n-heat-kernel": "Read after 01. Lead with the SU(n) classification and the central "
    "transition. Lean covers the SU(n) dichotomy. The transition uses separate checks.",
    "classification": "The hypothesis is infinitely many distinct times. Check both the "
    "flat splitting and the translations that couple several factors.",
    "flat-surfaces": "All closed flat surfaces are covered. Check the irreducible action "
    "in Corollary 1.5 and independent changes of sign in Theorem 1.6 separately. "
    "Review the duality argument in §16 and the cut and projection tests in §§20–23.",
    "isolated": "Start with the single good time on three spheres. Theorem 1.3 treats "
    "arbitrary subgroups at common radius or common dimension at least two. Check "
    "the three tied lifts in §15 and both tests in Lemma 14.1.",
    "short-rises": "Compare the fixed-ray quantifier with 01. Check the common intervals, "
    "the diagonal convergence test and the separate SU(4) certificates.",
    "psp3": "Check §§9–11 for all six adjoint cases. The early-time radial estimate "
    "and the integer and interval calculations serve different ranges.",
}
WITH = {
    "su-mean": "The first-foot result is contained in 01.",
    "su-feet": "The uniform central-edge paper 01 incorporates the higher projections.",
    "su-winding": "Use with 01 and 02 to review the winding determinant.",
    "su-phase": "Review the phase estimate alongside the conditional means in 01.",
    "su-neighbors": "Compare the determinant proof with 01 and the group argument in 02.",
    "su-motion": "Read with su-times for the finite range 4–12 and with 01 for the "
    "sign at the projection. The all-degree mean theorem does not imply motion at all degrees.",
    "su-uniform": "Use the combined group manuscript 02 for the central transition.",
    "higher-su": "Earlier case analysis. The combined proofs in 01 and 02 cover these degrees.",
    "su-fixed": "Read with 01 and 02. The later uniform proof supersedes the split by degree.",
    "exceptional": "Read the alcove proofs with 03 and the single-time flat results with 04. "
    "The dual checkerboard calculation is also given in 04.",
    "price-groups": "Review with price-quotients, retaining explicit estimates for simple groups.",
    "su-peaks": "Review with su-linear. Check which refined asymptotics require a separate appendix.",
}
GROUP = "Geodesic decrease"
SUPPORT = "Companion drafts"


def records():
    main.require(list(LEAD) == list(main.PAPERS) and set(WITH) == set(main.TOGETHER),
                 "catalogue grouping")
    groups = {GROUP: [], **{title: [] for title in RELATED}, SUPPORT: []}
    forms = main.metadata(False)
    notes = {**LEAD, **WITH}
    groups[GROUP].extend(LEAD)
    for title, entries in RELATED.items():
        for stem, contribution, note in entries:
            main.require(stem not in forms and stem not in WITH, stem)
            groups[title].append(stem)
            notes[stem] = note
            long_title = main.source_title(main.PAPER / (stem + ".tex"))
            slug = re.sub("[^a-z0-9]+", "-", long_title.lower()).strip("-")
            forms[stem] = main.author_form(
                stem, slug, contribution + " Drafted the manuscript and prepared the "
                "computational checks.", idea="ai", extra=EXTRA,
            )
    groups[SUPPORT].extend(WITH)
    main.require(len(forms) == 45 and len(notes) == 57, "catalogue counts")
    main.require(set(notes) == {p.stem for p in main.PAPER.glob("*.pdf")}, "catalogue inventory")
    for key in ("title", "url_slug"):
        main.require(len({item[key] for item in forms.values()}) == len(forms), f"duplicate {key}")
    return groups, forms, notes


def render(head, files, groups, forms, notes, report):
    body = main.template_text(files, "catalogue.html.in")
    nav, sections = [], []
    pages = 0
    links = set()
    number = 0
    for i, (title, entries) in enumerate(groups.items(), 1):
        key = f"topic{i}"
        intro = ""
        if title == GROUP:
            intro = "The seven lead manuscripts. The numbering matches the submission guide."
        if title == SUPPORT:
            intro = "Twelve earlier or overlapping drafts. See the pairing notes before " \
                    "considering separate publication. No standalone forms are supplied here."
        if title == "Heat and bridges":
            intro = "Papers 08–45 explore related questions. The notes identify " \
                    "related arguments, dependencies and possible combinations for review."
        nav.append(f'<a href="#{key}"><span>{len(entries)}</span> {escape(title)}</a>')
        items = [f'<section class="group" id="{key}"><h2>{escape(title)}</h2>']
        if intro:
            items.append(f'<p class="context">{intro}</p>')
        for stem in entries:
            number += 1
            n = f"{number:02d}"
            tag = "p" + n
            tex = main.PAPER / f"{stem}.tex"
            name = main.source_title(tex)
            count, _ = main.inspect(tex.with_suffix(".pdf"), links, render=False, expected_title=name)
            pages += count
            pdf = f"paper/{stem}.pdf"
            refs = [
                f'<a class="pdf" href="{pdf}" target="_blank" rel="noreferrer">Open PDF ↗</a>',
                f'<a href="paper/{stem}.tex">TeX</a>',
            ]
            if f"results/{stem}.md" in files:
                refs.append(f'<a href="results/{stem}.md">Proof notes</a>')
            elif title == GROUP:
                refs.append('<a href="SUBMISSION.md">Proof guide</a>')
            if stem in forms:
                form = forms[stem]
                main.require(form["title"] == name, stem)
                stemkey = f"fields/{n}-{stem}"
                files[stemkey + ".txt"] = main.copy_text(form)
                files[stemkey + ".json"] = (
                    json.dumps(form, ensure_ascii=False, indent=2) + "\n"
                ).encode("utf-8")
                refs.extend([f'<a href="{stemkey}.txt">Text form</a>',
                             f'<a href="{stemkey}.json">JSON</a>'])
                button, more = main.field_controls(tag, n, form)
                refs.append(button)
            else:
                abstract = main.plain_abstract(tex, EXTRA, citations={"C": "[1]"})
                more = f'<p class="abstract">{escape(abstract)}</p>'
            items.append(f"""<details id="{stem}" data-key="{n} {stem}">
 <summary><span class="id">{n}</span>
 <span class="title"><span id="{tag}-title">{escape(name)}</span>
 <small>{count} pages</small></span></summary>
 <div class="entry">
  <div class="flex">{' '.join(refs)}</div>
  <p class="context">{escape(notes[stem])}</p>
  {more}
  <a class="return" href="#top">Back to catalogue ↑</a>
 </div>
</details>""")
        sections.append("\n".join([*items, "</section>"]))
    main.require(pages == 867 and number == 57, "page and paper totals")
    main.history(links)
    for name, text in (
        ("PAGES", str(pages)), ("HEAD", head), ("REPORT", report),
        ("GROUPS", "\n".join(sections)), ("NAV", "\n".join(nav)),
    ):
        tag = f"@@{name}@@"
        main.require(body.count(tag) == 1, tag)
        body = body.replace(tag, text)
    return body.encode("utf-8")


def build(out: Path, logs: Path | None, lead_logs: Path | None):
    main.require(not out.exists(), "choose a new catalogue folder")
    groups, forms, notes = records()
    head, files = main.sources()
    original = files.copy()
    reports = []
    for folder, label, programs in ((lead_logs, "lead", None), (logs, "related", CHECKS)):
        if folder is None:
            continue
        data = main.collect_logs(folder, files, companions=programs)
        for path, content in data.items():
            files[path.replace("checks/", f"checks/{label}/", 1)] = content
        reports.append(f'<a href="checks/{label}/report.json">{len(data)-1} {label} checks</a>')
    report = ("Numerical reports include " + " and ".join(reports) + ".") if reports else ""
    files["proof.html"] = main.proof_guide(original, head, catalogue=True)
    files["index.html"] = render(head, files, groups, forms, notes, report)
    files["START-HERE.txt"] = (
        "Heat kernel papers | Local author catalogue\n\n"
        "Extract this ZIP. Open index.html and search by topic, title or file.\n"
        "Open proof.html for the SU(n) proof guide and the example in degree four.\n"
        "01–07 correspond to the seven-paper submission guide.\n"
        "08–45 are other research drafts with proposed fields.\n"
        "46–57 are related drafts to read alongside the indicated papers.\n"
        "The numbers are for navigation. Review one paper at a time.\n"
        "No files have been submitted by the catalogue builder.\n\n"
        "See submission/RELATED.md for assumptions and proof coverage.\n"
        "Use SUBMISSION.md for the main theorem and verification guide.\n"
        "The tracked tree is included at revision " + head + ".\n"
        "SHA256SUMS covers all uncompressed entries except itself.\n"
    ).encode("utf-8")
    main.require(all(files[k] == v for k, v in original.items()), "changed source files")
    files["SHA256SUMS"] = main.checksums(files)
    main.check_index(files, len(forms))
    archive = "heat-kernel-catalogue.zip"
    files[archive] = main.zipped(files)
    files["SHA256SUMS.all"] = main.checksums(files)
    out.mkdir(parents=True)
    for name, blob in files.items():
        path = out / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as handle:
            handle.write(blob)
        main.require(path.read_bytes() == blob, name)
    print(f"Packaged {len(notes)} PDFs, {len(forms)} sets of forms and {len(original)} source files.")
    print(f"{main.digest(files[archive])}  {out / archive}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="new local directory for the catalogue")
    parser.add_argument("--logs", type=Path, help="complete run_companion_checks.py output")
    parser.add_argument("--lead-logs", type=Path, help="complete run_paper_checks.py --full output")
    args = parser.parse_args()
    if args.output:
        build(args.output.resolve(), args.logs, args.lead_logs)
    elif args.logs or args.lead_logs:
        parser.error("use --output to package logs")
    else:
        records()
        print("Checked the catalogue of 57 papers, 45 sets of draft fields and 12 companions.")
