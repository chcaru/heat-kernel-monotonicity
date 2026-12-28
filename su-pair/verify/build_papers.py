"""Build the two preprints in isolation and validate their PDFs.

Run python verify/build_papers.py --output ../pair-pdfs. Add --match
to require byte identity with the PDF in paper/ (same TeX installation).
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

import pymupdf as fitz

ROOT = Path(__file__).resolve().parents[1]
PAPERS = {
    "su-projections": (
        "Heat kernel increase along minimizing geodesics on SU(n) for every n ≥ 4 and every positive time",
        ["su-projections.tex"],
    ),
    "su-n-heat-kernel": (
        "Geodesic monotonicity of heat kernels on compact classical groups",
        ["su-n-heat-kernel.tex", "su-center-sections.tex", "su-lean-guide.tex"],
    ),
}
AUTHOR = "Chris Caruso"


def check(ok, *detail):
    if not ok:
        raise RuntimeError(detail)


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def parse(source, aux):
    cites = [k for m in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", source)
             for k in m.split(",")]
    bib = re.findall(r"\\bibitem\{([^}]+)\}", source)
    check(len(set(bib)) == len(bib), "Duplicate bibliography entry")
    check(set(cites) == set(bib), "Citation mismatch", set(cites) ^ set(bib))
    check(set(re.findall(r"\\bibcite\{([^}]+)\}", aux)) == set(bib), "Unbuilt reference")
    labels = re.findall(r"\\label\{([^}]+)\}", source)
    refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", source)
    check(len(set(labels)) == len(labels), "Duplicate label")
    check(set(refs) <= set(labels), "Unresolved label", set(refs)-set(labels))
    return dict(bibliography=len(bib), citations=len(cites), labels=len(labels), references=len(refs))


def inspect(pdf, title):
    check(pdf.stat().st_size < 50_000_000, "Oversized file", pdf)
    check(pdf.read_bytes()[:5] == b"%PDF-", "Missing PDF header")
    with fitz.open(pdf) as doc:
        check(not doc.needs_pass and not doc.is_repaired and not doc.embfile_count(), "PDF container")
        meta = doc.metadata
        check(meta["title"] == title and meta["author"] == AUTHOR, meta)
        check(len(doc) and all(0 < a[2] <= len(doc) for a in doc.get_toc()), "Bookmark")
        fonts = set()
        external, internal = set(), 0
        for p in doc:
            raw = p.get_text()
            check("??" not in raw and len(raw.strip()) > 80, "Placeholder or empty page", p.number+1)
            check(p.rect.width == 612 and p.rect.height == 792, "Expected Letter paper")
            for x0, y0, x1, y1, *_ in p.get_text("words"):
                check(min(x0, y0, p.rect.width-x1, p.rect.height-y1) >= 36, "Clipping", p.number+1)
            for item in p.get_fonts():
                check(item[2] != "Type3", "Bitmap font", item[3])
                fonts.add(item[0])
            for link in p.get_links():
                if "uri" in link:
                    check(link["uri"].startswith(("https://", "mailto:")), "External link", link)
                    external.add(link["uri"])
                else:
                    check(0 <= link.get("page", -1) < len(doc), "Internal link", link)
                    internal += 1
            # Force the PDF renderer to walk every page and all glyphs.
            p.get_pixmap(matrix=fitz.Matrix(1, 1), alpha=False)
        check(all(doc.extract_font(xref)[3] for xref in fonts), "Unembedded font")
        check(fonts and external and internal, "Missing fonts or links")
        return dict(title=title, author=AUTHOR, pages=len(doc), fonts=len(fonts),
                    bookmarks=len(doc.get_toc()), internal=internal, external=sorted(external))


def build(name, title, sources, path, engine, miktex, match):
    out = path/name
    out.mkdir()
    for src in sources:
        shutil.copyfile(ROOT/"paper"/src, out/src)
    cmd = [engine, "-no-shell-escape", "-file-line-error", "-halt-on-error",
           "-interaction=nonstopmode", "-recorder", name+".tex"]
    if miktex:
        cmd.insert(1, "--disable-installer")
    env = {k: v for k, v in os.environ.items() if k not in {"TEXINPUTS", "TEXMFOUTPUT"}}
    for step in (1, 2, 3):
        with (out/f"pass-{step}.txt").open("wb") as log:
            subprocess.run(cmd, cwd=out, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)

    def read(suffix):
        return (out/(name+suffix)).read_text(encoding="utf8", errors="replace")

    problems = re.findall(
        r"^.*(?:Warning:|Warning \(|^!|Overfull|Underfull|Missing character:|^.*Error:).*$",
        read(".log"), re.M)
    check(not problems, name, problems)
    project_inputs = set()
    for line in read(".fls").splitlines():
        if line.startswith("INPUT "):
            f = (out/line[6:]).resolve()
            if f.suffix == ".tex" and (f.is_relative_to(ROOT) or f.is_relative_to(path)):
                check(f.parent == out, "Unexpected project input", f)
                project_inputs.add(f.name)
    check(project_inputs == set(sources), "Input mismatch", project_inputs)
    source = "\n".join((out/s).read_text(encoding="utf-8") for s in sources)
    result = parse(source, read(".aux"))
    pdf = out/(name+".pdf")
    result.update(inspect(pdf, title))
    result.update(sources={s: digest(out/s) for s in sources}, sha256=digest(pdf), size=pdf.stat().st_size)
    original = ROOT/"paper"/pdf.name
    result["identical"] = original.exists() and digest(original) == result["sha256"]
    check(not match or result["identical"], "PDF differs from supplied copy", pdf.name)
    shutil.copyfile(pdf, path/pdf.name)
    print(name, result["pages"], "pages,", result["bibliography"], "references,",
          result["sha256"], "identical:", result["identical"], flush=True)
    return result


def publication(summary):
    records = json.loads((ROOT/"papers.json").read_text(encoding="utf-8"))
    home = "https://github.com/chcaru/heat-kernel-monotonicity"
    version = "1.0"
    tag = f"su-pair-v{version}"
    check(records["version"] == version and
          records["release"] == f"{home}/releases/tag/{tag}", "Version mismatch")
    proof = records.get("proof_commit")
    if proof is not None:
        check(re.fullmatch("[0-9a-f]{40}", proof), "Expected full proof commit")
        check(records["proof_sources"] == f"{home}/tree/{proof}/su-pair", "Proof location")
    docs = records["papers"]
    check(len(docs) == len(PAPERS) == 2, "Expected two preprints")
    for i, (name, (title, _)) in enumerate(PAPERS.items()):
        row = docs[i]
        check(row["number"] == i+1 and row["title"] == title and row["authors"] == [AUTHOR],
              "Paper identity", name)
        check(row["pdf"] == f"paper/{name}.pdf" and row["tex"] == f"paper/{name}.tex",
              "Source path", name)
        check(row["download"] == f"{home}/releases/download/{tag}/{i+1:02}-{name}.pdf",
              "Release asset", name)
        links = summary["papers"][name]["external"]
        check(docs[1-i]["download"] in links, "Companion link", name)
        trees = [url for url in links if url.startswith(f"{home}/tree/")]
        if proof is not None:
            check(trees == [records["proof_sources"]], "Proof reference", name)
        else:
            check(not trees and records["release"] in links, "Snapshot reference", name)
        tex = (ROOT/row["tex"]).read_text(encoding="utf-8")
        check(r"\date{December 2026, v1.0}" in tex, "Date and version", name)
        abstract = tex.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0]
        plain = " ".join(abstract.split()).replace("$", "").replace("~", " ")
        for old, new in [(r"\SU", "SU"), (r"\SO", "SO"), (r"\Sp", "Sp"),
                         (r"\ge", " ≥ "), (r"\to", " → "), ("t>0", "t > 0"),
                         ("--", "–"), (r"e^{2\pi i/n}I", "exp(2πi/n) I"),
                         (r"\sgn(2j-(n-1))", "sgn(2j − (n − 1))")]:
            plain = plain.replace(old, new)
        check(plain == row["abstract"], "Abstract mismatch", name, plain)
    summary["version"] = version
    summary["proof_commit"] = proof


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--output", required=True, type=Path)
    ap.add_argument("--match", action="store_true")
    args = ap.parse_args()
    dest = args.output.resolve()
    dest.mkdir(parents=True)
    engine = shutil.which("pdflatex")
    check(engine, "pdflatex not found")
    version = subprocess.check_output([engine, "--version"]).decode(errors="replace").splitlines()[0]
    print(version, flush=True)
    summary = {"engine": version, "passes": 3, "papers": {}}
    for name, (title, sources) in PAPERS.items():
        summary["papers"][name] = build(name, title, sources, dest, engine, "MiKTeX" in version, args.match)
    publication(summary)
    # Check the cross-references to fixed locations in the companion.
    a = (dest/"su-projections/su-projections.aux").read_text(encoding="utf-8")
    for label, number in [("thm:main", "1.1"), ("eq:det", "3"), ("eq:haar", "52")]:
        check("\\newlabel{"+label+"}{{"+number+"}" in a, "Companion numbering", label)
    (dest/"build.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
