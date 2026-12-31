"""Rebuild paper 03 and check the PDF, internal references and source links."""
from __future__ import annotations

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import pymupdf

PROJECT = Path(__file__).resolve().parents[1]
PAPER = PROJECT / "paper"
TITLE = "Geodesic heat kernel monotonicity on compact symmetric spaces"
PIN = "d88f91ad8838a7aa5eb24b8310699d0a93ff367c"
REPO = "https://github.com/chcaru/heat-kernel-monotonicity"


def require(test, description):
    if not test:
        raise SystemExit(description)


def targets():
    arxiv = ["1003.2992", "1607.05152", "2502.08212", "2611.08751",
             "math/0605700", "math/0609627", "math/0703521"]
    doi = ["10.1007/s00208-021-02185-8", "10.1007/s13163-021-00417-8", "10.1090/tran/9463",
           "10.83249/0gr7-jn24", "10.83249/73f0-a712"]
    sources = ["symmetric/lean/ClassificationStatement.lean", "symmetric/STATEMENTS.md",
               "symmetric/MANIFOLD.md", "symmetric/verify/check.py", "symmetric/verify/ReviewClaims.lean",
               "verify/check_classification.py", "verify/audit_classification.py", "verify/check_global.py"]
    prior = "78782b816f7dffdc1d1b956597e764970d433aba"
    return {
        *(f"https://arxiv.org/abs/{key}" for key in arxiv),
        *(f"https://doi.org/{key}" for key in doi),
        *(f"{REPO}/blob/{PIN}/{name}" for name in sources),
        *(f"{REPO}/blob/{prior}/paper/{name}.pdf" for name in ("antipodal", "exceptional", "heat-profiles")),
        f"{REPO}/blob/242e0a73627bc29e98c58efbe1873ab956c7f6c8/paper/isolated.pdf",
        "https://people.mpim-bonn.mpg.de/hwbllmnn/archiv/sym.pdf",
        f"{REPO}/tree/{PIN}", f"{REPO}/releases/tag/classification-v2.0"
    }


def check_index(doc):
    """Keep the links between the release PDF, statement index and reader in sync."""
    rows = (PROJECT / "CLAIMS.md").read_text(encoding="utf-8")
    source = (PROJECT / "lean/ClassificationStatement.lean").read_text(encoding="utf-8")
    links = re.findall(r"\[`(\w+)`\]\(lean/ClassificationStatement\.lean#L(\d+)\)", rows)
    expected = re.findall(r"^#print axioms (\w+)$", source, re.M)
    require(len(links) == len(set(expected)) == 196 and
            sorted(name for name, _ in links) == sorted(expected), "Reader index changed")
    lines = source.splitlines()
    for name, line in links:
        require(lines[int(line) - 1].split()[:2] == ["theorem", name], f"Check link for {name}")
    refs = re.findall(r"\[([\w]+ [\dA]+\.\d+)\]\(paper/classification\.pdf#page=(\d+)\)", rows)
    results = [(title, str(p.number + 1)) for p in doc for title in re.findall(
        r"^((?:Theorem|Lemma|Corollary|Proposition) [\dA]+\.\d+)\.", p.get_text(), re.M)]
    require(len(results) == 16 and refs == results, "Check numbered results and page references")
    print("Checked all 16 numbered results and 196 Lean links in CLAIMS.md.")


def inspect(pdf):
    with pymupdf.open(pdf) as doc:
        require(doc.metadata["title"] == TITLE and doc.metadata["author"] == "Chris Caruso",
                "Check the PDF metadata")
        require(not doc.is_repaired and not doc.is_encrypted, "Malformed or encrypted PDF")
        if pdf == PAPER / "classification.pdf":
            check_index(doc)
        external, internal = set(), 0
        text = []
        for page in doc:
            contents = page.get_text()
            text.append(contents)
            require(contents.strip() and "??" not in contents, f"Check page {page.number + 1}")
            for word in page.get_text("words"):
                require(page.rect.contains(pymupdf.Rect(word[:4])), f"Clipped text {word}")
            for link in page.get_links():
                require(page.rect.contains(link["from"]), f"Clipped link {link}")
                if "uri" in link:
                    external.add(link["uri"])
                else:
                    require(0 <= link.get("page", -1) < len(doc), f"Bad cross reference {link}")
                    internal += 1
        txt = " ".join("\n".join(text).split())
        for expected in [PIN, "Theorem 1.1.", "Theorem 1.2.", "Theorem 1.3.", "Lemma 11.1.",
                         "Theorem 12.1.", "OpenAI models working in Codex", "v2.0"]:
            require(expected in txt, f"Missing {expected}")
        # The TeX typewriter font can yield a space in place of the underscore.
        for name in ["from_roots", "from_volume", "from_lattice", "from_face", "from_cancellation"]:
            require(name.replace("_", " ") in txt.replace("_", " "), f"Missing {name}")
        require(external == targets(), f"Unexpected link differences {external ^ targets()}")
        require(internal >= 120, "Check internal link count")
        print(f"{pdf.name} has {len(doc)} pages, {internal} internal links, "
              f"{len(external)} distinct external targets and SHA-256 {digest(pdf)}")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def build(out):
    engine = shutil.which("pdflatex")
    require(engine, "Install pdfLaTeX and the packages in the preamble")
    src = "classification.tex"
    shutil.copyfile(PAPER / src, out / src)
    args = [engine, "-no-shell-escape", "-halt-on-error", "-file-line-error",
            "-interaction=nonstopmode", "-recorder", src]
    version = subprocess.check_output([engine, "--version"])
    if b"MiKTeX" in version:
        args.insert(1, "--disable-installer")
    env = {k: v for k, v in os.environ.items() if k not in {"TEXINPUTS", "TEXMFOUTPUT"}}
    for _ in range(3):
        p = subprocess.run(args, cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(p.returncode == 0, p.stdout.decode("utf8", "replace")[-1800:])
    log = (out / "classification.log").read_text(encoding="utf-8", errors="replace")
    bad = re.findall(r"^.*(?:Warning:|Warning \(|^!|Overfull|Underfull|Missing character:|Error:).*$",
                     log, re.M)
    require(not bad, "\n".join(bad))
    return out / "classification.pdf"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--identical", action="store_true",
                        help="require the released bytes, including engine and font details")
    args = parser.parse_args()
    published = PAPER / "classification.pdf"
    inspect(published)
    with tempfile.TemporaryDirectory(prefix="classification-") as tmp:
        pdf = build(Path(tmp))
        inspect(pdf)
        identical = digest(pdf) == digest(published)
        if args.identical:
            require(identical, "Byte mismatch")
        print("PDFs are byte-identical." if identical else "Different PDF bytes. Compare toolchains.")


if __name__ == "__main__":
    main()
