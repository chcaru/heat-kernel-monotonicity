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
PIN = "6a06407e36956850e4ac4c61eac5025c4249815b"
REPO = "https://github.com/chcaru/heat-kernel-monotonicity"


def require(test, description):
    if not test:
        raise SystemExit(description)


def inspect(pdf):
    with pymupdf.open(pdf) as doc:
        require(doc.metadata["title"] == TITLE and doc.metadata["author"] == "Chris Caruso",
                "Check the PDF metadata")
        require(not doc.is_repaired and not doc.is_encrypted, "Malformed or encrypted PDF")
        external, internal = set(), 0
        text = []
        for page in doc:
            contents = page.get_text()
            text.append(contents)
            require(contents.strip() and "??" not in contents, f"Check page {page.number + 1}")
            for word in page.get_text("words"):
                require(page.rect.contains(pymupdf.Rect(word[:4])), f"Clipped text {word}")
            for link in page.get_links():
                if "uri" in link:
                    external.add(link["uri"])
                else:
                    require(0 <= link.get("page", -1) < len(doc), f"Bad cross reference {link}")
                    internal += 1
        txt = " ".join("\n".join(text).split())
        for expected in [PIN, "Theorem 1.1.", "Theorem 1.3.", "Lemma 11.1.", "Theorem 12.1.",
                         "What remains external.", "OpenAI models working in Codex"]:
            require(expected in txt, f"Missing {expected}")
        for link in ["https://doi.org/10.83249/0gr7-jn24", "https://doi.org/10.83249/73f0-a712",
                     f"{REPO}/tree/{PIN}",
                     f"{REPO}/blob/{PIN}/symmetric/lean/ClassificationStatement.lean",
                     f"{REPO}/blob/{PIN}/symmetric/verify/check.py"]:
            require(link in external, f"Missing link {link}")
        require(len(external) == 21 and internal > 60, "Check link count")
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
