"""Check PDF integrity and optionally rebuild the TeX papers in isolation.

Run python verify/check_preprints.py [names ...] [--rebuild DIR] [--history].
Omit names for every standalone source. DIR must be a new scratch directory.
Requires PyMuPDF and Pillow, plus pdflatex to rebuild. History checks require
a full Git checkout. No upload, network access or changes to paper/.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess

import pymupdf as pdf
from PIL import Image, ImageOps

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
GITHUB = "https://github.com/chcaru/heat-kernel-monotonicity/"
DIAGNOSTIC = re.compile(
    r"Overfull|Missing character|undefined (?:references|citations)|multiply defined|"
    r"Rerun to get|Token not allowed|destination with the same identifier|"
    r"has been referenced but does not exist|LaTeX (?:Font )?Warning|^! ", re.M
)


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def source_title(tex):
    """Check the byline, disclosure and actual long title, including subtitles."""
    src = tex.read_text(encoding="utf-8")
    require(src.count(r"\begin{abstract}") == src.count(r"\end{abstract}") == 1, "abstract")
    require(re.findall(r"\\author\{([^}]*)\}", src) == ["Chris Caruso"], "source byline")
    require(re.search(r"\bAI\b|artificial intelligence|large language models?", src, re.I),
            "AI disclosure missing")
    require("1234567890abcdef1234567890abcdef12345678" not in src, "placeholder source URL")
    title = re.search(r"\\title(?:\[.*?\])?\s*\{(.*?)\}\s*(?:\\|%)", src, re.S)
    meta = re.search(r"pdftitle\s*=\s*\{(.*?)\}\s*[,}]", src, re.S)
    require(title and meta, "missing long title or PDF title metadata")

    def clean(t):
        t = re.sub(r"\\(?:mathrm|mathbb)\b", "", t)
        return re.sub(r"[^a-zA-Z0-9]", "", t).lower()

    require(clean(title[1]) == clean(meta[1]), "long title differs from PDF title")
    return " ".join(meta[1].split())


def compile_tex(tex, dest, miktex):
    """Start with no auxiliaries, even if a previous local build exists."""
    out = dest / tex.stem
    out.mkdir()
    shutil.copy2(tex, out)
    for extra in re.findall(r"\\input\{([\w-]+\.tex)\}", tex.read_text(encoding="utf-8")):
        shutil.copy2(PAPER / extra, out)
    command = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
               "-file-line-error", "-no-shell-escape", tex.name]
    if miktex:
        command.insert(1, "--disable-installer")
    for _ in range(3):
        proc = subprocess.run(command, cwd=out, capture_output=True, timeout=180)
        require(proc.returncode == 0, proc.stdout[-800:].decode(errors="replace"))
    log = (out / tex.with_suffix(".log").name).read_text(encoding="utf-8", errors="replace")
    problems = [line for line in log.splitlines() if DIAGNOSTIC.search(line)]
    require(not problems, problems[:8])
    return out / tex.with_suffix(".pdf").name


def inspect(path, links, *, render=True, expected_title=None):
    require(path.stat().st_size <= 50_000_000, "PDF exceeds 50 MB")
    with pdf.open(path) as doc:
        require(not doc.needs_pass and not doc.is_repaired and len(doc), "PDF damaged or locked")
        title = doc.metadata.get("title", "").strip()
        require(0 < len(title) <= 500, "missing or excessive title")
        if expected_title is not None:
            require(" ".join(title.split()) == expected_title, f"stale PDF title {title!r}")
        require(doc.metadata.get("author") == "Chris Caruso", "byline metadata")
        toc = doc.get_toc()
        require(toc and all(1 <= entry[2] <= len(doc) for entry in toc), "outline")
        fonts = set()
        signature = sha256()
        signature.update(repr((title, toc)).encode())
        for page in doc:
            i = page.number+1
            text = page.get_text()
            require(len(text.strip()) > 30 and "??" not in text, f"text or reference on p. {i}")
            signature.update(text.encode())
            for xref, ext, kind, *_ in page.get_fonts():
                if xref in fonts:
                    continue
                require(ext != "n/a" and kind != "Type3" and doc.extract_font(xref)[3],
                        f"unembedded or bitmap font on p. {i}")
                fonts.add(xref)
            for link in page.get_links():
                if "uri" in link:
                    uri = link["uri"]
                    require(uri.startswith(("https://", "http://", "mailto:")), f"link {uri}")
                    links.add(uri)
                    signature.update(uri.encode())
                else:
                    require(0 <= link.get("page", -1) < len(doc), f"unresolved link on p. {i}")
                    signature.update(str(link["page"]).encode())
            if render:
                pix = page.get_pixmap(dpi=96, colorspace=pdf.csRGB, alpha=False)
                signature.update(pix.samples_mv)
                image = Image.frombytes("RGB", (pix.width, pix.height), pix.samples).convert("L")
                bounds = ImageOps.invert(image).getbbox()
                require(bounds, f"empty page {i}")
                x, y, w, h = bounds
                require(min(x, y, pix.width-w, pix.height-h) >= 20,
                        f"ink within 15 pt of paper edge on p. {i}")
        require(fonts, "no fonts")
        return len(doc), signature.hexdigest()


def history(links):
    refs = set()
    for url in links:
        if not url.startswith(GITHUB):
            continue
        match = re.fullmatch(r"(?:blob|tree)/([0-9a-f]{7,40}|main)/([^#?]+)(?:[?#].*)?",
                             url[len(GITHUB):])
        if match:
            ref, path = match.groups()
            refs.add(f"{'HEAD' if ref == 'main' else ref}:{path}")
        else:
            require(url == GITHUB, f"unrecognized repository link {url}")
    if refs:
        proc = subprocess.run(["git", "cat-file", "--batch-check"], cwd=ROOT,
                              text=True, input="\n".join(sorted(refs))+"\n",
                              capture_output=True, check=True)
        bad = [line for line in proc.stdout.splitlines() if line.endswith(" missing")]
        require(len(proc.stdout.splitlines()) == len(refs) and not bad, f"missing {bad}")
    print(f"{len(refs)} distinct repository revision/path pairs resolved")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("names", nargs="*", help="standalone TeX stems in paper/")
    parser.add_argument("--rebuild", type=Path, help="new scratch directory for isolated builds")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--compare", action="store_true",
                        help="also compare text, outlines, links and all rendered pages with paper/")
    parser.add_argument("--history", action="store_true", help="check GitHub blob links in local Git")
    args = parser.parse_args()
    sources = {p.stem: p for p in sorted(PAPER.glob("*.tex"))
               if r"\documentclass" in p.read_text(encoding="utf-8")}
    if set(args.names)-sources.keys():
        parser.error(f"unknown manuscripts {set(args.names)-sources.keys()}")
    if not args.names:
        require(set(sources) == {p.stem for p in PAPER.glob("*.pdf")}, "TeX/PDF inventory")
    selected = [sources[name] for name in (args.names or sources)]
    if args.compare and not args.rebuild:
        parser.error("--compare requires --rebuild")
    failures, links, rebuilt = [], set(), {}
    if args.rebuild:
        dest = args.rebuild.resolve()
        require(not dest.is_relative_to(PAPER), "use a scratch directory outside paper/")
        dest.mkdir(parents=True)
        miktex = b"MiKTeX" in subprocess.check_output(["pdflatex", "--version"])
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            runs = [(p, pool.submit(compile_tex, p, dest, miktex)) for p in selected]
            for tex, run in runs:
                try:
                    rebuilt[tex] = run.result()
                except (ValueError, OSError, subprocess.SubprocessError) as exc:
                    failures.append(f"{tex.name} build failed: {exc}")
    # PyMuPDF is single threaded. Run these checks after all compiler jobs.
    total = 0
    for tex in selected:
        try:
            if args.rebuild and tex not in rebuilt:
                continue
            published = tex.with_suffix(".pdf")
            path = rebuilt.get(tex, published)
            title = source_title(tex)
            pages, stamp = inspect(path, links, expected_title=title)
            if args.compare:
                require((pages, stamp) == inspect(published, links, expected_title=title),
                        "content or rendering differs from release PDF")
            print(f"{tex.stem:30s} {pages:3d} pages  {path.stat().st_size:8d} bytes")
            total += pages
        except (ValueError, OSError, RuntimeError) as exc:
            failures.append(f"{tex.name} PDF failed: {exc}")
    if args.history:
        history(links)
    if failures:
        raise SystemExit("\n".join(failures))
    print(f"Verified {len(selected)} papers, {total} pages, {len(links)} distinct external links")


if __name__ == "__main__":
    main()
