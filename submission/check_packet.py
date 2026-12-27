"""Check a local submission or catalogue ZIP with the Python standard library.

Usage from the repository root:
  python submission/check_packet.py output/pdf/alphaXiv/heat-kernel-alphaxiv.zip --git .
  python submission/check_packet.py output/pdf/research-catalogue/heat-kernel-catalogue.zip --git .
Drop --git . to check the contents without a Git repository.
No archive code is run. Nothing is extracted or uploaded. These checks
test consistency. They cannot authenticate an untrusted ZIP or prove a theorem.
"""
from argparse import ArgumentParser
from hashlib import sha1, sha256
from html import escape
from io import BytesIO
import json
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile


def require(ok, where):
    if not ok:
        raise ValueError(f"Release check failed for {where}")


def members(z):
    listed = z.namelist()
    require(len(listed) == len(set(listed)), "duplicate ZIP member")
    for name in listed:
        require("\\" not in name and ":" not in name
                and not {"", ".", ".."}.intersection(name.split("/")), name)
    return set(listed)


def compare_git(repo, revision, src, names):
    data = subprocess.check_output(
        ["git", "-C", str(repo), "ls-tree", "-r", "-z", revision]
    )
    blobs = {}
    for line in data.rstrip(b"\0").split(b"\0"):
        info, name = line.split(b"\t", 1)
        _, kind, blob = info.split()
        require(kind == b"blob", name)
        blobs[name.decode("utf-8")] = blob.decode("ascii")
    require(blobs.keys() == names, "Git file inventory")
    for name, blob in blobs.items():
        body = src.read(name)
        header = f"blob {len(body)}\0".encode()
        require(sha1(header + body, usedforsecurity=False).hexdigest() == blob, name)
    print(f"All {len(blobs)} source files agree with Git revision {revision}.")


def check_links(index, names, count):
    ids = re.findall(r' id="([^"]+)"', index)
    require(len(ids) == len(set(ids)), "index IDs")
    for link in re.findall(r' href="([^"]+)"', index):
        if link.startswith("#"):
            require(link[1:] in ids, link)
        elif not link.startswith("https://www.alphaxiv.org/"):
            require(link in names, link)
    targets = re.findall(r' data-copy="([^"]+)"', index)
    require(set(targets) <= set(ids) and len(set(targets)) == len(targets) == 5 * count,
            "copy targets")


def check_guide(z, src, names, index, revision):
    """Check quotations and the plotted figures against the included source files."""
    page = z.read("proof.html").decode()
    require(revision in page and 'href="proof.html"' in index and "@@" not in page, "proof guide")
    ids = re.findall(r' id="([^"]+)"', page)
    require(len(ids) == len(set(ids)), "guide IDs")
    require(set(re.findall(r"byId\('([^']+)'\)", page)) <= set(ids), "guide controls")
    for href in re.findall(r' href="([^"]+)"', page):
        path, _, target = href.partition("#")
        if not path:
            require(target in ids, href)
        else:
            require(path in names, href)
            if target:
                require(path.endswith(".pdf") and re.fullmatch(r"page=[1-9]\d*", target), href)
    note = "submission/verification/README.md"
    name = note if z is src else note.removeprefix("submission/")
    require(z.read(name) == src.read(note) and f'href="{name}"' in index, "verification notes")
    data, = re.findall(r'<script type="application/json" id="samples">([^<]+)</script>', page)
    require(data == src.read("submission/su4-profile.json").decode().strip(), "profile values")
    source, = re.findall(r'<code data-source="ReviewQuestions">([^<]+)</code>', page)
    for stem in ("ReviewQuestions", "ReviewAnswers"):
        file = stem + ".lean"
        body = src.read("submission/" + file).decode().replace("\r\n", "\n")
        if stem == "ReviewQuestions":
            require(source == escape(body), file)
        line = file + "  SHA-256 (LF) " + sha256(body.encode()).hexdigest()
        log = "submission/verification/review.txt" if z is src else "verification/review.txt"
        require(line in z.read(log).decode().splitlines() and f'href="{log}"' in page, file)
    path = "submission/verification/witness.txt" if z is src else "verification/witness.txt"
    witness = z.read(path).decode().splitlines()
    require(witness[-1] == "Witness checks passed." and f'href="{path}"' in page, path)
    modules = [f for f in src.namelist() if f.startswith("submission/SU4/") and f.endswith(".lean")]
    require(len(modules) == 27, "Proposition C.7 module count")
    for file in [*modules, "submission/ReviewQuestions.lean", "submission/ReviewAnswers.lean"]:
        body = src.read(file).decode().replace("\r\n", "\n")
        line = file.removeprefix("submission/") + "  SHA-256 (LF) " + sha256(body.encode()).hexdigest()
        require(line in witness, file)
    rows = json.loads(data)["profiles"]
    controls = re.findall(r'aria-pressed="(?:true|false)">([0-9.]+)</button>', page)
    require([p["time"] for p in rows] == controls and len(controls) == 6 and
            all(len(p["samples"]) == 101 for p in rows), "profiles")
    snippets = re.findall(r'<code data-lean="([A-Za-z]+Statement)\.([a-z_]+)">([^<]+)</code>', page)
    require(len({(module, name) for module, name, _ in snippets}) == len(snippets) == 11, "quotations")
    for module, name, text in snippets:
        lines = src.read(f"lean/{module}.lean").decode().replace("\r\n", "\n")
        start = lines.index(f"\ntheorem {name} ") + 1
        require(escape(lines[start:lines.index("\n\n", start)]) == text, f"{module}.{name}")
    print("The proof guide matches the statements, 11 Lean theorems and six time profiles.")


def check_form(z, src, number, stem, article):
    fields = f"fields/{number}-{stem}"
    form = z.read(fields + ".json")
    if int(number) <= 7:
        require(form == src.read(f"submission/metadata/{stem}.json"), fields)
    record = json.loads(form)
    text = z.read(fields + ".txt").decode().splitlines()
    disclosure = record["ai_disclosure"]
    tool, = disclosure["tools"]
    model = f"{tool['model']} in {tool['harness']}"
    require(model in text and escape(model) in article, model)
    for stage, value in disclosure["stages"].items():
        label = stage.capitalize()
        value = "AI" if value == "ai" else value
        require(f"{label} — {value}" in text and f"{label} <b>{value}</b>" in article, stage)
    for key, value in (
        ("title", record["title"]), ("author", ", ".join(record["authors"])),
        ("abstract", record["abstract"]), ("slug", record["url_slug"]),
        ("work", tool["contribution"]),
    ):
        literal = f'id="p{number}-{key}"'
        match = re.search(literal + r"[^>]*>([^<]*)<", article)
        require(match and match[1] == escape(value) and value in text, literal)
        require(article.count(f'data-copy="p{number}-{key}"') == 1, literal)
    for path in fields + ".json", fields + ".txt":
        require(f'href="{path}"' in article, path)


def check_forms(z, src, names, index):
    pdfs = sorted(name for name in names if name.startswith("submit/"))
    require(len(pdfs) == 7, "paper count")
    require(sum(n.startswith("fields/") for n in names) == 14, "forms")
    check_links(index, names, 7)
    for i, name in enumerate(pdfs, 1):
        number = f"{i:02d}"
        found = re.fullmatch(rf"submit/{number}-([a-z0-9-]+)\.pdf", name)
        require(found, name)
        stem = found[1]
        require(z.read(name) == src.read(f"paper/{stem}.pdf"), name)
        start = index.index(f'<article id="p{number}"')
        article = index[start:index.index("</article>", start)]
        require(f'href="{name}"' in article, name)
        check_form(z, src, number, stem, article)
    print("Seven numbered PDFs, 14 forms and 35 copy fields agree.")


def check_logs(z, src, names, prefix="checks/", expected=80):
    logs = {n for n in names if n.startswith(prefix)}
    if not logs:
        print(f"Optional numerical logs absent in {prefix}")
        return
    logs.remove(prefix + "report.json")
    report = json.loads(z.read(prefix + "report.json"))
    runs = report["runs"]
    require((expected != 80 or report["full"])
            and len({r["name"] for r in runs}) == len(runs) == expected, "numerical report")
    for row in runs:
        stem = row["name"].split()[0]
        log = prefix + row["output"]
        require(log == prefix + row["name"].replace(" ", "_") + ".log", log)
        logs.remove(log)
        require(row["exit"] == 0 and sha256(z.read(log)).hexdigest() == row["output_sha256"], log)
        script = src.read(f"verify/{stem}.py")
        require(row["program_sha256"] in {
            sha256(script).hexdigest(), sha256(script.replace(b"\n", b"\r\n")).hexdigest()
        }, stem)
    require(not logs, "unlisted numerical checks")
    print(f"Verified {len(runs)} exit codes, program hashes and log hashes.")


def check_catalogue(z, repo, names):
    revision, = re.findall(r"at revision ([0-9a-f]{40})\.", z.read("START-HERE.txt").decode())
    index = z.read("index.html").decode()
    require(revision in index, "index revision")
    check_links(index, names, 45)
    check_guide(z, z, names, index, revision)
    files = names - {"SHA256SUMS", "START-HERE.txt", "index.html", "proof.html"}
    files = {n for n in files if not n.startswith(("checks/", "fields/"))}
    pages = {n for n in files if n.startswith("paper/") and n.endswith(".pdf")}
    require(len(pages) == 57, "catalogue PDF count")
    require(sum(n.startswith("fields/") for n in names) == 90, "catalogue forms")
    articles = re.findall(r'<details id="([a-z0-9-]+)" (.*?)</details>', index, re.S)
    require(len(articles) == 57, "catalogue entries")
    for i, (stem, article) in enumerate(articles, 1):
        number = f"{i:02d}"
        pages.remove(f"paper/{stem}.pdf")
        require(f'data-key="{number} {stem}"' in article, stem)
        for ext in ("pdf", "tex"):
            require(f'href="paper/{stem}.{ext}"' in article, stem)
        if i <= 45:
            check_form(z, z, number, stem, article)
        else:
            require('class="abstract"' in article and "data-copy" not in article, stem)
    print("All 57 catalogue entries, 90 forms and 225 copy fields agree.")
    require(all(n.startswith(("checks/lead/", "checks/related/"))
                for n in names if n.startswith("checks/")), "catalogue logs")
    check_logs(z, z, names, "checks/lead/", 80)
    check_logs(z, z, names, "checks/related/", 75)
    if repo is not None:
        compare_git(repo, revision, z, files)


def check(path, repo=None):
    with ZipFile(path) as z:
        names = members(z)
        rows = z.read("SHA256SUMS").decode().splitlines()
        covered = set()
        for row in rows:
            digest, name = row.split("  ", 1)
            require(sha256(z.read(name)).hexdigest() == digest, name)
            covered.add(name)
        require(len(rows) == len(covered) and covered == names - {"SHA256SUMS"}, "manifest")
        if "sources.zip" not in names:
            check_catalogue(z, repo, names)
            print(f"Checked {len(covered)} catalogue entries against the manifest.")
            return
        revision, = re.findall(r"^Release +([0-9a-f]{40})$", z.read("START-HERE.txt").decode(), re.M)
        index = z.read("index.html").decode()
        require(revision in index, "index revision")
        with ZipFile(BytesIO(z.read("sources.zip"))) as src:
            files = members(src)
            require(src.testzip() is None, "source ZIP CRCs")
            require(z.read("SUBMISSION.md") == src.read("SUBMISSION.md"), "submission guide")
            transcripts = {n for n in files
                           if n.startswith("submission/verification/") and n.endswith(".txt")}
            require(len(transcripts) == 17, "transcript count")
            for name in transcripts:
                copy = name.removeprefix("submission/")
                require(z.read(copy) == src.read(name) and f'href="{copy}"' in index, name)
            check_guide(z, src, names, index, revision)
            check_forms(z, src, names, index)
            check_logs(z, src, names)
            if repo is not None:
                compare_git(repo, revision, src, files)
        print(f"Checked {len(covered)} entries, including the source ZIP and 17 transcripts.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    parser.add_argument("--git", type=Path, help="also match every source file to the Git revision")
    args = parser.parse_args()
    check(args.packet, args.git)
