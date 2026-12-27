"""Check a local submission ZIP with the Python standard library.

Usage from the repository root:
  python submission/check_packet.py output/pdf/alphaXiv/heat-kernel-alphaxiv.zip --git .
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


def check_forms(z, src, names, index):
    pdfs = sorted(name for name in names if name.startswith("submit/"))
    require(len(pdfs) == 7, "paper count")
    for i, name in enumerate(pdfs, 1):
        number = f"{i:02d}"
        found = re.fullmatch(rf"submit/{number}-([a-z0-9-]+)\.pdf", name)
        require(found, name)
        stem = found[1]
        fields = f"fields/{number}-{stem}"
        require(z.read(name) == src.read(f"paper/{stem}.pdf"), name)
        form = z.read(fields + ".json")
        require(form == src.read(f"submission/metadata/{stem}.json"), fields)
        record = json.loads(form)
        text = z.read(fields + ".txt").decode().splitlines()
        disclosure = record["ai_disclosure"]
        tool, = disclosure["tools"]
        start = index.index(f'<article id="p{number}"')
        article = index[start:index.index("</article>", start)]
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
            match = re.search(literal + r"[^>]*>([^<]*)<", index)
            require(match and match[1] == escape(value) and value in text, literal)
            require(index.count(f'data-copy="p{number}-{key}"') == 1, literal)
        for path in name, fields + ".json", fields + ".txt":
            require(f'href="{path}"' in index, path)
    print("Seven numbered PDFs, 14 forms and 35 copy fields agree.")


def check_logs(z, src, names):
    logs = {name for name in names if name.startswith("checks/")}
    if not logs:
        print("Optional numerical logs absent.")
        return
    logs.remove("checks/report.json")
    report = json.loads(z.read("checks/report.json"))
    runs = report["runs"]
    require(report["full"] and len({r["name"] for r in runs}) == len(runs) == 63,
            "numerical report")
    for row in runs:
        stem = row["name"].split()[0]
        log = "checks/" + row["output"]
        require(log == "checks/" + row["name"].replace(" ", "_") + ".log", log)
        logs.remove(log)
        require(row["exit"] == 0 and sha256(z.read(log)).hexdigest() == row["output_sha256"], log)
        script = src.read(f"verify/{stem}.py")
        require(row["program_sha256"] in {
            sha256(script).hexdigest(), sha256(script.replace(b"\n", b"\r\n")).hexdigest()
        }, stem)
    require(not logs, "unlisted numerical checks")
    print(f"Verified {len(runs)} exit codes, program hashes and log hashes.")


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
        revision, = re.findall(r"^Release +([0-9a-f]{40})$", z.read("START-HERE.txt").decode(), re.M)
        index = z.read("index.html").decode()
        require(revision in index, "index revision")
        with ZipFile(BytesIO(z.read("sources.zip"))) as src:
            files = members(src)
            require(src.testzip() is None, "source ZIP CRCs")
            require(z.read("SUBMISSION.md") == src.read("SUBMISSION.md"), "submission guide")
            transcripts = {n for n in files
                           if n.startswith("submission/verification/") and n.endswith(".txt")}
            require(len(transcripts) == 12, "transcript count")
            for name in transcripts:
                copy = name.removeprefix("submission/")
                require(z.read(copy) == src.read(name) and f'href="{copy}"' in index, name)
            check_forms(z, src, names, index)
            check_logs(z, src, names)
            if repo is not None:
                compare_git(repo, revision, src, files)
        print(f"Checked {len(covered)} entries, including the source ZIP and 12 transcripts.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    parser.add_argument("--git", type=Path, help="also match every source file to the Git revision")
    args = parser.parse_args()
    check(args.packet, args.git)
