"""Build offline alphaXiv submission materials. This program makes no network requests.

Run python verify/prepare_alphaxiv.py to check the existing metadata.
After a manuscript edit, add --write-fields to regenerate the byline, title
and abstract from the TeX source. Use --output DIR for a verified local package
from a clean Git revision. See SUBMISSION.md for the release steps.
"""

from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import tarfile
import zipfile

from check_preprints import PAPER, ROOT, history, inspect, require, source_title
from run_paper_checks import CHECKS, SU_SWEEPS

# The order is editorial. No entry triggers publication or grants licensing rights.
PAPERS = {
    "su-projections": (
        "heat-on-central-edges-of-su-n",
        "Developed the winding-mean and geometric arguments, wrote and revised the paper, "
        "formalized the proofs in Lean and implemented independent numerical checks.",
    ),
    "su-n-heat-kernel": (
        "geodesic-heat-kernel-monotonicity-classical-groups",
        "Developed and checked the group comparisons, central transition estimates and "
        "interval certificates. Drafted and revised the manuscript and verification code.",
    ),
    "classification": (
        "geodesic-heat-kernel-monotonicity-compact-symmetric-spaces",
        "Developed and checked the geometric classification, root calculations and finite "
        "tests. Drafted and revised the manuscript and verification code.",
    ),
    "flat-surfaces": (
        "geodesic-heat-kernel-monotonicity-closed-flat-surfaces",
        "Developed the single-time classification and reflection inequalities, drafted and "
        "revised the paper, and checked examples with direct and dual lattice sums.",
    ),
    "isolated": (
        "one-time-of-geodesic-heat-kernel-decrease",
        "Developed the quotient and rigidity arguments, wrote and revised the paper, and "
        "implemented the interval proofs and independent integer calculations.",
    ),
    "short-rises": (
        "short-time-heat-kernel-increase-on-compact-symmetric-spaces",
        "Developed the short-time analysis and persistence proof. Wrote and revised the "
        "paper, implemented the numerical comparisons and bounds, and formalized the "
        "common interval, explicit sequence, exact mixture class and Green identities on SU(n) in Lean.",
    ),
    "psp3": (
        "unique-time-geodesic-heat-kernel-decrease-adjoint-c3",
        "Developed the geometric arguments, short-time comparisons and Pieri recurrences. "
        "Wrote and revised the paper and implemented the interval and integer checks.",
    ),
}
PACKET = ROOT / "submission"
PROOF = "0ba7b13fb840af2c9bfe97f05ca0786a91380467"
C3 = "765e7b03a0466416eeb6ea7dfcac7303cd11ef7b"
GEOMETRY = "75b6cf629690570b5582a5d1826d9048ae225455"
COMMON = "60822e241713875875b97a3a3975feca6a1b5a50"
EDITION = "d5e8f064b08438f564971b6405518471dbe45b63"


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def checksums(files: dict[str, bytes]) -> bytes:
    return "".join(f"{digest(files[p])}  {p}\n" for p in sorted(files)).encode()


def plain_abstract(tex: Path) -> str:
    """Copy the abstract, replacing this collection's mathematics with plain Unicode."""
    found = re.findall(
        r"\\begin\{abstract\}(.*?)\\end\{abstract\}", tex.read_text(encoding="utf-8"), re.S
    )
    require(len(found) == 1, f"{tex}: expected one abstract")
    abstract = " ".join(found[0].split())
    terms = {
        r"\SU(n)": "SU(n)",
        r"\SU(4)": "SU(4)",
        r"\SO(N)": "SO(N)",
        r"\SO(6)": "SO(6)",
        r"\Sp(r)": "Sp(r)",
        r"\Sp(3)/\{\pm I\}": "Sp(3)/{±I}",
        "n=4": "n = 4",
        "n=2,3": "n = 2, 3",
        "m=n-1": "m = n − 1",
        r"n\ge4": "n ≥ 4",
        r"n\ge5": "n ≥ 5",
        r"1\le j<m": "1 ≤ j < m",
        r"\diag(e^{2\pi i j/m}I_m,1)": "diag(exp(2πij/m) Iₘ, 1)",
        r"\sgn(2j-m)": "sgn(2j − m)",
        r"\E L_1<1": "E[L₁] < 1",
        r"e^{2\pi i/n}I": "exp(2πi/n) I",
        r"\R^8": "ℝ⁸",
        "D_4": "D₄",
        r"\frac12\log(1+\sqrt2)": "½ log(1 + √2)",
        "C_3": "C₃",
        "C^1": "C¹",
        "t": "t",
        "t^3": "t³",
        "t^4": "t⁴",
    }

    def formula(m):
        expr = m[1]
        if re.fullmatch(r"\d+(?:\.\d+)?", expr):
            return expr
        require(expr in terms, f"{tex.name}: add a plain-text equivalent for {expr}")
        return terms[expr]

    abstract = re.sub(r"\$([^$]+)\$", formula, abstract)
    abstract = abstract.replace(r"Mart\'inez", "Martínez").replace("~", " ").replace("--", "–")
    require(0 < len(abstract) <= 10000 and not re.search(r"[$\\]", abstract), "abstract format")
    return abstract


def fields(stem: str) -> dict:
    tex = PAPER / f"{stem}.tex"
    slug, work = PAPERS[stem]
    require(re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", slug) and len(slug) <= 120, slug)
    authors = re.findall(r"\\author\{([^}]+)\}", tex.read_text(encoding="utf-8"))
    require(authors == ["Chris Caruso"], f"{stem}: verify authors")
    return {
        "title": source_title(tex),
        "authors": authors,
        "abstract": plain_abstract(tex),
        "url_slug": slug,
        "ai_disclosure": {
            "stages": {
                "idea": "mixed",
                "literature": "ai",
                "experiments": "ai",
                "analysis": "ai",
                "writing": "ai",
            },
            "tools": [{"model": "GPT-6.3", "harness": "Codex", "contribution": work}],
        },
    }


def copy_text(meta: dict) -> bytes:
    ai = meta["ai_disclosure"]
    tool = ai["tools"][0]
    lines = [
        "Title",
        meta["title"],
        "",
        "Authors",
        ", ".join(meta["authors"]),
        "",
        "Abstract",
        meta["abstract"],
        "",
        "Suggested URL slug",
        meta["url_slug"],
        "",
        "Proposed AI disclosure",
        "AI Track",
    ]
    lines.extend(
        f"{k.capitalize()} — {v.upper() if v == 'ai' else v}" for k, v in ai["stages"].items()
    )
    lines.extend([f"{tool['model']} in {tool['harness']}", tool["contribution"]])
    return ("\n".join(lines) + "\n").encode("utf-8")


# A decision to keep a companion with another manuscript is not a priority claim.
TOGETHER = {
    "su-mean": "01",
    "su-feet": "01",
    "su-winding": "01",
    "su-phase": "01",
    "su-neighbors": "01",
    "su-motion": "01",
    "su-uniform": "02",
    "higher-su": "02",
    "su-fixed": "01 / 02",
    "exceptional": "03",
    "price-groups": "price-quotients",
    "su-peaks": "su-linear",
}
CORRECTIONS = ("theta-string", "winding-flow")


def inventory() -> str:
    order = {stem: f"{n:02d}" for n, stem in enumerate(PAPERS, 1)}
    titles = []
    total = first = 0
    files = {p.stem for p in PAPER.glob("*.pdf")}
    require(
        files
        == {
            p.stem
            for p in PAPER.glob("*.tex")
            if r"\documentclass" in p.read_text(encoding="utf-8")
        },
        "TeX/PDF mismatch",
    )
    require(set(order) | set(TOGETHER) | set(CORRECTIONS) <= files, "missing manuscripts")
    for stem in [*PAPERS, *sorted(TOGETHER), *sorted(files - order.keys() - TOGETHER.keys())]:
        tex = PAPER / (stem + ".tex")
        title = source_title(tex)
        pages, _ = inspect(tex.with_suffix(".pdf"), set(), render=False, expected_title=title)
        total += pages
        if stem in order:
            action = order[stem]
            first += pages
        elif stem in TOGETHER:
            action = "Read with " + TOGETHER[stem]
        elif stem in CORRECTIONS:
            action = "Separate · title corrected"
        else:
            action = "Separate"
        titles.append(
            f"| {action} | [{title}](../paper/{stem}.pdf) | {pages} | [TeX](../paper/{stem}.tex) |"
        )
    return "\n".join(
        [
            "# Manuscript inventory",
            "",
            f"The [submission guide](../SUBMISSION.md) selects **{len(order)} papers ({first} pages)** "
            f"from **{len(files)} ({total} pages)** for the question of geodesic monotonicity.",
            "",
            "Numbers identify the PDF order in the local release. “Read with” flags overlap or "
            "supplementary work. “Separate” marks other projects that need their own decisions. "
            "The two title corrections align PDF metadata with the typeset titles. "
            "The [research catalogue](../PAPERS.md) discusses review priorities.",
            "",
            "The PDF and source checks cover every row. The detailed mathematical and computational "
            "review in this release concentrates on the numbered papers.",
            "",
            "| Treatment | Paper | Pages | Source |",
            "|---|---|---:|---|",
            *titles,
            "",
        ]
    )


def metadata(write: bool) -> dict[str, dict]:
    values = {s: fields(s) for s in PAPERS}
    for key in ("url_slug", "title"):
        require(len({f[key] for f in values.values()}) == len(PAPERS), f"duplicate {key}")
    expected = {
        PACKET / "metadata" / (s + ".json"): json.dumps(f, ensure_ascii=False, indent=2) + "\n"
        for s, f in values.items()
    }
    expected[PACKET / "INVENTORY.md"] = inventory()
    for path, content in expected.items():
        if write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8", newline="\n")
        require(path.read_text(encoding="utf-8") == content, f"stale {path}, check --write-fields")
    require(
        set((PACKET / "metadata").glob("*.json")) == {p for p in expected if p.suffix == ".json"},
        "extra metadata files",
    )
    return values


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", "-c", "core.autocrlf=false", *args], cwd=ROOT)


def sources() -> tuple[str, dict[str, bytes]]:
    require(
        not git("status", "--porcelain", "--untracked-files=normal"),
        "Build a package from a clean working tree",
    )
    head = git("rev-parse", "HEAD").decode().strip()
    for commit in (PROOF, C3, GEOMETRY, COMMON, EDITION):
        git("merge-base", "--is-ancestor", commit, head)
    for ref, paths in (
        (
            PROOF,
            [
                "lean/FirstFoot",
                "lean/MatrixHeat",
                "lean/FirstFoot.lean",
                "lean/MatrixHeat.lean",
                "lean/KernelStatement.lean",
                "lean/lean-toolchain",
                "lean/lake-manifest.json",
            ],
        ),
        (
            GEOMETRY,
            [
                "lean/MetricHeat",
                "lean/MetricHeat.lean",
                "lean/MetricAudit.lean",
                "lean/MetricImportAudit.lean",
                "lean/MetricStatement.lean",
                "verify/check_metric_heat.py",
            ],
        ),
        (
            COMMON,
            [
                ":(glob)lean/**/*.lean",
                "lean/lakefile.toml",
                "verify/check_first_foot.py",
                "verify/check_matrix_heat.py",
                "verify/check_metric_heat.py",
                "verify/check_common_ray.py",
                "verify/check_proof_paths.py",
                "verify/ExportProject.lean",
                "verify/check_external_kernels.py",
            ],
        ),
        (
            C3,
            [
                "verify/check_c3_bounds.py",
                "verify/check_c3_early.py",
                "verify/audit_c3_early.py",
                "verify/check_c3.py",
                "verify/audit_c3.py",
                "verify/audit_c3_signs.py",
                "verify/check_psp3.py",
                "verify/audit_psp3.py",
            ],
        ),
        (EDITION, [
            "paper", "verify/check_printed_tables.py", "verify/run_paper_checks.py",
            "verify/check_su4_interval.py", "verify/audit_su4_interval.py",
            "verify/check_flat_reflections.py",
            "verify/check_ray_schedule.py", "verify/check_su4_onset.py", "verify/audit_su4_onset.py",
            "verify/check_edge_persistence.py", "verify/check_short_rises.py",
            "verify/audit_short_rises.py", "results/short-rises.md",
            "results/su-projections.md",
        ]),
    ):
        require(
            not git("diff", "--name-only", ref, head, "--", *paths),
            f"review release revisions after changes relative to {ref}",
        )
    archive = git(
        "archive",
        "--format=tar",
        head,
        "--",
        ".gitattributes",
        ".gitignore",
        "LICENSE",
        "CITATION.cff",
        "README.md",
        "PAPERS.md",
        "SUBMISSION.md",
        "lean",
        "verify",
        "paper",
        "results",
        "submission",
    )
    with tarfile.open(fileobj=io.BytesIO(archive)) as repo:
        files = {e.name: repo.extractfile(e).read() for e in repo if e.isfile()}
    for name, data in files.items():
        current = (ROOT / name).read_bytes()
        require(
            data == current
            or (not name.endswith(".pdf") and current.replace(b"\r\n", b"\n") == data),
            f"uncommitted source {name}",
        )
    return head, files


def collect_logs(folder: Path, files: dict[str, bytes]) -> dict[str, bytes]:
    report = (folder / "report.json").read_bytes()
    data = json.loads(report)
    dest = {"checks/report.json": report}
    programs = [
        *SU_SWEEPS,
        *(n for group in CHECKS.values() for n in group),
        "check_printed_tables",
    ]
    require(
        data["full"] and sorted(r["name"] for r in data["runs"]) == sorted(programs),
        "expected a complete --full run",
    )
    for row in data["runs"]:
        stem = row["name"].split()[0]
        source = files[f"verify/{stem}.py"]
        log = row["output"]
        require(log == row["name"].replace(" ", "_") + ".log", "unexpected log")
        content = (folder / log).read_bytes()
        require(
            row["exit"] == 0 and row["output_sha256"] == digest(content), f"failed or stale {log}"
        )
        require(
            row["program_sha256"] in (digest(source), digest(source.replace(b"\n", b"\r\n"))),
            f"script has changed since {log}",
        )
        dest["checks/" + log] = content
    for name, body in dest.items():
        require(
            not re.search(rb"(?i)[A-Z]:[/\\]|/(?:home|Users)/|\\Users\\|https?://.*@", body),
            f"review local information in {name}",
        )
    return dest


def zipped(files: dict[str, bytes]) -> bytes:
    """Write a stable ZIP, then re-read and check all names, CRCs and contents."""
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w") as dest:
        for name, data in sorted(files.items()):
            require(not Path(name).is_absolute() and ".." not in name.split("/"), name)
            item = zipfile.ZipInfo(name)
            item.create_system = 3
            item.external_attr = 0o100644 << 16
            dest.writestr(item, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=7)
    with zipfile.ZipFile(buffer) as check:
        require(check.namelist() == sorted(files) and check.testzip() is None, "invalid archive")
        for name, blob in files.items():
            require(check.read(name) == blob, f"{name} changed during compression")
    return buffer.getvalue()


def package(dest: Path, values: dict[str, dict], logs: Path | None) -> None:
    head, source = sources()
    require(not dest.exists(), "choose a new output folder")
    files = {}
    links = set()
    titles = []
    pages = 0
    for n, (stem, value) in enumerate(values.items(), 1):
        label = f"{n:02d}-{stem}"
        path = f"paper/{stem}.pdf"
        count, _ = inspect(ROOT / path, links, expected_title=value["title"])
        pages += count
        titles.append(f"{n:02d}  {value['title']} ({count} pages)")
        files[f"submit/{label}.pdf"] = source[path]
        files[f"fields/{label}.txt"] = copy_text(value)
        files[f"fields/{label}.json"] = source[f"submission/metadata/{stem}.json"]
    history(links)
    if logs:
        files.update(collect_logs(logs, source))
    files["sources.zip"] = zipped(source)
    files["SUBMISSION.md"] = source["SUBMISSION.md"]
    files["START-HERE.txt"] = "\n".join(
        [
            "Heat kernel monotonicity | Local submission packet",
            "",
            "Start with 01, the all-degree proof. Each numbered PDF is a separate candidate.",
            "Use the matching fields/*.txt for the title, authors, abstract and proposed AI disclosure.",
            "The JSON copies hold the same data. They do not submit anything.",
            "Confirm the byline, tool history, rights, track and absence of duplicates before submission.",
            "Read SUBMISSION.md for overlap, formal scope and how to reproduce the results.",
            "No paper was uploaded by this packaging program.",
            "",
            *titles,
            "",
            "sources.zip contains the repository sources, PDFs and instructions at the revision below.",
            "Open its SUBMISSION.md for working relative links. Older drafts are for reference only.",
            "See verify/EXTERNAL.md in that archive for the additional proof checkers.",
            "The optional checks/ directory contains the full numerical transcripts when supplied.",
            "The checksums cover the saved bytes. They do not certify the mathematics.",
            "",
            "Matrix proof and checks      " + PROOF,
            "Riemannian proof and audits  " + GEOMETRY,
            "Common interval and mixtures " + COMMON,
            "Numerical sources, paper 7   " + C3,
            "Manuscripts                  " + EDITION,
            "Release                      " + head,
            "",
            "https://www.alphaxiv.org/docs/submission-policy",
            "https://www.alphaxiv.org/docs/mcp",
            "",
        ]
    ).encode("utf-8")
    files["SHA256SUMS"] = checksums(files)
    package_name = "heat-kernel-alphaxiv.zip"
    files[package_name] = zipped(files)
    for stem in CORRECTIONS:
        files[f"title-corrections/{stem}.pdf"] = source[f"paper/{stem}.pdf"]
    files["SHA256SUMS.all"] = checksums(files)
    for name, blob in files.items():
        path = dest / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as out:
            out.write(blob)
        require(path.read_bytes() == blob, f"write error {name}")
    print(f"Packaged {len(PAPERS)} papers, {pages} pages at {head}")
    print(f"{digest(files[package_name])}  {dest / package_name}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-fields", action="store_true", help="update metadata and inventory")
    parser.add_argument("--output", type=Path, help="new local directory for the release")
    parser.add_argument("--logs", type=Path, help="verified output of run_paper_checks.py --full")
    args = parser.parse_args()
    if args.logs and not args.output:
        parser.error("--logs requires --output")
    if args.output and args.write_fields:
        parser.error("commit any metadata changes before building the release")
    values = metadata(args.write_fields)
    print(f"Checked metadata for {len(values)} papers and the repository inventory.")
    if args.output:
        package(args.output.resolve(), values, args.logs)


if __name__ == "__main__":
    main()
