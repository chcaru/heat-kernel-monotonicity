"""Build offline alphaXiv submission materials. This program makes no network requests.

Run python verify/prepare_alphaxiv.py to check the existing metadata.
After a manuscript edit, add --write-fields to regenerate the byline, title
and abstract from the TeX source. Use --output DIR for a verified local package
from a clean Git revision. See SUBMISSION.md for the release steps.
"""

from __future__ import annotations

import argparse
import hashlib
from html import escape
import io
import json
from pathlib import Path
import re
import subprocess
import sys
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
        "interval certificates. Proved the SU(n) dichotomy in Lean, including the two "
        "low degrees. Drafted and revised the manuscript and verification code.",
    ),
    "classification": (
        "geodesic-heat-kernel-monotonicity-compact-symmetric-spaces",
        "Developed and checked the geometric classification, root calculations and finite "
        "tests. Drafted and revised the manuscript and verification code.",
    ),
    "flat-surfaces": (
        "geodesic-heat-kernel-monotonicity-flat-surfaces-and-reflection-symmetry",
        "Developed the single-time classifications for surfaces and tori with irreducible "
        "or coordinate reflection symmetry. Wrote the paper and checked the sign estimates "
        "and binary cases with lattice sums, polynomial products and interval arithmetic.",
    ),
    "isolated": (
        "one-time-of-geodesic-heat-kernel-decrease",
        "Developed the isolated-time and rigidity results and the proof for arbitrary "
        "antipodal subgroups at common radius or common dimension. Wrote the paper, "
        "the interval proofs, the separate integer checks and the algebra audits.",
    ),
    "short-rises": (
        "short-time-heat-kernel-increase-on-compact-symmetric-spaces",
        "Developed the short-time analysis and persistence proof. Wrote and revised the "
        "paper and certified the time and order comparisons on one SU(4) ray. Formalized "
        "the common interval criteria, mixture regularity, widths on the first edge and "
        "joint results on inverse powers in Lean.",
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
DEGREES = "966f9815d89a356810500d24214a2b865cc396a3"
REGULARITY = "a3dfc560e6cb8b2aeecca7234c04f27b882818e0"
WIDTHS = "78d9ea240c7e7eee82cd8d4d33a5dc8dfeec8067"
ORDERS = "bb034dd1af3dcbb90b8169fd31f7587b999e1a27"
SPECS = "00655d100da6e966a652eea77ef932a69beb695c"
EDITION = "09cb49584655d6a1911cefc92220f2b31dbe2e86"
NUMERICAL = "81b85155e1c64948a29de62a7844c1da5b7b9d7a"
REVIEW = "a0b49186c579873d835296da88e5920adc65f6fe"


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def checksums(files: dict[str, bytes]) -> bytes:
    return "".join(f"{digest(files[p])}  {p}\n" for p in sorted(files)).encode()


def plain_abstract(
    tex: Path, extra: dict[str, str] | None = None, *, citations: dict[str, str] | None = None,
) -> str:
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
        "t>0": "t > 0",
        r"n\ge2": "n ≥ 2",
        r"n\ge4": "n ≥ 4",
        r"n\ge5": "n ≥ 5",
        r"1\le j<m": "1 ≤ j < m",
        r"\diag(e^{2\pi i j/m}I_m,1)": "diag(exp(2πij/m) Iₘ, 1)",
        r"\sgn(2j-m)": "sgn(2j − m)",
        r"\E L_1<1": "E[L₁] < 1",
        r"e^{2\pi i/n}I": "exp(2πi/n) I",
        r"\R^8": "ℝ⁸",
        "A_1": "A₁",
        "A_2": "A₂",
        "D_4": "D₄",
        r"\frac12\log(1+\sqrt2)": "½ log(1 + √2)",
        "C_3": "C₃",
        "C^1": "C¹",
        "t": "t",
        "t^3": "t³",
        "t^4": "t⁴",
    }

    if extra:
        terms.update(extra)
    for key, citation in (citations or {}).items():
        abstract = abstract.replace(r"\cite{" + key + "}", citation)

    def formula(m):
        expr = m[1]
        if re.fullmatch(r"\d+(?:\.\d+)?", expr):
            return expr
        require(expr in terms, f"{tex.name}: add a plain-text equivalent for {expr}")
        return terms[expr]

    abstract = re.sub(r"\$([^$]+)\$", formula, abstract)
    abstract = abstract.replace(r"\'i", "í").replace(r"\'e", "é").replace(r"\'a", "á")
    abstract = abstract.replace("~", " ").replace("--", "–")
    require(0 < len(abstract) <= 10000 and not re.search(r"[$\\]", abstract), f"{tex.name}: abstract format")
    return abstract


def fields(stem: str) -> dict:
    return author_form(stem, *PAPERS[stem])


def author_form(
    stem: str, slug: str, work: str, *, idea: str = "mixed", extra: dict[str, str] | None = None,
) -> dict:
    tex = PAPER / f"{stem}.tex"
    require(idea in {"ai", "mixed", "human"} and work, "proposed disclosure")
    require(re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", slug) and len(slug) <= 120, slug)
    authors = re.findall(r"\\author\{([^}]+)\}", tex.read_text(encoding="utf-8"))
    require(authors == ["Chris Caruso"], f"{stem}: verify authors")
    return {
        "title": source_title(tex),
        "authors": authors,
        "abstract": plain_abstract(tex, extra),
        "url_slug": slug,
        "ai_disclosure": {
            "stages": {
                "idea": idea,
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
    "su-winding": "01 / 02",
    "su-phase": "01",
    "su-neighbors": "01 / 02",
    "su-motion": "01 / su-times",
    "su-uniform": "02",
    "higher-su": "02",
    "su-fixed": "01 / 02",
    "exceptional": "03 / 04",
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
            "The [research guide](../PAPERS.md) discusses review priorities. "
            "The [companion catalogue](RELATED.md) gives the extended numbering.",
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
    for commit in (PROOF, C3, GEOMETRY, COMMON, DEGREES, REGULARITY, WIDTHS, ORDERS, SPECS, EDITION, REVIEW, NUMERICAL):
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
        (COMMON, ["lean/CommonRay", "lean/CommonRay.lean", "lean/CommonStatement.lean",
                  "lean/CommonAudit.lean", "lean/CommonImportAudit.lean", "verify/check_common_ray.py"]),
        (DEGREES, ["lean/SmallRanks", "lean/SmallRanks.lean", "lean/DegreeStatement.lean",
                   "lean/RankAudit.lean", "lean/RankImportAudit.lean", "verify/check_small_ranks.py"]),
        (REGULARITY, ["lean/AnalyticMix", "lean/AnalyticMix.lean", "lean/RegularityStatement.lean",
                      "lean/AnalyticAudit.lean", "lean/AnalyticImportAudit.lean",
                      "verify/check_analytic_mix.py"]),
        (WIDTHS, ["lean/FootCurvature", "lean/FootCurvature.lean", "lean/WidthStatement.lean",
                  "lean/WidthAudit.lean", "lean/WidthImportAudit.lean",
                  "verify/check_foot_curvature.py"]),
        (
            ORDERS,
            [
                ":(glob)lean/**/*.lean",
                "lean/lakefile.toml",
                "lean/lean-toolchain",
                "lean/lake-manifest.json",
                "verify/check_first_foot.py",
                "verify/check_matrix_heat.py",
                "verify/check_metric_heat.py",
                "verify/check_common_ray.py",
                "verify/check_small_ranks.py",
                "verify/check_analytic_mix.py",
                "verify/check_foot_curvature.py",
                "verify/check_joint_rays.py",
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
        (SPECS, ["submission/ReviewQuestions.lean", "submission/ReviewAnswers.lean",
                 "submission/check_questions.py", "submission/check_witness.py", "submission/SU4",
                 "lean/README.md", "verify/EXTERNAL.md"]),
        (EDITION, ["paper", "submission/check_revisions.py"]),
        (NUMERICAL, [
            ":(glob)verify/**/*.py",
            ":(exclude)verify/prepare_alphaxiv.py",
            "verify/requirements*.txt",
        ]),
        (REVIEW, [
            "verify/check_su4_pieri.py",
            "results/short-rises.md", "results/su-projections.md",
            "submission/verification/su4-pieri.txt",
        ]),
    ):
        require(
            not git("diff", "--name-only", ref, head, "--", *paths),
            f"review release revisions after changes relative to {ref}",
        )
    subprocess.run([sys.executable, "submission/check_revisions.py"], cwd=ROOT, check=True)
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


def collect_logs(
    folder: Path, files: dict[str, bytes], *, companions: tuple[str, ...] | None = None,
) -> dict[str, bytes]:
    report = (folder / "report.json").read_bytes()
    data = json.loads(report)
    dest = {"checks/report.json": report}
    programs = list(companions) if companions is not None else [
        *SU_SWEEPS,
        *(n for group in CHECKS.values() for n in group),
        "check_printed_tables",
    ]
    require(
        (companions is not None or data.get("full")) and
        sorted(r["name"] for r in data["runs"]) == sorted(programs),
        "expected a complete suite of checks",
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


SHORT_TITLES = (
    "Central edges of SU(n)", "Classical groups", "Symmetric spaces",
    "Flat surfaces and tori", "Sphere quotients", "Short times and mixtures", "Adjoint spaces of type C₃",
)

TRANSCRIPTS = {
    "review": "Winding law, geodesics and physical time from mathlib-only statements",
    "witness": "SU(4) moving minimum and derivative bound in Proposition C.7",
    "first-foot": "Winding inequality and projection signs",
    "matrix-heat": "Classical heat equation and uniqueness",
    "metric-heat": "Riemannian metric and minimizing geodesics",
    "common-ray": "One ray above a positive time cutoff",
    "small-ranks": "The SU(n) classification",
    "analytic-mix": "Analytic mixtures and limits at the pole",
    "foot-curvature": "Widths on the first edge",
    "joint-rays": "One ray for all positive inverse powers",
    "proof-paths": "Direct references in proof terms",
    "external-kernels": "Lean, Lean4Lean and Nanoda",
    "su4-pieri": "SU(4) numerical example and transition brackets by exterior powers",
    "flat-roots": "Root lattices, intermediate lattices and duality checks",
    "flat-coordinates": "Unequal circle radii and binary projections",
    "sphere-codes": "Antipodal subgroups, spherical slopes and three parity computations",
    "preprints": "PDF comparison and revision checks",
}


def template_text(source: dict[str, bytes], name: str) -> str:
    body = source["submission/" + name].decode("utf-8")
    for marker, file in (("@@STYLE@@", "style.css"), ("@@CLIPBOARD@@", "clipboard.js")):
        require(body.count(marker) == 1, f"shared index element {marker}")
        body = body.replace(marker, source["submission/" + file].decode("utf-8").rstrip())
    return body


def proof_guide(source: dict[str, bytes], head: str, catalogue: bool = False) -> bytes:
    """Embed measured profiles and quote the reader theorems from this exact revision."""
    body = source["submission/guide.html.in"].decode("utf-8")
    raw = source["submission/su4-profile.json"].decode("ascii").strip()
    data = json.loads(raw)
    require("<" not in raw and data["start"] == 9900 and data["denominator"] == 10000
            and data["scale"] == 10**15, "profile data")
    times = re.findall(r'aria-pressed="(?:true|false)">([0-9.]+)</button>', body)
    require([v["time"] for v in data["profiles"]] == times and len(times) == 6
            and all(len(v["samples"]) == 101 for v in data["profiles"]), "profile times")
    tokens = {
        "STYLE": source["submission/style.css"].decode("utf-8").rstrip(),
        "DATA": raw,
        "QUESTIONS": escape(source["submission/ReviewQuestions.lean"].decode("utf-8").replace("\r\n", "\n")),
        "HEAD": head,
        "LOG": "submission/verification" if catalogue else "verification",
    }
    for i, stem in enumerate(PAPERS, 1):
        tokens[f"PDF{i:02d}"] = f"paper/{stem}.pdf" if catalogue else f"submit/{i:02d}-{stem}.pdf"
    for module, name in re.findall(r"@@([A-Za-z]+)\.([a-z_]+)@@", body):
        reader = f"lean/{module}Statement.lean"
        lines = source[reader].decode("utf-8").replace("\r\n", "\n")
        block, = re.findall(rf"^theorem {name} .*?(?=\n\n)", lines, flags=re.M | re.S)
        title = f"{module}Statement.{name}"
        tokens[f"{module}.{name}"] = (
            f'<details><summary>Lean · <code>{title}</code></summary>\n'
            f'  <pre><code data-lean="{title}">{escape(block)}</code></pre></details>'
        )
    for key, value in tokens.items():
        body = body.replace(f"@@{key}@@", value)
    require("@@" not in body and body.count("data-lean=") == 11, "proof guide")
    return body.encode("utf-8")


def field_controls(tag: str, n: str, value: dict) -> tuple[str, str]:
    """The two offline indexes use the same five fields and AI disclosure."""
    def button(field: str, label: str) -> str:
        return (f'<button type="button" hidden data-copy="{tag}-{field}" '
                f'data-label="{label}" aria-label="Copy {label.lower()} for paper {n}">'
                f'Copy {label.lower()}</button>')

    ai = value["ai_disclosure"]
    tool, = ai["tools"]
    stages = "".join(
        f'<span>{stage.capitalize()} <b>{rating.upper() if rating == "ai" else rating}</b></span>'
        for stage, rating in ai["stages"].items()
    )
    return button("title", "Title"), f""" <div class="row"><strong>Author</strong>{button("author", "Author")}</div>
 <p id="{tag}-author">{escape(", ".join(value['authors']))}</p>
 <div class="row"><strong>Abstract</strong>{button("abstract", "Abstract")}</div>
 <p id="{tag}-abstract" class="abstract">{escape(value['abstract'])}</p>
 <div class="row"><strong>Suggested URL slug</strong>{button("slug", "Slug")}</div>
 <p id="{tag}-slug" class="slug">{escape(value['url_slug'])}</p>
 <section class="disclosure">
  <div class="row"><h3>Proposed AI disclosure</h3>{button("work", "Contribution")}</div>
  <div class="stages">{stages}</div>
  <strong>{escape(tool["model"])} in {escape(tool["harness"])}</strong>
  <p id="{tag}-work">{escape(tool['contribution'])}</p>
 </section>"""


def offline_index(
    source: dict[str, bytes], head: str, values: dict[str, dict], counts: dict[str, int],
    files: dict[str, bytes],
) -> bytes:
    """Everything displayed or copied comes from the same metadata as the text forms."""
    nav, articles = [], []
    for i, ((stem, value), name) in enumerate(zip(values.items(), SHORT_TITLES, strict=True), 1):
        n = f"{i:02d}"
        key = f"{n}-{stem}"
        tag = "p" + n
        nav.append(f'<a href="#{tag}"><span>{n}</span> {escape(name)}</a>')

        copy_title, more = field_controls(tag, n, value)
        articles.append(f"""<article id="{tag}" aria-labelledby="{tag}-title">
 <div class="row" style="margin-top:0">
  <span class="num">{n} &nbsp; / &nbsp; {escape(name)} &nbsp; · &nbsp; {counts[stem]} pages</span>
  {copy_title}
 </div>
 <h2 id="{tag}-title">{escape(value['title'])}</h2>
 <div class="flex">
  <a class="pdf" href="submit/{key}.pdf" target="_blank" rel="noreferrer">Open PDF {n} ↗</a>
  <a href="fields/{key}.txt">Text form</a>
  <a href="fields/{key}.json">JSON</a>
 </div>
{more}
 <a class="return" href="#top">Back to manuscripts ↑</a>
</article>""")
    reports = [
        f'<li><a href="verification/{file}.txt">{escape(title)}</a></li>'
        for file, title in TRANSCRIPTS.items()
    ]
    if "checks/report.json" in files:
        data = json.loads(files["checks/report.json"])
        reports.append(f'<li><a href="checks/report.json">Numerical checks · {len(data["runs"])} commands</a></li>')
    body = template_text(source, "index.html.in")
    for name, txt in [
        ("PAGES", str(sum(counts.values()))), ("HEAD", head),
        ("NAV", "\n".join(nav)), ("ARTICLES", "\n".join(articles)), ("REPORTS", "\n".join(reports)),
    ]:
        require(body.count("@@" + name + "@@") == 1, "offline index template")
        body = body.replace("@@" + name + "@@", txt)
    return body.encode("utf-8")


def check_index(files: dict[str, bytes], count: int) -> None:
    """Check local links after adding the manifest that hashes the index."""
    proof = files["proof.html"].decode("utf-8")
    for link in re.findall(r' href="([^"]+)"', proof):
        require(link == "#top" or link.split("#")[0] in files, f"missing proof link {link}")
    body = files["index.html"].decode("utf-8")
    ids = re.findall(r' id="([^"]+)"', body)
    require(len(ids) == len(set(ids)), "duplicate HTML ids")
    for link in re.findall(r' href="([^"]+)"', body):
        if link.startswith("#"):
            require(link[1:] in ids, f"bad reference {link}")
        elif not link.startswith("https://www.alphaxiv.org/"):
            require(link in files, f"missing local file {link}")
    targets = re.findall(r' data-copy="([^"]+)"', body)
    require(set(targets) <= set(ids) and len(set(targets)) == len(targets) == count*5,
            "copy targets")


def package(dest: Path, values: dict[str, dict], logs: Path | None) -> None:
    head, source = sources()
    require(not dest.exists(), "choose a new output folder")
    files = {}
    links = set()
    titles = []
    counts = {}
    pages = 0
    for n, (stem, value) in enumerate(values.items(), 1):
        label = f"{n:02d}-{stem}"
        path = f"paper/{stem}.pdf"
        count, _ = inspect(ROOT / path, links, expected_title=value["title"])
        pages += count
        counts[stem] = count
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
            "Extract the ZIP, then open index.html to browse the papers and copy a field.",
            "Open proof.html to follow the SU(n) proof and explore the example in degree four.",
            "Start with 01 for the single proof in all degrees. Read 02 for the full SU(n) dichotomy.",
            "Paper 06 gives one interval for every positive power of the inverse Laplacian.",
            "Each numbered PDF is a separate candidate. Do not submit the archive as a paper.",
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
            "The verification/ directory includes short reports on the Lean proof, SU(4), tori, spheres and PDFs.",
            "Read submission/ReviewQuestions.lean for three statements that import only mathlib.",
            "See verify/EXTERNAL.md in that archive for the additional proof checkers.",
            "Run python submission/check_packet.py PATH_TO_ZIP in the source tree to check this packet.",
            ("The checks/ directory contains the full numerical transcripts and their hashes."
             if logs else "The optional numerical transcripts were not included in this build."),
            "The checksums cover the saved bytes. They do not certify the mathematics.",
            "",
            "Matrix proof and checks      " + PROOF,
            "Riemannian proof and audits  " + GEOMETRY,
            "Common interval and mixtures " + COMMON,
            "Degree classification       " + DEGREES,
            "Analytic mixtures           " + REGULARITY,
            "Widths on the first edge    " + WIDTHS,
            "Joint order and full audits " + ORDERS,
            "Statements and proofs        " + SPECS,
            "Numerical sources, paper 7   " + C3,
            "Manuscripts                  " + EDITION,
            "SU(4) cross-check            " + REVIEW,
            "Numerical suite              " + NUMERICAL,
            "Release                      " + head,
            "",
            "https://www.alphaxiv.org/docs/submission-policy",
            "https://www.alphaxiv.org/docs/mcp",
            "",
        ]
    ).encode("utf-8")
    for stem in TRANSCRIPTS:
        path = f"verification/{stem}.txt"
        files[path] = source["submission/" + path]
    files["verification/README.md"] = source["submission/verification/README.md"]
    files["proof.html"] = proof_guide(source, head)
    files["index.html"] = offline_index(source, head, values, counts, files)
    files["SHA256SUMS"] = checksums(files)
    check_index(files, len(values))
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
