"""Check printed Git references in addition to the clickable PDF links.

Run python submission/check_revisions.py inside a full Git checkout. Every
abbreviated revision in the TeX collection must identify an ancestor of HEAD.
Every printed file name must have an entry in HEAD. For the seven lead papers
also check the indicated code, including the common input fragment, against
the specific editions named in the paper. This accesses local Git only.
"""

from io import BytesIO
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
LABEL = re.compile(r"\\(?:texttt|path|url)\{([0-9a-f]{7,40})\}")
NAME = re.compile(r"\b(?:(?:verify|lean|submission|paper)/[\w/.-]+(?:[.\w]|/)|\w+\.(?:py|lean))")
# An explicit rule for each group of reproducibility directions. Default
# editions also apply to adjacent unlabelled checks in the same manuscript.
EDITIONS = {
    "su-projections": ("00655d100da6", []),
    "su-n-heat-kernel": ("9264392", [
        ("966f9815d89a", r"DegreeStatement\.lean"),
        ("82661154391e", r"check_low_angles\.py"),
        ("81b85155e1c6", r"check_printed_tables\.py"),
    ]),
    "classification": ("9264392", []),
    "flat-surfaces": ("0c23cbe4d69b", [
        ("3ea4277881e1", r".+_flat_(surfaces|reflections)\.py"),
        ("36ce9fd56141", r".+_flat_(intermediate|exchange)\.py"),
        ("b3e97d0323ab", r".+_flat_(coordinates|codes)\.py"),
    ]),
    "isolated": ("dfe290caa639", []),
    "short-rises": ("ef7e9f82f5a0", [
        ("0ba7b13fb840", r".+_short_rises\.py"),
        ("451a3e7d7446", r"check_edge_persistence\.py"),
        ("60822e241713", r"CommonRay|(Common|Metric)Statement\.lean|check_ray_schedule\.py"),
        ("966f9815d89a", r"SmallRanks|DegreeStatement\.lean"),
        ("a3dfc560e6cb", r"AnalyticMix|RegularityStatement\.lean"),
        ("78d9ea240c7e", r"FootCurvature|WidthStatement\.lean"),
        ("bb034dd1af3d", r"JointRays|OrderStatement\.lean|check_joint_rays\.py"),
    ]),
    "psp3": ("765e7b03a046", []),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def git(*args, data=None):
    return subprocess.run(["git", *args], input=data, text=True, encoding="utf-8", check=True,
                          stdout=subprocess.PIPE, cwd=ROOT).stdout.splitlines()


def objects(queries):
    entries = sorted(set(queries))
    lines = git("cat-file", "--batch-check=%(objectname) %(objecttype)",
                data="\n".join(entries) + "\n")
    require(len(entries) == len(lines), "batch length")
    result = {}
    for name, row in zip(entries, lines):
        require(re.fullmatch("[0-9a-f]{40} (blob|tree|commit)", row), f"{name} returned {row}")
        result[name] = row
    return result


def references(source):
    for item in NAME.findall(source.replace(r"\_", "_")):
        name = item.rstrip("./")
        if name in ("su4_chord.py", "su4_onset.py"):  # two pairs named by suffix in 06
            yield from ("verify/" + prefix + name for prefix in ("check_", "audit_"))
        elif "/" in name:
            yield name
        else:
            yield ("verify/" if name.endswith(".py") else "lean/") + name


def edition(paper, labels, name):
    default, special = EDITIONS[paper]
    match = [rev for rev, pattern in special if re.fullmatch(pattern, Path(name).name)]
    require(len(match) <= 1, f"ambiguous edition for {paper} {name}")
    rev = match[0] if match else default
    require(rev in labels, f"{paper} does not cite {rev} for {name}")
    return rev


def braced(text, start):
    """Read one balanced group, for the title conventions of this collection."""
    i = text.index("{", start)
    depth = 1
    for j in range(i + 1, len(text)):
        depth += (text[j] == "{") - (text[j] == "}")
        if depth == 0:
            return text[i + 1:j]
    raise ValueError("unclosed brace in title")


def title_key(title):
    body = re.sub(r"\\(?:mathbf|mathrm|operatorname|mathbb|mathcal|text|rm|textrm)\b", "", title)
    return re.sub("[^a-z0-9]", "", body.lower())


def bibliographies(text, ancestors):
    cited = []
    for slug, source in text.items():
        for part in re.split(r"\\bibitem\b", source)[1:]:
            item = part.split(r"\end{thebibliography}")[0]
            hits = re.findall(r"(?:/blob/([0-9a-f]{7,40})/)?paper/([\w-]+)\.pdf", item)
            if not hits:
                continue
            (rev, name), = hits
            for short in LABEL.findall(item):
                rev = rev or short
                require(rev.startswith(short), f"printed label and link differ in {slug}")
            require(rev and (len(rev) < 40 or rev in ancestors), f"unresolved reference in {slug}")
            title = braced(item, item.index(r"\emph"))
            cited.append((slug, f"{rev}:paper/{name}", title))
    keys = sorted({key for _, key, _ in cited})
    objects([key + ".pdf" for key in keys])
    data = "".join(key + ".tex\n" for key in keys).encode()
    raw = subprocess.check_output(["git", "cat-file", "--batch"], cwd=ROOT, input=data)
    stream = BytesIO(raw)
    titles = {}
    for key in keys:
        _, kind, size = stream.readline().split()
        require(kind == b"blob", f"expected source file {key}")
        doc = stream.read(int(size)).decode("utf-8")
        require(stream.read(1) == b"\n", "bad batch delimiter")
        start = doc.index(r"\title") + len(r"\title")
        if doc[start] == "[":
            start = doc.index("]", start)
        titles[key] = braced(doc, start)
    for slug, key, printed in cited:
        require(title_key(printed) == title_key(titles[key]), f"{slug} title differs from {key}")
    print(f"{len(cited)} bibliography titles match {len(titles)} cited versions after normalization.")


def main():
    text = {p.stem: p.read_text(encoding="utf-8") for p in PAPER.glob("*.tex")}
    require(set(EDITIONS) <= text.keys(), "incomplete collection")
    labels = {tag for doc in text.values() for tag in LABEL.findall(doc)}
    ancestors = set(git("rev-list", "HEAD"))
    for tag, row in objects(labels).items():
        name, kind = row.split()
        require(kind == "commit" and name.startswith(tag) and name in ancestors,
                f"{tag} is not an ancestor")
    print(f"{len(labels)} distinct printed revision labels resolve to ancestor commits.")
    bibliographies(text, ancestors)
    current = {f"HEAD:{p}" for doc in text.values() for p in references(doc)}
    lead = []
    for slug in EDITIONS:
        doc = text[slug]
        for included in re.findall(r"\\input\{([\w-]+)\.tex\}", doc):
            doc += "\n" + text[included]
        cited = set(LABEL.findall(doc))
        paths = sorted({p for p in references(doc) if not p.startswith("paper/")})
        for path in paths:
            lead.append((slug, edition(slug, cited, path), path))
    ids = objects(current | {f"{rev}:{p}" for _, rev, p in lead})
    for slug, rev, p in lead:
        require(ids[f"{rev}:{p}"] == ids[f"HEAD:{p}"], f"changed {p} in {slug} since {rev}")
    print(f"{len(current)} distinct file and directory names exist in this revision.")
    print(f"{len(lead)} code and guide references in seven papers match the cited editions.")


if __name__ == "__main__":
    main()
