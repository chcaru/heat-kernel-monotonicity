"""Build the Lean project, audit all declarations and check the finite tables."""
from __future__ import annotations

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parents[1]
LEAN = HERE / "lean"
ROOT = HERE.parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Kernel reduction proves these finite identities using only propositional
# extensionality. Pin the smaller closure as strictly as the ordinary one.
PROPEXT_ONLY = {
    "PolarHeat.Exceptional.Table.residues",
    "PolarHeat.Exceptional.Table.columns_six",
    "PolarHeat.Exceptional.Table.columns_seven",
    "PolarHeat.Exceptional.Table.columns_eight",
    "PolarHeat.Exceptional.Table.balanced",
    "PolarHeat.Exceptional.Table.prices",
    "PolarHeat.Exceptional.Diagram.counts",
    "PolarHeat.Exceptional.Ray.bins6",
    "PolarHeat.Exceptional.Ray.bins7",
}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(*args, wd=LEAN):
    print("+", *args, flush=True)
    proc = subprocess.run(args, cwd=wd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          encoding="utf-8", env=dict(os.environ, LEAN_ABORT_ON_PANIC="1",
                                                    PYTHONOPTIMIZE="", PYTHONUTF8="1"))
    if proc.returncode or re.search(r"\b(?:warning|error)(?:\([^)]*\))?:", proc.stdout):
        raise SystemExit(proc.stdout or f"Failed with exit code {proc.returncode}")
    return proc.stdout


def source_lines(modules):
    """Fingerprint exactly the local source units visited, normalizing line endings."""
    for m in sorted(modules | {"ClassificationStatement", "StatementAudit"}):
        require(re.fullmatch(r"(?:PolarHeat\.\w+|ClassificationStatement|StatementAudit)", m),
                f"Unexpected module {m}")
        rel = m.replace(".", "/") + ".lean"
        src = (LEAN / rel).read_text(encoding="utf-8").encode("utf-8")
        yield f"{sha256(src).hexdigest()}  {rel}"


def check_scope(text):
    """Compare the statement types, including implicit terms, to the reviewed inventories."""
    outer = {
        "from_roots": 211, "from_lattice": 75,
        "from_face": 133, "from_cancellation": 167,
        "oriented_unit": 44, "oriented_limit": 98,
        "compact_kernel": 83, "compact_tests": 110,
        "component_kernel": 71, "component_tests": 64,
    }
    controls = {"general": 139, "excluded": 138,
                "general_conditional": 413, "excluded_conditional": 334}
    lines, modules = [], set()
    census = outer | controls
    reports = re.findall(r"^checked\tClassificationStatement\.(\S+)\t(\d+)$", text, re.M)
    require(len(reports) == len(census) and {n: int(v) for n, v in reports} == census,
            "Unexpected set or size of statement inventories")
    terms = [s for s in text.splitlines() if s.startswith("term\t")]
    for name, size in census.items():
        prefix = "ClassificationStatement." + name
        entries = [s.split("\t")[2:] for s in terms if s.startswith("term\t" + prefix + "\t")]
        require(all(len(e) == 3 for e in entries) and len(entries) == len({e[2] for e in entries}) == size,
                f"Unexpected terms in {name}")
        if name in outer:
            lines.extend("\t".join([name, *e]) for e in entries)
            modules.update(e[1] for e in entries)
        print(f"Statement audit of {name} reached {size} local declarations.")
    expected = (HERE / "verify" / "statement-scope.tsv").read_text(encoding="utf-8").splitlines()
    require(["reader\tkind\tmodule\tname", *sorted(lines)] == expected,
            "Reader dependencies changed. Review the statements and statement-scope.tsv.")
    reviewed = (HERE / "verify" / "statement-sources.sha256").read_text(encoding="utf-8").splitlines()
    require(list(source_lines(modules)) == reviewed,
            "A reader or defining source changed. Review it before updating statement-sources.sha256.")
    print(f"Reviewed statement sources match ({len(reviewed)} files).")


def proof_graph(text):
    graph, theorems = {}, set()
    for line in text.splitlines():
        if line.startswith("uses\t"):
            _, tag, caller, *targets = line.split("\t")
            require(tag in {"proof", "value"}, f"Invalid node kind {tag}")
            if tag == "proof":
                theorems.add(caller)
            require(caller not in graph, f"Duplicate proof node {caller}")
            graph[caller] = sorted(set(targets))
    return graph, theorems


def shortest(graph, start):
    parents = {start: None}
    queue = [start]
    for here in queue:
        for dst in graph.get(here, ()):
            if dst not in parents:
                parents[dst] = here
                queue.append(dst)
    return parents


def path_to(parents, goal):
    path = []
    while goal is not None:
        path.append(goal)
        goal = parents[goal]
    return path[::-1]


def check_routes(text, reader_names):
    """Require reviewed dependency paths in compiled proofs, independently of type traversal."""
    graph, theorems = proof_graph(text)
    require(text.splitlines().count("theorem entries\t19038\trepeated\t128") == 1 and
            len(theorems) == 18910, "Unexpected number of distinct or generated theorem entries")
    require(reader_names <= theorems, "A reader proof is absent from the expression graph")
    inventory = HERE / "verify" / "reader-routes.tsv"
    lines = inventory.read_text(encoding="utf-8").splitlines()
    require(lines[0] == "reader\tgoal\tpath" and len(lines) == 508 + 1, "Route inventory changed")
    by_reader = {}
    for row in lines[1:]:
        name, goal, steps = row.split("\t")
        source = "ClassificationStatement." + name
        target = "PolarHeat." + goal
        require(target in theorems, f"Target is not a theorem {target}")
        require(source in reader_names, f"Unknown reader {name}")
        entries = by_reader.setdefault(source, {})
        require(target not in entries, f"Duplicate route {row}")
        entries[target] = steps
    require(by_reader.keys() == reader_names, "Unexpected number of readers with reviewed paths")
    direct = 0
    for source, targets in by_reader.items():
        refs = {n for n in graph[source] if n.startswith("PolarHeat.") and n in theorems}
        expect = {target for target, path in targets.items() if path.count(" -> ") == 1}
        require(refs == expect, f"Review direct proof references from {source}")
        direct += len(refs)
        parents = shortest(graph, source)
        for target, steps in targets.items():
            require(target in parents, f"Missing proof path {source} -> {target}")
            path = path_to(parents, target)
            require(" -> ".join(path) == steps, f"Review the changed proof path {source} -> {target}")
    require(direct == 407, "Unexpected direct reference count")
    print(f"Verified {len(lines)-1} proof routes from {len(by_reader)} readers ({direct} direct).")


def check_lean():
    sources = sorted((LEAN / "PolarHeat").rglob("*.lean"))
    modules = {p.relative_to(LEAN).with_suffix("").as_posix().replace("/", ".") for p in sources}
    umbrella = LEAN / "PolarHeat.lean"
    imports = re.findall(r"^import (PolarHeat\.\S+)$", umbrella.read_text(encoding="utf-8"), re.M)
    require(len(imports) == len(modules) == 3942 and set(imports) == modules, "Import inventory changed")
    for src in [*sources, umbrella, LEAN / "ClassificationStatement.lean",
                LEAN / "StatementAudit.lean"]:
        bad = re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b",
                        src.read_text(encoding="utf-8"))
        require(not bad, f"Inspect {src}: {bad}")
    version = run("lake", "env", "lean", "--version")
    print(version.strip())
    require("version 4.32.2," in version, "Lean toolchain mismatch")
    print(run("lake", "build").strip().splitlines()[-1])
    reader_names = set()
    for script, n in [("Audit", 1272), ("ClassificationStatement", 189)]:
        args = [] if script == "Audit" else ["-o", ".lake/build/lib/lean/ClassificationStatement.olean"]
        out = run("lake", "env", "lean", *args, script + ".lean")
        found = re.findall(r"'(\S+)' depends on axioms:\s*\[([^\]]*)\]", out)
        require(len(found) == len({name for name, _ in found}) == n, out)
        if script == "ClassificationStatement":
            reader_names = {name for name, _ in found}
        if script == "Audit":
            require(PROPEXT_ONLY <= {name for name, _ in found}, "Missing computation")
        for name, axioms in found:
            expected = {"propext"} if name in PROPEXT_ONLY else AXIOMS
            require(set(re.split(r",\s*", axioms)) == expected, name)
        if script == "Audit":
            loaded = re.findall(r"^imported (\S+)$", out, re.M)
            require(set(loaded) == modules | {"PolarHeat"} and len(loaded) == 3943, "Missing imports")
            require("3943 modules, 24721 declarations, 18847 theorem entries" in out and
                    "101521 reachable constants, only propext, Classical.choice, Quot.sound" in out, out)
        print("\n".join(line for line in out.splitlines() if not line.startswith("imported ")))
    report = run("lake", "env", "lean", "StatementAudit.lean")
    check_scope(report)
    check_routes(report, reader_names)
    result = run("lake", "env", "lean", "Dependencies.lean")
    require(len(set(re.findall(r"^verified dependency .*", result, re.M))) == 3419, result)
    print(result.strip())


def check_tables():
    for args in [["verify/check_classification.py"], ["verify/audit_classification.py"],
                 ["verify/check_global.py"], ["symmetric/exceptional.py"],
                 ["symmetric/exceptional.py", "--orbits"]]:
        print(run(sys.executable, "-X", "utf8", *args, wd=ROOT).strip())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="also replay all imports with leanchecker")
    args = parser.parse_args()
    check_lean()
    check_tables()
    if args.fresh:
        result = run("lake", "env", "leanchecker", "--fresh", "--verbose", "PolarHeat")
        require("replaying PolarHeat with --fresh" in result, result)
        print(result.strip())
    print("Paper 03 checks passed.")


if __name__ == "__main__":
    main()
