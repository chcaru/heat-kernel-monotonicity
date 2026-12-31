"""Build the Lean project, audit all declarations and check the finite tables."""
from __future__ import annotations

import argparse
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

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


def source_lines(modules, root=LEAN):
    """Fingerprint exactly the local source units visited, normalizing line endings."""
    for m in sorted(modules | {"ClassificationStatement", "StatementAudit"}):
        require(re.fullmatch(r"(?:PolarHeat\.\w+|ClassificationStatement|StatementAudit)", m),
                f"Unexpected module {m}")
        rel = m.replace(".", "/") + ".lean"
        src = (root / rel).read_text(encoding="utf-8").encode("utf-8")
        yield f"{sha256(src).hexdigest()}  {rel}"


def check_scope(text, root=LEAN):
    """Compare the statement types, including implicit terms, to the reviewed inventories."""
    outer = {
        "from_roots": 211, "from_lattice": 75,
        "from_face": 133, "from_cancellation": 167,
        "oriented_unit": 44, "oriented_limit": 98,
        "compact_kernel": 83, "compact_tests": 110,
        "component_kernel": 71, "component_tests": 64,
        "from_volume": 210, "bad_time": 57, "ordinary_kernel": 56,
        "component_log": 53, "component_growth": 93,
        "component_distant": 93, "component_cover": 61,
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
    require(list(source_lines(modules, root)) == reviewed,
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
    require(text.splitlines().count("theorem entries\t19166\trepeated\t131") == 1 and
            len(theorems) == 19035, "Unexpected number of distinct or generated theorem entries")
    require(reader_names <= theorems, "A reader proof is absent from the expression graph")
    inventory = HERE / "verify" / "reader-routes.tsv"
    lines = inventory.read_text(encoding="utf-8").splitlines()
    require(lines[0] == "reader\tgoal\tpath" and len(lines) == 565 + 1, "Route inventory changed")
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
    require(direct == 415, "Unexpected direct reference count")
    print(f"Verified {len(lines)-1} proof routes from {len(by_reader)} readers ({direct} direct).")


def check_controls(report, reader_names):
    """Confirm that four different kinds of drift would fail this audit."""
    def reject(label, check, reason):
        with redirect_stdout(StringIO()):
            try:
                check()
            except SystemExit as failure:
                if reason not in str(failure):
                    raise
            else:
                raise SystemExit("Missed control: " + label)
        print("Rejected control:", label)

    # Retain all counts while substituting one name in a recorded signature.
    term = ("term\tClassificationStatement.from_roots\tdefinition\t"
            "PolarHeat.LeastLengthTests\tPolarHeat.Riemann.Affine.Good")
    require(report.count(term + "\n") == 1, "Expected one Good definition in from_roots")
    reject("substituted term", lambda: check_scope(report.replace(term, term + "Changed")),
           "Reader dependencies changed")

    # Leave the statement untouched and remove a direct proof reference.
    row = next(s for s in report.splitlines()
               if s.startswith("uses\tproof\tClassificationStatement.from_volume\t"))
    cut = row.replace("\tPolarHeat.Riemann.TensorIsometry.volume_order", "")
    require(len(cut) < len(row), "Missing reference for the control")
    reject("omitted proof link", lambda: check_routes(report.replace(row, cut), reader_names),
           "Review direct proof references")

    # Change the repeated-entry count without touching the distinct names.
    bad = re.sub(r"(\trepeated\t)\d+\n", r"\g<1>-1\n", report, count=1)
    reject("incorrect repetition count", lambda: check_routes(bad, reader_names),
           "Unexpected number")

    # Change the meaning of Good in an isolated copy, preserving all names.
    with TemporaryDirectory() as temp:
        tree = Path(temp)
        entries = (HERE / "verify" / "statement-sources.sha256").read_text(encoding="utf-8")
        for row in entries.splitlines():
            path = Path(row.split("  ", 1)[1])
            require(not path.is_absolute() and ".." not in path.parts and not path.drive,
                    "Invalid source path")
            (tree / path).parent.mkdir(parents=True, exist_ok=True)
            (tree / path).write_bytes((LEAN / path).read_bytes())
        target = tree / "PolarHeat" / "LeastLengthTests.lean"
        src = target.read_text(encoding="utf-8")
        changed = src.replace("0 < t ∧ ∀ γ", "0 ≤ t ∧ ∀ γ", 1)
        require(changed != src, "Missing positive-time predicate for the control")
        target.write_text(changed, encoding="utf-8")
        reject("changed time predicate", lambda: check_scope(report, tree),
               "A reader or defining source changed")


def check_public_types():
    """Typecheck complete proposed signatures against the three compiled constants."""
    path = HERE / "verify" / "ReviewClaims.lean"
    src = path.read_text(encoding="utf-8")
    names = ["from_roots", "from_volume", "from_lattice"]
    require(len(re.findall(r"^example ", src, re.M)) == 19 and
            re.findall(r"^  @ClassificationStatement\.(\w+)$", src, re.M) == names,
            "Public signature tests changed")
    require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", src),
            "Inspect the public signature checks")
    run("lake", "env", "lean", str(path))
    print("Checked 19 Lean examples, including three complete public types.")

    # Ask Lean itself to reject a changed table row and a changed quantifier.
    # The first edit must fail at the simplex test. The second must make
    # all three complete types fail. Do not count syntax or import failures.
    edits = [("m = 4 ∧ d = 2", "m = 4 ∧ d = 3"),
             ("Function.Injective t", "Function.Surjective t")]
    for old, new in edits:
        require(src.count(old) == 1, "Expected one occurrence of " + old)
        src = src.replace(old, new)
    with TemporaryDirectory(prefix="paper03-types-") as tmp:
        bad = Path(tmp) / path.name
        bad.write_text(src, encoding="utf-8")
        p = subprocess.run(["lake", "env", "lean", str(bad)], cwd=LEAN,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8",
                           env=dict(os.environ, LEAN_ABORT_ON_PANIC="1"))
        errors = re.findall(r"error: Type mismatch\s+([^\r\n]+)", p.stdout)
        expected = ["Iff.rfl", *["@ClassificationStatement." + n for n in names]]
        require(p.returncode == 1 and errors == expected and "d = 3" in p.stdout,
                "Expected four specific type errors in the changed copy\n" + p.stdout)
    print("Lean rejected the changed covering degree and all three changed time conditions.")


def check_lean():
    sources = sorted((LEAN / "PolarHeat").rglob("*.lean"))
    modules = {p.relative_to(LEAN).with_suffix("").as_posix().replace("/", ".") for p in sources}
    umbrella = LEAN / "PolarHeat.lean"
    imports = re.findall(r"^import (PolarHeat\.\S+)$", umbrella.read_text(encoding="utf-8"), re.M)
    require(len(imports) == len(modules) == 3997 and set(imports) == modules, "Import inventory changed")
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
    for script, n in [("Audit", 1320), ("ClassificationStatement", 196)]:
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
            require(set(loaded) == modules | {"PolarHeat"} and len(loaded) == 3998, "Missing imports")
            require("3998 modules, 24865 declarations, 18968 theorem entries" in out and
                    "101700 reachable constants, only propext, Classical.choice, Quot.sound" in out, out)
        print("\n".join(line for line in out.splitlines() if not line.startswith("imported ")))
    check_public_types()
    report = run("lake", "env", "lean", "StatementAudit.lean")
    check_scope(report)
    check_routes(report, reader_names)
    check_controls(report, reader_names)
    result = run("lake", "env", "lean", "Dependencies.lean")
    require(len(set(re.findall(r"^verified dependency .*", result, re.M))) == 3470, result)
    print(result.strip())


def check_tables():
    for args in [["verify/check_classification.py"], ["verify/audit_classification.py"],
                 ["verify/check_global.py"], ["symmetric/exceptional.py"],
                 ["symmetric/exceptional.py", "--orbits"],
                 ["symmetric/verify/cross_terms.py"]]:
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
