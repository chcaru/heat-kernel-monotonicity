"""Build the Lean project, audit all declarations and check the finite tables."""
from __future__ import annotations

import argparse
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
    if proc.returncode or re.search(r"\b(?:warning|error):", proc.stdout):
        raise SystemExit(proc.stdout or f"Failed with exit code {proc.returncode}")
    return proc.stdout


def check_scope(text):
    """Compare the outer statements with the reviewed inventory, including implicit terms."""
    counts = {"from_roots": 211, "from_lattice": 75, "general": 139, "excluded": 138,
              "general_conditional": 413, "excluded_conditional": 334}
    roots = {"from_roots", "from_lattice"}
    lines = []
    for name, size in counts.items():
        prefix = "ClassificationStatement." + name
        entries = [s.split("\t")[2:] for s in text.splitlines() if s.startswith("term\t" + prefix + "\t")]
        require(len(entries) == len({e[2] for e in entries}) == size, f"Unexpected terms in {name}")
        require(text.splitlines().count(f"checked\t{prefix}\t{size}") == 1, f"No census for {name}")
        if name in roots:
            lines.extend("\t".join([name, *e]) for e in entries)
        print(f"Statement audit of {name} reached {size} local declarations.")
    expected = (HERE / "verify" / "statement-scope.tsv").read_text(encoding="utf-8").splitlines()
    require(["reader\tkind\tmodule\tname", *sorted(lines)] == expected,
            "Reader dependencies changed. Review the two statements and statement-scope.tsv.")


def check_lean():
    sources = sorted((LEAN / "PolarHeat").rglob("*.lean"))
    modules = {p.relative_to(LEAN).with_suffix("").as_posix().replace("/", ".") for p in sources}
    umbrella = LEAN / "PolarHeat.lean"
    imports = re.findall(r"^import (PolarHeat\.\S+)$", umbrella.read_text(encoding="utf-8"), re.M)
    require(len(imports) == len(modules) == 3906 and set(imports) == modules, "Import inventory changed")
    for src in [*sources, umbrella, LEAN / "ClassificationStatement.lean",
                LEAN / "StatementAudit.lean"]:
        bad = re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b",
                        src.read_text(encoding="utf-8"))
        require(not bad, f"Inspect {src}: {bad}")
    version = run("lake", "env", "lean", "--version")
    print(version.strip())
    require("version 4.32.2," in version, "Lean toolchain mismatch")
    print(run("lake", "build").strip().splitlines()[-1])
    for script, n in [("Audit", 1246), ("ClassificationStatement", 183)]:
        args = [] if script == "Audit" else ["-o", ".lake/build/lib/lean/ClassificationStatement.olean"]
        out = run("lake", "env", "lean", *args, script + ".lean")
        found = re.findall(r"'(\S+)' depends on axioms:\s*\[([^\]]*)\]", out)
        require(len(found) == len({name for name, _ in found}) == n, out)
        if script == "Audit":
            require(PROPEXT_ONLY <= {name for name, _ in found}, "Missing computation")
        for name, axioms in found:
            expected = {"propext"} if name in PROPEXT_ONLY else AXIOMS
            require(set(re.split(r",\s*", axioms)) == expected, name)
        if script == "Audit":
            loaded = re.findall(r"^imported (\S+)$", out, re.M)
            require(set(loaded) == modules | {"PolarHeat"} and len(loaded) == 3907, "Missing imports")
            require("3907 modules, 24669 declarations, 18796 theorem entries" in out and
                    "101426 reachable constants, only propext, Classical.choice, Quot.sound" in out, out)
        print("\n".join(line for line in out.splitlines() if not line.startswith("imported ")))
    check_scope(run("lake", "env", "lean", "StatementAudit.lean"))
    result = run("lake", "env", "lean", "Dependencies.lean")
    require(len(set(re.findall(r"^verified dependency .*", result, re.M))) == 3344, result)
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
