"""Build, audit and optionally replay the classical and spin proof libraries of paper 02.

Run from a clean source checkout with the locked mathlib cache. The core
build and audit need only Lake and Lean. The two additional replay tools
are pinned in EXTERNAL.md. Use --spin for the spin library. All logs go to a new output directory.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from time import monotonic

from check_external_kernels import ALLOWED, EXE, check_tools, compile_module, environment
from check_first_foot import LEAN

AUDITS = {"ClassicalGroups": "ClassicalAudit.lean", "SpinCover": "SpinAudit.lean"}
EXPORT = Path(__file__).resolve().with_name("ExportClassical.lean")


def require(ok, *detail):
    if not ok:
        raise SystemExit(" ".join(map(str, detail)))


def run(out, stem, args, env, *, report=False):
    log = out / (stem + ".log")
    tic = monotonic()
    print("+", *args, flush=True)
    with log.open("xb") as dest:
        p = subprocess.run(args, cwd=LEAN, stdout=dest, stderr=subprocess.STDOUT, env=env)
    require(p.returncode == 0, stem, "exit", p.returncode, log)
    print(f"{stem} passed in {monotonic()-tic:.1f} s", flush=True)
    return log.read_text(encoding="utf-8") if report else log


def required(root):
    return set(re.findall(r"^#print axioms (\S+)$", (LEAN / AUDITS[root]).read_text(encoding="utf-8"), re.M))


def census(root):
    base = LEAN / root
    return {root, *(".".join(path.relative_to(LEAN).with_suffix("").parts)
                    for path in base.rglob("*.lean"))}


def audit(root, out, env):
    stem = "spin-audit" if root == "SpinCover" else "classical-audit"
    report = run(out, stem, ["lean", AUDITS[root]], env, report=True)
    require(not re.search(r"\b(warning|error):", report), f"Inspect {stem}.log")
    entries = re.findall(r"'(\S+)' depends on axioms:\s*\[([^\]]*)\]", report)
    names = required(root)
    require(names and len(entries) == len(names) and {n for n, _ in entries} == names,
            "Incomplete axiom report")
    for n, deps in entries:
        require({s.strip() for s in deps.split(",")} <= ALLOWED, "Unexpected axiom in", n)
    imports = set(re.findall(rf"^imported ({root}(?:\.\S+)?)$", report, re.M))
    require(imports == census(root), "Missing or stray module", sorted(imports ^ census(root)))
    counts = re.findall(r"^(\d+) modules, (\d+) declarations, (\d+) theorem entries$",
                        report, re.M)
    require(len(counts) == 1 and "only propext, Classical.choice, Quot.sound" in report,
            "Missing traversal summary")
    paths = [line for line in report.splitlines() if line.startswith("verified path ")]
    require(paths, "No dependency path checks")
    print(len(imports), "new modules,", len(names), "selected statements,", len(paths),
          "proof paths. Combined library counts", counts[0], flush=True)
    return dict(library=root, modules=len(imports), named_statements=len(names),
                references=len(paths), import_counts=list(map(int, counts[0])))


def fresh(root, out, env):
    transcript = run(out, "leanchecker", ["leanchecker", "--fresh", "--verbose", root],
                     env, report=True)
    require(transcript.strip() == f"replaying {root} with --fresh", "Inspect leanchecker.log")


def lean4lean(root, out, env, tools):
    exe = tools / "lean4lean" / ".lake" / "build" / "bin" / ("lean4lean" + EXE)
    # This Lean4Lean revision expands a target to all modules with that prefix.
    # --fresh takes one module, so give it a distinct root with exactly one import.
    target = "Check" + root + "Imports"
    wrapper = out / (target + ".lean")
    wrapper.write_text(f"import {root}\n", encoding="utf-8")
    compile_module(wrapper, env)
    log = run(out, "lean4lean", [str(exe), "--fresh", "--verbose", target], env)
    found = set()
    names = required(root)
    final = ""
    with log.open(encoding="utf-8") as src:
        require(src.readline().strip() == f"replaying {target} with --fresh",
                "Missing Lean4Lean replay marker")
        for line in src:
            final = line.strip()
            if line.startswith("adding thmDecl "):
                decl = line.removeprefix("adding thmDecl ").strip()
                if decl in names:
                    found.add(decl)
    require(re.fullmatch(r"checked [1-9]\d* declarations", final), "Missing success marker")
    require(found == names, "Lean4Lean missing statements", sorted(names-found))
    print("Lean4Lean", final, flush=True)


def export(root, out, env, tools):
    lib = tools / "lean4export" / ".lake" / "build" / "lib" / "lean"
    require((lib / "Export.olean").is_file(), "Build lean4export first")
    environ = dict(env, LEAN_PATH=env["LEAN_PATH"] + os.pathsep + str(lib))
    data = out / (root + ".ndjson")
    with data.open("xb") as dst:
        p = subprocess.run(["lean", "--run", str(EXPORT), root, *sorted(required(root))],
                           cwd=LEAN, env=environ,
                           stdout=dst, stderr=subprocess.PIPE, encoding="utf-8")
    (out / "export.log").write_text(p.stderr, encoding="utf-8")
    require(p.returncode == 0, p.stderr)
    m = re.search(r"Selected (\d+) project modules, (\d+) declarations", p.stderr)
    require(m and int(m[1]) == len(census(root)), "Export and file counts disagree", p.stderr)
    t = re.search(r"Exported (\d+) constants including dependencies", p.stderr)
    require(t and int(t[1]) >= int(m[2]), "Missing export total")
    with data.open("rb") as src:
        meta = json.loads(src.readline())["meta"]
    require(meta["format"]["version"] == "3.1.0" and meta["lean"]["version"] == "4.32.2",
            "Unexpected export format or Lean version")
    print(p.stderr.strip(), flush=True)
    return data, int(t[1])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path, required=True, help="new directory for logs")
    p.add_argument("--spin", action="store_true", help="select SpinCover and SpinAudit")
    p.add_argument("--fresh", action="store_true", help="replay the library and imports with leanchecker")
    p.add_argument("--tools", type=Path, help="parent of the three pinned tool trees")
    p.add_argument("--nanoda", action="store_true", help="export and type-check in Rust")
    p.add_argument("--lean4lean", action="store_true", help="replay with Lean4Lean")
    p.add_argument("--jobs", type=int, default=2, help="Nanoda threads")
    args = p.parse_args()
    root = "SpinCover" if args.spin else "ClassicalGroups"
    require(args.jobs > 0, "Expected a positive thread count")
    tools = args.tools.resolve() if args.tools else None
    if args.nanoda or args.lean4lean:
        require(tools, "Select the pinned tool directory with --tools")
        check_tools(tools)
    out = args.output.resolve()
    out.mkdir(parents=True)
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
    build = run(out, "build", ["lake", "build", root, "ProofAudit"], env, report=True)
    require(not re.search(r"\b(?:warning|error)(?:\([^)]*\))?: (?:ClassicalGroups|SpinCover)", build),
            "Inspect library diagnostics in build.log")
    env = environment(out)
    results = audit(root, out, env)
    if args.fresh:
        fresh(root, out, env)
        results["leanchecker"] = True
    if args.nanoda:
        import check_external_kernels as ext
        data, total = export(root, out, env, tools)
        # The common negative control replaces the proof by its type in
        # a copy. Choose a theorem in this library.
        ext.TARGET = ("HeatKernel.Spin.spin_cold" if args.spin else
                      "HeatKernel.ClassicalGroups.Polar.specialOrthogonal")
        ext.nanoda(tools, out, data, total, required(root), args.jobs)
        results["nanoda"] = total
    if args.lean4lean:
        lean4lean(root, out, env, tools)
        results["lean4lean"] = True
    (out / "report.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print("All selected checks passed.")


if __name__ == "__main__":
    main()
