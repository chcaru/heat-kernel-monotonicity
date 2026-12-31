"""Recheck the project and all reader statements with three implementations.

See symmetric/VERIFY.md for the pinned tools and build instructions. Run from a
fresh build of the project. All generated files go to a new output directory.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from concurrent.futures import ThreadPoolExecutor

LEAN = Path(__file__).resolve().parents[1] / "lean"
AXIOMS = "propext, Classical.choice, Quot.sound"


def run(*args: str) -> str:
    return subprocess.check_output(args, cwd=LEAN, encoding="utf-8")


REVISIONS = {
    "lean4lean": "779c51fdea49c57c60f8039703605faae126b17f",
    "lean4export": "86e4a339507466921dc8c5417c8cb1de1ce7df60",
    "nanoda": "7aa17cf6d5aca6a298db935f5a317076db2d1e25",
}
ROOT = "HeatStatements"
CONTROLS = (
    "ClassificationStatement.torus",
    "ClassificationStatement.from_lattice",
    "ClassificationStatement.from_curvature",
    "ClassificationStatement.from_roots",
    "ClassificationStatement.face_expansion",
    "ClassificationStatement.cancellation",
    "ClassificationStatement.from_face",
    "ClassificationStatement.from_cancellation",
    "ClassificationStatement.oriented_limit",
    "ClassificationStatement.component_tests",
    "ClassificationStatement.from_volume",
    "ClassificationStatement.component_cover",
    "ClassificationStatement.component_distant",
    "ClassificationStatement.component_growth",
)
ALLOWED = set(AXIOMS.split(", "))
EXE = ".exe" if os.name == "nt" else ""
EXPORTER = Path(__file__).resolve().with_name("ExportProject.lean")


# Audit.lean inspects the axiom closures of construction data as well as proofs.
# These names must be definitions. Every other requested name must be a theorem.
DEFINITIONS = {
    "PolarHeat.Riemann.Coordinates.restricted",
    "PolarHeat.Riemann.ProductMetric.diffeo",
    "PolarHeat.Riemann.Pullback.liftedMetric",
    "PolarHeat.Riemann.Reflections.metricRoots",
    "PolarHeat.Riemann.Reflections.pair",
    "PolarHeat.Riemann.Reflections.radialMetric",
    "PolarHeat.Riemann.Reflections.restricted",
    "PolarHeat.RotationGroup.Subrotation.Model.restricted",
    "PolarHeat.Round.Frames.restricted",
    "PolarHeat.SymmetricPair.Orbit.Leaf.restricted",
    "PolarHeat.SymmetricPair.Orbit.Panel.deck",
    "PolarHeat.SymmetricPair.Orbit.flats",
    "PolarHeat.SymmetricPair.frame",
    "PolarHeat.SymmetricPair.metric_product",
}


def check_names(tool: str, names: set[str], theorems: set[str], definitions: set[str]) -> None:
    require(DEFINITIONS <= names, "Construction absent from the audit")
    require(definitions == DEFINITIONS,
            f"{tool} definition mismatch: {sorted(definitions ^ DEFINITIONS)[:12]}")
    expected = names - DEFINITIONS
    require(theorems == expected,
            f"{tool} theorem mismatch: {sorted(theorems ^ expected)[:12]}")
    print(f"{tool} identified all {len(theorems)} theorems and {len(definitions)} definitions.")


def require(ok: bool, message: str) -> None:
    if not ok:
        raise SystemExit(message)


def check_tools(tools: Path) -> None:
    for directory, revision in REVISIONS.items():
        git = ["git", "-C", str(tools / directory)]
        head = subprocess.check_output([*git, "rev-parse", "HEAD"]).decode().strip()
        require(head == revision, f"Unexpected {directory} revision {head}")
        subprocess.run([*git, "diff", "--exit-code", "--quiet", "HEAD", "--"], check=True)
        print(directory, revision)


def environment(readers: Path) -> dict[str, str]:
    keys = ("PATH", "LEAN_SYSROOT", "LEAN_PATH", "LEAN_SRC_PATH",
            "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH")
    code = ("import json, os; "
            f"print(json.dumps({{k:os.environ[k] for k in {keys!r} if k in os.environ}}))")
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
    env.update(json.loads(subprocess.check_output(
        ["lake", "env", sys.executable, "-c", code], cwd=LEAN, env=env)))
    env["LEAN_PATH"] = os.pathsep.join((str(readers), env["LEAN_PATH"]))
    return env


def compile_module(source: Path, env: dict[str, str]) -> str:
    result = subprocess.run(
        ["lean", "--root=" + str(source.parent), "-o", str(source.with_suffix(".olean")),
         str(source)], cwd=LEAN, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        encoding="utf-8")
    report = result.stdout
    if result.returncode or re.search(r"\b(?:warning|error)(?:\([^)]*\))?:", report):
        raise SystemExit(f"Cannot build {source.name}\n{report}")
    return report


def build_readers(out: Path, env: dict[str, str]) -> tuple[list[str], set[str]]:
    modules, names = [], set()
    folder = out / "readers"
    for source in sorted(LEAN.glob("*Statement.lean")):
        file = folder / source.name
        shutil.copyfile(source, file)
        modules.append(source.stem)
        printed = re.findall(r"^#print axioms (\S+)$", file.read_text(encoding="utf-8"), re.M)
        expected = {source.stem + "." + n for n in printed}
        report = compile_module(file, env)
        file.with_suffix(".log").write_text(report, encoding="utf-8")
        entries = re.findall(r"'(\S+)' depends on axioms:\s*\[([^\]]*)\]", report)
        require(len(printed) == len(expected) == len(entries) > 0
                and {n for n, _ in entries} == expected, f"Reader mismatch in {file.name}")
        for n, deps in entries:
            require({x.strip() for x in deps.split(",")} <= ALLOWED, f"Unexpected axiom in {n}")
        names.update(expected)
        print(f"{file.name}: {len(expected)} statements")
    require(modules == ["ClassificationStatement"] and len(names) == 196, "Unexpected reader statement counts")
    imports = ["PolarHeat", *modules]
    root = folder / (ROOT + ".lean")
    root.write_text("".join(f"import {m}\n" for m in imports), encoding="utf-8")
    compile_module(root, env)
    print(f"Compiled {len(modules)} readers with {len(names)} statements and {ROOT}")
    audit = (LEAN / "Audit.lean").read_text(encoding="utf-8")
    names.update(re.findall(r"^#print axioms (\S+)$", audit, re.M))
    require(len(names) == 1516 and set(CONTROLS) <= names, "Unexpected cross-check set")
    return modules, names


def export(tools: Path, out: Path, env: dict[str, str], modules: list[str]) -> tuple[Path, int]:
    lib = tools / "lean4export" / ".lake" / "build" / "lib" / "lean"
    require((lib / "Export.olean").is_file(), "Build lean4export first")
    env = dict(env, LEAN_PATH=env["LEAN_PATH"] + os.pathsep + str(lib))
    data = out / (ROOT + ".ndjson")
    with data.open("xb") as dst:
        p = subprocess.run(["lean", "--run", str(EXPORTER), ROOT, *modules],
                           cwd=LEAN, env=env, stdout=dst, stderr=subprocess.PIPE,
                           encoding="utf-8")
    log = p.stderr.strip()
    print(log)
    (out / "export.log").write_text(log + "\n", encoding="utf-8")
    lines = log.splitlines()
    require(p.returncode == 0 and len(lines) == 4 and lines[0] ==
            "Selected 3998 project modules, 24865 declarations", "Export failed or module census changed")
    readers = re.fullmatch(r"Selected 1 reader modules, (\d+) declarations", lines[1])
    counts = re.fullmatch(r"Exporting (\d+) safe declarations, excluding (\d+) runtime companions", lines[2])
    require(readers and counts and int(readers[1]) >= 4 and
            sum(map(int, counts.groups())) == 24865 + int(readers[1]), "Export count mismatch")
    final = re.fullmatch(r"Exported (\d+) constants including dependencies", log.splitlines()[-1])
    require(final is not None and int(final[1]) >= int(counts[1]), "Missing export total")
    with data.open("rb") as src:
        meta = json.loads(src.readline())["meta"]
    require(meta["format"]["version"] == "3.1.0" and meta["lean"]["version"] == "4.32.2",
            "Unexpected export format or Lean version")
    return data, int(final[1])


def invalid_copy(data: Path, bad: Path, target: str) -> None:
    """Change only the proof term of the target theorem in a copy."""
    # In the pinned format, 'in' numbers interned names and 'thm' records
    # terms by expression index. Replace the proof by its proposition.
    names, changed = {0: ""}, 0
    with data.open("rb") as src, bad.open("xb") as dst:
        for line in src:
            if line.startswith(b'{"in":') and b'"str":' in line:
                row = json.loads(line)
                pre, atom = row["str"]["pre"], row["str"]["str"]
                if pre in names:
                    key = (names[pre] + "." if pre else "") + atom
                    if key == target or target.startswith(key + "."):
                        names[row["in"]] = key
            elif line.startswith(b'{"thm":'):
                thm = json.loads(line)["thm"]
                if names.get(thm["name"]) == target:
                    changed += 1
                    before = b'"value":' + str(thm["value"]).encode()
                    after = b'"value":' + str(thm["type"]).encode()
                    require(before != after and line.count(before) == 1, "Invalid control record")
                    line = line.replace(before, after)
            dst.write(line)
    require(changed == 1, "Expected one theorem for the negative control")


def nanoda(tools: Path, out: Path, data: Path, total: int, names: set[str], jobs: int) -> None:
    binary = tools / "nanoda" / "target" / "release" / ("nanoda_bin" + EXE)
    readback = out / "checked.txt"
    readback.touch(exist_ok=False)
    config = {
        "export_file_path": str(data), "use_stdin": False,
        "num_threads": jobs, "stack_size_bytes": 67108864,
        "permitted_axioms": sorted(ALLOWED), "unpermitted_axiom_hard_error": True,
        "nat_extension": True, "string_extension": True,
        "pp_declars": sorted(names), "pp_output_path": str(readback),
        "pp_to_stdout": False, "print_success_message": True,
    }

    def invoke(stem: str) -> tuple[int, str]:
        cfg = out / (stem + ".json")
        cfg.write_text(json.dumps(config, indent=2), encoding="utf-8")
        p = subprocess.run([str(binary), str(cfg)], cwd=out, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
        (out / (stem + ".log")).write_text(p.stdout, encoding="utf-8")
        return p.returncode, p.stdout.strip()

    code, message = invoke("nanoda")
    require(code == 0 and message == f"Checked {total} declarations with no errors", message)
    print("Nanoda:", message)
    txt = readback.read_text(encoding="utf-8")
    found = set(re.findall(r"^theorem ([\w.]+?)(?:\.\{|\s)", txt, re.M))
    definitions = set(re.findall(r"^def ([\w.]+?)(?:\.\{|\s)", txt, re.M))
    check_names("Nanoda", names, found, definitions)
    axioms = set(re.findall(r"^axiom ([\w.]+?)(?:\.\{|\s)", txt, re.M))
    require(axioms == ALLOWED, f"Nanoda axiom list: {sorted(axioms)}")
    print(f"Nanoda printed only [{AXIOMS}] as axioms.")

    config.update(pp_declars=[])
    config.pop("pp_output_path")
    for target in CONTROLS:
        stem = "negative-" + target.split(".")[-1]
        bad = out / (stem + ".ndjson")
        invalid_copy(data, bad, target)
        config.update(export_file_path=str(bad))
        code, message = invoke(stem)
        require(code != 0 and "assertion failed: self.def_eq(u, v)" in message,
                f"Expected a type mismatch for the control {target}\n" + message)
        bad.unlink()
        print(f"Nanoda rejected the copy with an invalid proof of {target}.")


def replay(tools: Path, out: Path, env: dict[str, str], names: set[str]) -> None:
    args = ["--fresh", "--verbose", ROOT]
    marker = f"replaying {ROOT} with --fresh"
    print("+ leanchecker", *args, flush=True)
    p = subprocess.run(["leanchecker", *args], cwd=LEAN, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8")
    (out / "leanchecker.log").write_text(p.stdout, encoding="utf-8")
    require(p.returncode == 0 and p.stdout.strip() == marker, p.stdout)
    print("Fresh Lean kernel replay passed.")
    binary = tools / "lean4lean" / ".lake" / "build" / "bin" / ("lean4lean" + EXE)
    log = out / "lean4lean.log"
    print("+ lean4lean", *args, flush=True)
    with log.open("xb") as dst:
        p = subprocess.run([str(binary), *args], cwd=LEAN, env=env, stdout=dst,
                           stderr=subprocess.STDOUT)
    require(p.returncode == 0, f"Lean4Lean exited {p.returncode}. See {log}.")
    check_lean4lean_log(log, marker, names)


def check_lean4lean_log(log: Path, marker: str, names: set[str]) -> None:
    kinds = {"thmDecl": set(), "defnDecl": set()}
    final = ""
    with log.open(encoding="utf-8") as src:
        require(src.readline().strip() == marker, "Missing Lean4Lean replay marker")
        for line in src:
            final = line.strip()
            fields = final.split(maxsplit=2)
            if len(fields) == 3 and fields[0] == "adding" and fields[1] in kinds:
                n = fields[2]
                if n in names:
                    kinds[fields[1]].add(n)
    require(re.fullmatch(r"checked [1-9]\d* declarations", final) is not None,
            "Missing Lean4Lean success report")
    check_names("Lean4Lean", names, kinds["thmDecl"], kinds["defnDecl"])
    print("Lean4Lean", final)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tools", type=Path, required=True, help="parent of the three tool trees")
    parser.add_argument("--output", type=Path, required=True, help="new working directory")
    parser.add_argument("--jobs", type=int, default=4, help="Nanoda threads")
    parser.add_argument("--sequential", action="store_true",
                        help="run fresh replays before export and Nanoda to limit peak memory")
    args = parser.parse_args()
    require(args.jobs > 0, "Expected a positive thread count")
    tools, out = args.tools.resolve(), args.output.resolve()
    check_tools(tools)
    print(run("lake", "env", "lean", "--version").strip())
    print(run("lake", "build", "PolarHeat").strip().splitlines()[-1])
    out.mkdir(parents=True, exist_ok=False)
    (out / "readers").mkdir()
    env = environment(out / "readers")
    modules, names = build_readers(out, env)

    def independent() -> None:
        data, total = export(tools, out, env, modules)
        nanoda(tools, out, data, total, names, args.jobs)

    if args.sequential:
        replay(tools, out, env, names)
        independent()
    else:
        with ThreadPoolExecutor(max_workers=1) as pool:
            other = pool.submit(replay, tools, out, env, names)
            independent()
            other.result()
    print("All three kernel checks passed.")


if __name__ == "__main__":
    main()
