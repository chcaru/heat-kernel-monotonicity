"""Prove two mathlib-only statements and the formula connecting them.

Run python submission/check_questions.py --fresh from the repository root.
With --tools and --output, additionally recheck the bridge and its dependencies
in the other two implementations described in verify/EXTERNAL.md.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "verify"))
import check_external_kernels as ext  # noqa: E402
from check_external_kernels import require  # noqa: E402

EXPECTED = {"Review.Winding.answer", "Review.Geodesic.answer", "Review.Geodesic.link"}


def prepare(out):
    """Elaborate the definitions with the project's build tree off the search path."""
    folder = out / "readers"
    folder.mkdir()
    env = ext.environment(folder)
    packages = ext.LEAN / ".lake" / "packages"
    deps = [p for p in env["LEAN_PATH"].split(os.pathsep)
            if Path(p).resolve().is_relative_to(packages.resolve())]
    require(any(Path(p).parts[-5] == "mathlib" for p in deps), "Expected pinned mathlib")
    isolated = dict(env, LEAN_PATH=os.pathsep.join(deps))
    for f in ("ReviewQuestions", "ReviewAnswers"):
        file = folder / (f + ".lean")
        shutil.copyfile(HERE / file.name, file)
        data = file.read_text(encoding="utf-8")
        print(f"{file.name}  SHA-256 (LF) {sha256(data.encode()).hexdigest()}")
        if f == "ReviewQuestions":
            imports = re.findall(r"^import (\S+)$", data, re.M)
            require(imports and all(m.startswith("Mathlib.") for m in imports), "Unexpected import")
            require(not ext.compile_module(file, isolated).strip(), "Unexpected output for questions")
            print("Compiled the three propositions without the project on LEAN_PATH.")
        else:
            text = ext.compile_module(file, env).strip()
            print(text)
            lines = re.findall(r"^'(\S+)' depends on axioms: \[([^\]]+)\]$", text, re.M)
            require(len(lines) == 3 and {x for x, _ in lines} == EXPECTED, "Unexpected theorem list")
            for k, axioms in lines:
                require(set(axioms.split(", ")) == ext.ALLOWED, "Unexpected dependency for " + k)
    return env


def external(tools, out, env, jobs):
    """Use the project's exporter. Include the original reader for the negative control."""
    folder = out / "readers"
    modules = ["ReviewQuestions", "ReviewAnswers", "FirstFootStatement"]
    original = folder / "FirstFootStatement.lean"
    shutil.copyfile(ext.LEAN / original.name, original)
    require(ext.TARGET in ext.compile_module(original, env), "Missing negative control")
    root = folder / (ext.ROOT + ".lean")
    root.write_text("import ReviewAnswers\nimport FirstFootStatement\n", encoding="utf-8")
    ext.compile_module(root, env)
    library = tools / "lean4export" / ".lake" / "build" / "lib" / "lean"
    require((library / "Export.olean").is_file(), "Build lean4export first")
    export_env = dict(env, LEAN_PATH=env["LEAN_PATH"] + os.pathsep + str(library))
    data = out / "Review.ndjson"
    with data.open("xb") as dst:
        p = subprocess.run(["lean", "--run", str(ext.EXPORTER), ext.ROOT, *modules],
                           cwd=ext.LEAN, env=export_env, stdout=dst, stderr=subprocess.PIPE,
                           encoding="utf-8")
    log = p.stderr.strip()
    print(log)
    (out / "export.log").write_text(log + "\n", encoding="utf-8")
    counts = re.fullmatch(
        r"Selected 1177 project modules, 12339 declarations\n"
        r"Selected 3 reader modules, (\d+) declarations\n"
        r"Exporting (\d+) safe declarations, excluding 12 runtime companions\n"
        r"Exported (\d+) constants including dependencies", log)
    require(p.returncode == 0 and counts, "Failed to export the checked modules")
    readers, safe, total = map(int, counts.groups())
    require(readers > 3 and safe == 12339 - 12 + readers and total >= safe, "Declaration counts")
    with data.open("rb") as src:
        meta = json.loads(src.readline())["meta"]
    require(meta["format"]["version"] == "3.1.0" and meta["lean"]["version"] == "4.32.2",
            "Unexpected export format or Lean version")
    names = EXPECTED | {ext.TARGET}
    ext.nanoda(tools, out, data, total, names, jobs)
    ext.replay(tools, out, env, names)
    print("All three checkers accepted the independent statements and proofs.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="replay in a fresh Lean kernel")
    parser.add_argument("--tools", type=Path, help="parent of the three pinned tool directories")
    parser.add_argument("--output", type=Path, help="new folder, required with --tools")
    parser.add_argument("--jobs", type=int, default=4, help="threads for Nanoda")
    args = parser.parse_args()
    if args.tools and not args.output:
        parser.error("provide a fresh --output directory when using --tools")
    if args.jobs < 1:
        parser.error("expected a positive thread count")
    if args.tools:
        ext.check_tools(args.tools.resolve())
    print(ext.run("lake", "env", "lean", "--version").strip())
    print(ext.run("lake", "build", "JointRays").strip().splitlines()[-1])
    with TemporaryDirectory() as tmp:
        out = Path(tmp)
        if args.output:
            out = args.output.resolve()
            out.mkdir(parents=True, exist_ok=False)
        env = prepare(out)
        if args.fresh:
            print("+ leanchecker --fresh --verbose ReviewAnswers", flush=True)
            p = subprocess.run(["leanchecker", "--fresh", "--verbose", "ReviewAnswers"],
                               cwd=ext.LEAN, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               encoding="utf-8")
            require(p.returncode == 0 and p.stdout.strip() == "replaying ReviewAnswers with --fresh",
                    p.stdout)
            print("Fresh Lean kernel replay passed.")
        if args.tools:
            external(args.tools.resolve(), out, env, args.jobs)
    print("Review checks passed.")


if __name__ == "__main__":
    main()
