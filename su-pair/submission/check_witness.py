"""Check Proposition C.7 and its connection to the independent heat equation.

Run python submission/check_witness.py --fresh from the repository root.
For the three-checker replay use --tools and a new --output directory, with
the pinned checkers in verify/EXTERNAL.md. No certificate file is required.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from check_questions import EXPECTED, HERE, ext, prepare, require


STAGES = (
    ("Branch", "Question"), ("Weight",), ("Index", "Frequency"), ("Shell", "Path"),
    ("Cost",), ("Tail", "Angles"), ("Series", "Rates"), ("Shapes", "Layer"),
    ("Collect", "Major"), ("Block", "Uniform"), ("Rows",), ("Taylor",), ("Blend",),
    ("Sign",), ("Zero",), ("Moving",), ("Motion",), ("Ray",), ("Answer",),
)
FILES = [f for stage in STAGES for f in stage]
TARGET = "Review.Four.answer"


def build(out, env, jobs):
    root = out / "readers"
    src = HERE / "SU4"
    require(set(FILES) == {x.stem for x in src.glob("*.lean")}, "Unexpected SU4 modules")
    shutil.copytree(src, root / "SU4", ignore=shutil.ignore_patterns("*.olean*", "*.ilean"))
    isolated = out / "questions"
    (isolated / "SU4").mkdir(parents=True)
    shutil.copyfile(root / "ReviewQuestions.olean", isolated / "ReviewQuestions.olean")
    shutil.copyfile(src / "Question.lean", isolated / "SU4" / "Question.lean")
    packages = ext.LEAN / ".lake" / "packages"
    deps = [p for p in env["LEAN_PATH"].split(os.pathsep)
            if Path(p).resolve().is_relative_to(packages.resolve())]
    clean = dict(env, LEAN_PATH=os.pathsep.join([str(isolated), *deps]))
    for name in sorted(FILES):
        code = (src / (name + ".lean")).read_text(encoding="utf-8")
        print(f"SU4/{name}.lean  SHA-256 (LF) {sha256(code.encode()).hexdigest()}")
        if name == "Question":
            require(re.findall(r"^import (\S+)$", code, re.M)
                    == ["ReviewQuestions", "Mathlib.Analysis.Convex.Function"], "Imports changed")

    def compile_one(name):
        question = name == "Question"
        folder = isolated if question else root
        source = folder / "SU4" / (name + ".lean")
        obj = source.with_suffix(".olean")
        p = subprocess.run(["lean", "--root=" + str(folder), "-o", str(obj), str(source)],
                           cwd=ext.LEAN, env=clean if question else env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, encoding="utf-8")
        text = p.stdout.strip()
        require(p.returncode == 0, f"{name} did not compile\n{text}")
        if name == "Answer":
            match = re.fullmatch(r"'Review\.Four\.answer' depends on axioms: \[([^\]]+)\]", text)
            require(match and set(match[1].split(", ")) == ext.ALLOWED, text)
            print(text)
        else:
            require(not text, f"Unexpected output from {name}\n{text}")
        if question:
            for file in obj.parent.glob("Question.olean*"):
                shutil.copyfile(file, root / "SU4" / file.name)

    with ThreadPoolExecutor(max_workers=min(jobs, 2)) as executor:
        for stage in STAGES:
            list(executor.map(compile_one, stage))
            print("Checked", *stage, flush=True)
    print("Compiled SU4.Question with only mathlib and ReviewQuestions on the import path.")


def external(tools, out, env, jobs):
    """Use the project's exporter. Include the original reader for the negative control."""
    folder = out / "readers"
    modules = ["ReviewQuestions", "ReviewAnswers", "FirstFootStatement", *("SU4." + f for f in FILES)]
    original = folder / "FirstFootStatement.lean"
    shutil.copyfile(ext.LEAN / original.name, original)
    require(ext.TARGET in ext.compile_module(original, env), "Missing negative control")
    root = folder / (ext.ROOT + ".lean")
    root.write_text("import SU4.Answer\nimport FirstFootStatement\n", encoding="utf-8")
    ext.compile_module(root, env)
    library = tools / "lean4export" / ".lake" / "build" / "lib" / "lean"
    require((library / "Export.olean").is_file(), "Build lean4export first")
    export_env = dict(env, LEAN_PATH=env["LEAN_PATH"] + os.pathsep + str(library))
    data = out / "Witness.ndjson"
    with data.open("xb") as dst:
        p = subprocess.run(["lean", "--run", str(ext.EXPORTER), ext.ROOT, *modules],
                           cwd=ext.LEAN, env=export_env, stdout=dst, stderr=subprocess.PIPE,
                           encoding="utf-8")
    log = p.stderr.strip()
    print(log)
    (out / "export.log").write_text(log + "\n", encoding="utf-8")
    counts = re.fullmatch(
        r"Selected 1177 project modules, 12339 declarations\n"
        r"Selected 30 reader modules, (\d+) declarations\n"
        r"Exporting (\d+) safe declarations, excluding (\d+) runtime companions\n"
        r"Exported (\d+) constants including dependencies", log)
    require(p.returncode == 0 and counts, "Failed to export the checked modules")
    readers, safe, auxiliary, total = map(int, counts.groups())
    require(readers > 101 and auxiliary >= 12 and safe == 12339 - auxiliary + readers
            and total >= safe, "Declaration counts")
    with data.open("rb") as src:
        meta = json.loads(src.readline())["meta"]
    require(meta["format"]["version"] == "3.1.0" and meta["lean"]["version"] == "4.32.2",
            "Unexpected export format or Lean version")
    names = EXPECTED | {ext.TARGET, TARGET}
    ext.nanoda(tools, out, data, total, names, jobs)
    ext.replay(tools, out, env, names)
    print("All three checkers accepted the degree-four statement and proof.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="replay in a fresh Lean kernel")
    parser.add_argument("--tools", type=Path, help="parent of the three pinned tool directories")
    parser.add_argument("--output", type=Path, help="new folder, required with --tools")
    parser.add_argument("--jobs", type=int, default=4, help="parallel jobs for Nanoda and compilation")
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
        build(out, env, args.jobs)
        if args.fresh:
            print("+ leanchecker --fresh --verbose SU4.Answer", flush=True)
            p = subprocess.run(["leanchecker", "--fresh", "--verbose", "SU4.Answer"],
                               cwd=ext.LEAN, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               encoding="utf-8")
            require(p.returncode == 0 and p.stdout.strip() == "replaying SU4.Answer with --fresh",
                    p.stdout)
            print("Fresh Lean kernel replay passed.")
        if args.tools:
            external(args.tools.resolve(), out, env, args.jobs)
    print("Witness checks passed.")


if __name__ == "__main__":
    main()
