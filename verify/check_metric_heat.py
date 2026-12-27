"""Audit SU(n) heat in Riemannian coordinates and mathlib's intrinsic distance.

Run python verify/check_metric_heat.py --fresh from the repository root.
This replays all three project libraries. For the earlier named reports use
check_first_foot.py and check_matrix_heat.py as well.
"""
from __future__ import annotations

import argparse
import re
import sys

from check_first_foot import LEAN, audit, audit_imports, run

READERS = {
    "basis", "geometry", "trace_metric", "coefficients", "laplacian", "sum_of_squares",
    "equation", "independent", "any_solution", "lengths", "main",
}


def declarations() -> set[str]:
    """Check the named report against the library sources, in addition to the kernel walk."""
    names = []
    files = [LEAN / "MetricHeat.lean", *sorted((LEAN / "MetricHeat").rglob("*.lean"))]
    for f in files:
        text = f.read_text(encoding="utf-8")
        names.extend(re.findall(r"^(?:theorem|lemma) (\S+)", text, re.M))
    if len(names) != len(set(names)) or not {
        "main", "rise", "failure", "Rising.failure", "Axes.compatible", "Axes.isometry",
        "Axes.lie", "Axes.metric_eq", "Axes.left", "Axes.right", "Axes.arcEDist",
        "Axes.path_eq", "Axes.regular_atlas", "Axes.regular_iff", "Axes.beltrami_eq",
        "Axes.all_frames", "coordinates_exist", "intrinsic_heat", "Kernel.unique",
    } <= set(names):
        raise SystemExit("Missing, ambiguous or duplicate MetricHeat theorem names")
    return {"MetricHeat." + name for name in names}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true",
                        help="also replay MetricHeat and all imports in a fresh Lean kernel")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="backslashreplace")
    print(run("lake", "env", "lean", "--version").strip())
    print(run("lake", "build", "MetricHeat", "ProofAudit").strip().splitlines()[-1])
    audit_imports("MetricImportAudit.lean", ("FirstFoot", "MatrixHeat", "MetricHeat"))
    names = declarations()
    if audit("MetricAudit.lean", "HeatKernel.FirstFoot", names) != len(names):
        raise SystemExit("MetricHeat named report contains extra entries")
    if audit("MetricStatement.lean", "MetricStatement", READERS) != len(READERS):
        raise SystemExit("Unexpected MetricStatement declarations")
    if args.fresh:
        print(run("lake", "env", "leanchecker", "--fresh", "--verbose", "MetricHeat").strip())
        print("Fresh kernel replay passed.")


if __name__ == "__main__":
    main()
