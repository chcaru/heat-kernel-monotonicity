"""Audit radial acceleration, the two local widths and the shrinking list criterion.

Run python verify/check_foot_curvature.py --fresh to replay all seven libraries.
Use check_analytic_mix.py and its predecessors for the earlier named reports.
"""
from __future__ import annotations

import argparse
import re
import sys

from check_first_foot import LEAN, audit, audit_imports, run

READERS = {
    "main", "weak", "times", "mixtures", "geometry", "coefficients", "radial", "edge",
    "acceleration", "critical_scale", "derivative_test", "endpoint_test", "local_widths", "unique",
}


def declarations() -> set[str]:
    """Check the named report against the library sources, in addition to the kernel walk."""
    names = []
    files = [LEAN / "FootCurvature.lean", *sorted((LEAN / "FootCurvature").rglob("*.lean"))]
    for f in files:
        text = f.read_text(encoding="utf-8")
        names.extend(re.findall(r"^(?:theorem|lemma) (\S+)", text, re.M))
    if len(names) != len(set(names)) or not {
        "pivot_response", "minor_response", "convert_row", "normalized_response",
        "scaled_limit", "ratio_limit", "expand_three", "denominator_expansion", "rate_limit",
        "wall_identity", "bend_exact", "slope_at", "edge_limit", "bend_limit",
        "critical_limit", "linear_limit", "chord_limit", "early_crossings", "roots",
        "fixed_comparison", "collapse", "necessary", "HalfLines.test", "AllMixtures.test", "sharp",
    } <= set(names):
        raise SystemExit("Missing, ambiguous or duplicate FootCurvature theorem names")
    return {"FootCurvature." + name for name in names}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true",
                        help="also replay FootCurvature and all imports in a fresh Lean kernel")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="backslashreplace")
    print(run("lake", "env", "lean", "--version").strip())
    print(run("lake", "build", "FootCurvature", "ProofAudit").strip().splitlines()[-1])
    libraries = ("FirstFoot", "MatrixHeat", "MetricHeat", "CommonRay", "SmallRanks",
                 "AnalyticMix", "FootCurvature")
    audit_imports("WidthImportAudit.lean", libraries)
    names = declarations()
    if audit("WidthAudit.lean", "HeatKernel.FirstFoot", names) != len(names):
        raise SystemExit("FootCurvature named report contains extra entries")
    if audit("WidthStatement.lean", "WidthStatement", READERS) != len(READERS):
        raise SystemExit("Unexpected WidthStatement declarations")
    if args.fresh:
        print(run("lake", "env", "leanchecker", "--fresh", "--verbose", "FootCurvature").strip())
        print("Fresh kernel replay passed.")


if __name__ == "__main__":
    main()
