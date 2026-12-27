"""Audit the two-point regularity and diagonal dichotomy for positive heat mixtures.

Run python verify/check_analytic_mix.py --fresh to replay all six libraries.
Use check_small_ranks.py and its predecessors for the earlier named reports.
"""
from __future__ import annotations

import argparse
import re
import sys

from check_first_foot import LEAN, audit, audit_imports, run

READERS = {
    "main", "criterion", "atlas", "analytic", "coordinate", "order", "absolute", "extension",
    "finite", "closed_segments", "divergence", "mellin", "threshold", "green",
}


def declarations() -> set[str]:
    """Check the named report against the library sources, in addition to the kernel walk."""
    names = []
    files = [LEAN / "AnalyticMix.lean", *sorted((LEAN / "AnalyticMix").rglob("*.lean"))]
    for f in files:
        text = f.read_text(encoding="utf-8")
        names.extend(re.findall(r"^(?:theorem|lemma) (\S+)", text, re.M))
    if len(names) != len(set(names)) or not {
        "analytic_integral", "real_integral", "coeff_bound", "diagonal_series", "boosted",
        "propagated", "field_comparison", "early_control", "late_control", "canonical",
        "centered", "analytic_manifold", "analytic_group", "translated", "diagonal_bounds",
        "centering_at_pole", "pole_divergence", "finite_continuous", "infinite_limit",
        "finite_max", "full_order", "extension_iff", "along_iff", "power_test", "at_identity",
        "mellin_analytic", "mellin_divergence", "mellin_extension", "green_divergence",
    } <= set(names):
        raise SystemExit("Missing, ambiguous or duplicate AnalyticMix theorem names")
    return {"AnalyticMix." + name for name in names}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true",
                        help="also replay AnalyticMix and all imports in a fresh Lean kernel")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="backslashreplace")
    print(run("lake", "env", "lean", "--version").strip())
    print(run("lake", "build", "AnalyticMix", "ProofAudit").strip().splitlines()[-1])
    libraries = ("FirstFoot", "MatrixHeat", "MetricHeat", "CommonRay", "SmallRanks", "AnalyticMix")
    audit_imports("AnalyticImportAudit.lean", libraries)
    names = declarations()
    if audit("AnalyticAudit.lean", "HeatKernel.FirstFoot", names) != len(names):
        raise SystemExit("AnalyticMix named report contains extra entries")
    if audit("RegularityStatement.lean", "RegularityStatement", READERS) != len(READERS):
        raise SystemExit("Unexpected RegularityStatement declarations")
    if args.fresh:
        print(run("lake", "env", "leanchecker", "--fresh", "--verbose", "AnalyticMix").strip())
        print("Fresh kernel replay passed.")


if __name__ == "__main__":
    main()
