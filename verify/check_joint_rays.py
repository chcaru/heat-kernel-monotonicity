"""Audit the simultaneous mixture, order and distance theorems.

Run python verify/check_joint_rays.py --fresh to replay all eight libraries.
Use check_foot_curvature.py and its predecessors for the earlier named reports.
"""
from __future__ import annotations

import argparse
import re
import sys

from check_first_foot import LEAN, audit, audit_imports, run

READERS = {
    "main", "interval", "orders", "powers", "half_line", "formula", "classify",
    "fraction", "raw_moment", "distance", "negative_orders", "balanced", "tilts",
    "families", "schedule", "explicit", "geometry",
}


def declarations() -> set[str]:
    """Check the named report against the library sources, in addition to the kernel walk."""
    names = []
    files = [LEAN / "JointRays.lean", *sorted((LEAN / "JointRays").rglob("*.lean"))]
    for f in files:
        text = f.read_text(encoding="utf-8")
        names.extend(re.findall(r"^(?:theorem|lemma) (\S+)", text, re.M))
    if len(names) != len(set(names)) or not {
        "controlled", "integrate_bound", "minorant", "joint_strip", "Tilt.retains",
        "tilt_strip", "all_orders", "all_shifts", "order_strip", "minimum_mass",
        "normalized", "compare_mass", "normalized_strip", "power_schedule",
        "transform", "time_slice", "heat_above", "heat_below", "raw_above", "raw_below",
        "distance_limit", "fixed_pair", "order_criterion", "sharp_families",
    } <= set(names):
        raise SystemExit("Missing, ambiguous or duplicate JointRays theorem names")
    return {"JointRays." + name for name in names}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true",
                        help="also replay JointRays and all imports in a fresh Lean kernel")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="backslashreplace")
    print(run("lake", "env", "lean", "--version").strip())
    print(run("lake", "build", "JointRays", "ProofAudit").strip().splitlines()[-1])
    libraries = ("FirstFoot", "MatrixHeat", "MetricHeat", "CommonRay", "SmallRanks",
                 "AnalyticMix", "FootCurvature", "JointRays")
    audit_imports("OrderImportAudit.lean", libraries)
    names = declarations()
    if audit("OrderAudit.lean", "HeatKernel.FirstFoot", names) != len(names):
        raise SystemExit("JointRays named report contains extra entries")
    if audit("OrderStatement.lean", "OrderStatement", READERS) != len(READERS):
        raise SystemExit("Unexpected OrderStatement declarations")
    if args.fresh:
        print(run("lake", "env", "leanchecker", "--fresh", "--verbose", "JointRays").strip())
        print("Fresh kernel replay passed.")


if __name__ == "__main__":
    main()
