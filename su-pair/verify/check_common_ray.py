"""Audit the common-ray, short-time, mixture and Green kernel results.

Run python verify/check_common_ray.py --fresh from the repository root.
This replays all four project libraries. For the earlier named reports use
check_first_foot.py, check_matrix_heat.py and check_metric_heat.py as well.
"""
from __future__ import annotations

import argparse
import re
import sys

from check_first_foot import LEAN, audit, audit_imports, run

READERS = {
    "main", "short_time", "criterion", "comparison", "countable", "finite_pairs", "gradient",
    "increasing", "mixtures", "finite", "fractional", "mean_zero", "green", "multiplier",
    "curvature", "maximal", "off_pole", "schedule_geometry", "schedule_times", "schedule_mixture",
    "schedule_finite", "schedule_fractional", "schedule",
}


def declarations() -> set[str]:
    """Check the named report against the library sources, in addition to the kernel walk."""
    names = []
    files = [LEAN / "CommonRay.lean", *sorted((LEAN / "CommonRay").rglob("*.lean"))]
    for f in files:
        text = f.read_text(encoding="utf-8")
        names.extend(re.findall(r"^(?:theorem|lemma) (\S+)", text, re.M))
    if len(names) != len(set(names)) or not {
        "common", "matrix_bound", "at_gap", "finite_edge", "infinity_edge", "strict_edge",
        "select_endpoint", "select_interval", "principal_det", "local_lower", "intrinsic",
        "midpoints", "upper_rate", "lower_rate", "varadhan", "criterion", "pair_criterion",
        "countable", "finite_pairs", "gradient", "density_decay", "velocity_decay",
        "mean_endpoint", "positive", "finite_mixture", "fractional", "green_integral",
        "potential_mean", "pairing_deriv", "green", "multiplier",
        "damped_heat", "near_zero_test", "far_test", "maximal", "shifted_second", "curvature",
        "axis_far", "axis_early", "guard", "strip", "loss", "triangular", "time_terminal",
        "mix_terminal", "Terminal.works", "Terminal.rational", "onAxis_ne", "axis_segment",
        "rational_segment", "Terminal.affine", "schedule_times", "schedule_mixture",
        "schedule_finite", "schedule_fractional",
    } <= set(names):
        raise SystemExit("Missing, ambiguous or duplicate CommonRay theorem names")
    return {"CommonRay." + name for name in names}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true",
                        help="also replay CommonRay and all imports in a fresh Lean kernel")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="backslashreplace")
    print(run("lake", "env", "lean", "--version").strip())
    print(run("lake", "build", "CommonRay", "ProofAudit").strip().splitlines()[-1])
    audit_imports("CommonImportAudit.lean", ("FirstFoot", "MatrixHeat", "MetricHeat", "CommonRay"))
    names = declarations()
    if audit("CommonAudit.lean", "HeatKernel.FirstFoot", names) != len(names):
        raise SystemExit("CommonRay named report contains extra entries")
    if audit("CommonStatement.lean", "CommonStatement", READERS) != len(READERS):
        raise SystemExit("Unexpected CommonStatement declarations")
    if args.fresh:
        print(run("lake", "env", "leanchecker", "--fresh", "--verbose", "CommonRay").strip())
        print("Fresh kernel replay passed.")


if __name__ == "__main__":
    main()
