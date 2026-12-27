"""Audit the SU(n) classification for the heat kernel and all positive mixtures.

Run python verify/check_small_ranks.py --fresh from the repository root.
This replays all five libraries. Earlier named reports are available through
check_first_foot.py, check_matrix_heat.py, check_metric_heat.py and check_common_ray.py.
"""
from __future__ import annotations

import argparse
import re
import sys

from check_first_foot import LEAN, audit, audit_imports, run

READERS = {
    "main", "at_time", "any_solution", "times", "all_segments", "strict", "midpoint", "shape",
    "maximum",
    "diagonal", "convergence", "global_test", "maximal", "mixtures", "finite",
    "fractional", "green",
}


def declarations() -> set[str]:
    """Check the named report against the library sources, in addition to the kernel walk."""
    names = []
    files = [LEAN / "SmallRanks.lean", *sorted((LEAN / "SmallRanks").rglob("*.lean"))]
    for f in files:
        text = f.read_text(encoding="utf-8")
        names.extend(re.findall(r"^(?:theorem|lemma) (\S+)", text, re.M))
    if len(names) != len(set(names)) or not {
        "angle_energy", "column_energy", "saturated", "Halfway.unique", "Straight.mid",
        "Straight.continuation", "Straight.shape", "UnitInterval.restrict", "forced_width",
        "Flat.heat", "curvature", "compare", "Gauge.no_x", "Gauge.no_y", "nonpositive",
        "gauge_three", "gauge_two", "Evolution.angular", "Evolution.along", "bump_mode",
        "triple_reduction", "pair_reduction", "action_chi", "point_source", "slice_order",
        "peak_strict", "diagonal_zero", "analytic_diagonal", "ray_strict", "ordered", "strict",
        "degree", "any_kernel", "main", "approach", "early_gap", "separate_at_infinity",
        "LocalTest.moment", "local_criterion", "absolute_criterion", "small_mixture",
        "classify_mixture", "classify_local", "classify_power", "classify_finite",
    } <= set(names):
        raise SystemExit("Missing, ambiguous or duplicate SmallRanks theorem names")
    return {"SmallRanks." + name for name in names}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true",
                        help="also replay SmallRanks and all imports in a fresh Lean kernel")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="backslashreplace")
    print(run("lake", "env", "lean", "--version").strip())
    print(run("lake", "build", "SmallRanks", "ProofAudit").strip().splitlines()[-1])
    libraries = ("FirstFoot", "MatrixHeat", "MetricHeat", "CommonRay", "SmallRanks")
    audit_imports("RankImportAudit.lean", libraries)
    names = declarations()
    if audit("RankAudit.lean", "HeatKernel.FirstFoot", names) != len(names):
        raise SystemExit("SmallRanks named report contains extra entries")
    if audit("DegreeStatement.lean", "DegreeStatement", READERS) != len(READERS):
        raise SystemExit("Unexpected DegreeStatement declarations")
    if args.fresh:
        print(run("lake", "env", "leanchecker", "--fresh", "--verbose", "SmallRanks").strip())
        print("Fresh kernel replay passed.")


if __name__ == "__main__":
    main()
