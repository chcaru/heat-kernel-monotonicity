"""Build the first-foot theorem, check its consumer and audit named proof dependencies.

Run python verify/check_first_foot.py [--fresh] from the repository root.
Lean and the pinned mathlib cache are the only external requirements.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess
import sys

LEAN = Path(__file__).resolve().parents[1] / "lean"
AXIOMS = "propext, Classical.choice, Quot.sound"
REQUIRED = {
    "Edge.tailZ_sum", "Edge.windingZ_all", "Edge.windingZ_period", "Edge.windingZ_reverse",
    "SignedChange.mixedZ", "SignedChange.finiteZ", "SignedChange.totalZ",
    "SignedChange.contrast_runningZ", "SignedChange.mass_integral", "SignedChange.mass_reverse",
    "SignedChange.contrast_totalZ", "SignedChange.compares", "SignedChange.rawZ_mixed",
    "SignedChange.rawZ_period", "SignedChange.rawZ_reverse",
    "RayCount.Splits.free_graph", "Contour.Graph.strict_weight", "Pinning.Window.strict_weight",
    "Pinning.Window.mixture_fraction", "Pinning.Window.integrable", "Pinning.Window.law",
    "Gaussian.free_law", "all_turn_cdf", "windingLaw_mixed", "projection_classification",
    "SignedChange.improper", "SignedChange.midpoint", "SignedChange.running",
    "SignedChange.total_contrast", "SignedChange.accumulated_pos", "SignedChange.probability",
    "SignedChange.uniform", "SignedChange.end_mass", "SignedChange.end_last",
    "SliceLimit.testCols_det", "SliceLimit.common_eq", "SliceLimit.constant_eq",
    "SliceLimit.scaled_limit_exact", "SliceLimit.scaled_slope_limit",
    "SliceLimit.leading_det", "SliceLimit.value_limit", "SliceLimit.tangent_limit",
    "SliceLimit.isolate", "SliceLimit.compare_score", "SliceLimit.end_ratio", "SliceLimit.end_slope",
    "SlopeLimit.increment_bound", "SlopeLimit.angular_ratio", "Sharp.integral_from_limits",
    "left_integral", "left_slope_range", "left_ratio_range",
    "Gaussian.reverse_period", "Mixed.reverse_corrected", "Edge.reverse_tail", "ThetaRows.LawFrom.reflect",
    "right_segment", "right_paper_mean", "right_mixed_pos", "right_integral",
    "right_slope_range", "right_ratio_range", "central_slope", "central_mixed",
    "ArcRank.fixed_rank", "Trajectory.fold_iff", "Trajectory.arc_dichotomy",
    "Motion.exact_split", "Motion.indexed_contour", "Motion.indexed_bilinear",
    "Wronskians.slide_bits", "Wronskians.Data.shifted_law", "Gaussian.Data.indexed_cdf",
    "Edge.tailAt_sum", "Edge.indexed_iff", "left_segment", "left_exists_unique",
    "Mixed.mixed_from", "left_mixed", "left_mixed_neg", "left_strictAntiOn", "left_ratio",
    "left_mean", "left_paper_mean", "mean_lt_index", "winding_one",
    "GapOrder.Solution.compare", "GapOrder.Solution.compare_slopes",
    "GapOrder.Solution.strict_of_order", "Trajectory.distance_strict", "Motion.spacing_strict",
    "Motion.pressure_spread", "Motion.minimum_gap", "Motion.correction_eighth",
    "Trajectory.velocity_strict", "Trajectory.gap_rate_prob", "Trajectory.gap_rate_lt_one",
    "Pressure.price", "Pressure.past", "BlockCost.Budget.total", "Motion.scalar",
    "Motion.block_work", "Motion.block_price", "Motion.block_charge",
    "Layers.redistribute", "Motion.layer_pair", "Motion.layer_result", "Motion.extended_weighted",
    "Interlace.interlace", "Motion.lower_cover", "Motion.edge_speed", "Motion.fold_accel",
    "Motion.site_sign", "Motion.strict_gain", "Motion.gain_zero", "Motion.gain_infty",
    "RayCount.exact_half_int", "RayCount.margin", "RayCount.increment",
    "RayCount.Splits.indexed_data", "Contour.PhaseData.graph_at",
    "DualHeat.seeds", "Parabolic.Seeds.three", "first_foot",
    "first_law_exists_unique", "L₁_spec", "L₁_cdf", "first_mean_of_law",
    "mean_lt_one", "first_moment", "Edge.coeff_unique", "Edge.coeff_pos",
    "Edge.tail_derivative", "paper_law", "paper_cdf", "paper_mean",
    "Mixed.mixed", "mixed_identity", "mixed_neg", "spatial_strictAntiOn", "spatial_strictMonoOn",
    "SlopeLimit.uniform_limit", "SlopeLimit.coefficient_spread",
    "spatial_zero_limit", "spatial_negative", "profile_negative", "profile_rise",
    "Radial.minimal_path", "Radial.radial_derivative", "Radial.formula", "Radial.test",
    "radial_examples", "radial_failure",
    "Lattice.wrap_sum", "Lattice.periodic", "Lattice.inversion", "Lattice.symmetric",
    "Lattice.sum_zero", "Lattice.universal_agrees", "Lattice.separation",
    "wrapped_family", "wrapped_increase",
    "first_segment", "segment_law_exists_unique", "mean_at_lt_one", "L₁At_projection",
    "segment_cdf", "segment_paper_mean", "Mixed.mixed_at", "segment_mixed",
    "segment_mixed_neg", "segment_slope_strictAntiOn", "segment_slope_neg",
    "segment_strictAntiOn", "segment_ratio",
    "Sharp.slope_atTop", "Sharp.leading_limit", "Sharp.ratio_limit", "Sharp.ratio_zero",
    "segment_integral", "segment_sharp", "segment_ratio_limits", "segment_ratio_sharp",
    "segment_slope_range", "segment_ratio_range",
}


def run(*args: str) -> str:
    print("+", *args, flush=True)
    proc = subprocess.run(args, cwd=LEAN, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8")
    if proc.returncode or re.search(r"\b(?:error|warning):", proc.stdout):
        print(proc.stdout)
        raise SystemExit(f"{args[0]} failed or reported a diagnostic")
    return proc.stdout


def audit(filename: str, namespace: str, required: set[str]) -> int:
    source = (LEAN / filename).read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms (\S+)$", source, re.M)
    missing = required.difference(names)
    if missing or len(set(names)) != len(names):
        raise SystemExit(f"{filename}: duplicate entries or missing {sorted(missing)}")
    report = run("lake", "env", "lean", filename)
    expected = {namespace + "." + name for name in names}
    checked = set()
    allowed = set(AXIOMS.split(", "))
    # Lean identifiers may end with an apostrophe, as in SliceLimit.tangent_limit'.
    for name, deps in re.findall(r"'(\S+)' depends on axioms:\s*\[([^\]]*)\]", report):
        # Integer arithmetic can avoid classical choice. Reject any extra axiom.
        used = [part.strip() for part in deps.split(",")]
        if not set(used) <= allowed or len(set(used)) != len(used) or name in checked:
            raise SystemExit(f"Unexpected dependency report: {name} [{deps}]")
        checked.add(name)
    if expected != checked:
        raise SystemExit(f"{filename}: declaration mismatch {sorted(expected ^ checked)[:15]}")
    print(f"{filename}: {len(names)} distinct declarations, only [{AXIOMS}]")
    return len(names)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true",
                        help="also replay FirstFoot and all imports in a fresh Lean kernel")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="backslashreplace")
    print(run("lake", "env", "lean", "--version").strip())
    print(run("lake", "build", "FirstFoot").strip().splitlines()[-1])
    audit("FirstFootAudit.lean", "HeatKernel.FirstFoot", REQUIRED)
    audit("FirstFootStatement.lean", "FirstFootStatement",
          {"existence", "cdf", "coefficients", "original_cdf", "conclusion", "mixed", "slope_and_rise",
           "interior_values", "wrapped_sum", "wrapped_symmetries", "wrapped_rise",
           "segment_distribution", "segment_derivatives", "segment_ratios",
           "total_change", "exact_limits", "slope_limits"})
    audit("GapStatement.lean", "GapStatement", {"rates"})
    audit("ArcStatement.lean", "ArcStatement", {"terminal", "ranking"})
    audit("IndexedStatement.lean", "IndexedStatement", {"law", "projection", "comparison", "rectangle"})
    audit("SharpStatement.lean", "SharpStatement",
          {"coefficient", "right_law", "endpoints", "left", "right", "middle",
           "left_ratio_exact", "right_ratio_exact"})
    audit("CycleStatement.lean", "CycleStatement",
          {"cdf", "projection", "middle", "signed", "comparison", "cycle", "limits"})
    audit("IntegerStatement.lean", "IntegerStatement",
          {"cdf", "symmetries", "raw", "ordered", "cycle_mass", "total", "difference"})
    if args.fresh:
        print(run("lake", "env", "leanchecker", "--fresh", "--verbose", "FirstFoot").strip())
        print("Fresh kernel replay passed.")


if __name__ == "__main__":
    main()
