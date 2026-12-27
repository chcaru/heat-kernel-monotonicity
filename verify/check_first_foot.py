"""Build the first-foot theorem, check the reader statements and audit proof dependencies.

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
    "wrapped_family", "wrapped_increase", "wrapped_interval",
    "Radial.remove_regular", "Radial.System.regular", "Radial.onRay_regular",
    "Radial.Agrees.interval", "Lattice.rising_interval",
    "PhysicalTime.slope_eq", "PhysicalTime.projection",
    "Turns.nonzero_period", "Turns.same_phase", "Turns.exponential",
    "Turns.generator_smul", "Turns.skew", "Turns.traceless",
    "Turns.square_cost", "Turns.point_special", "Turns.point_add",
    "Turns.match_entry", "Turns.matched", "Turns.integral_shifts",
    "Turns.decompose", "Turns.trace_conj", "Turns.cost_conj",
    "Turns.exp_conj", "Turns.resolve", "Turns.one_parameter",
    "Turns.matched_shifts", "Turns.wrap_conjugate", "Turns.norm_perm",
    "Turns.same_turn", "Turns.intertwine", "Turns.least_log",
    "Turns.unique_log", "Turns.minimal_of_unique", "Turns.log_bound",
    "Turns.finite_exp", "Turns.det_point", "Turns.subtract_winding",
    "Turns.coordinates", "Turns.coordinate_value", "Turns.scale_pos",
    "Turns.value_eq", "Turns.value_conjugate", "Turns.velocity",
    "Turns.VelocityAt.left", "Turns.other_move", "Turns.VelocityAt.det_one",
    "Turns.unit_column", "Turns.VelocityAt.trace_zero", "Turns.energy_nonneg",
    "Turns.coord_le", "Turns.dre", "Turns.dimag",
    "Turns.dsq", "Turns.tangent", "Turns.energy_add",
    "Turns.coordinate_bessel", "Turns.dangle", "Turns.speedSq_nonneg",
    "Turns.turn_norm", "Turns.rotate_column", "Turns.VelocityAt.rotated",
    "Turns.moving_entry", "Turns.VelocityAt.speed", "Turns.VelocityAt.angles_bound",
    "Turns.VelocityAt.shift_bound", "Turns.through_corners", "Turns.HasLength.nonneg",
    "Turns.HasLength.clock", "Turns.continuous_angles", "Turns.HasLength.weighted",
    "Turns.HasLength.angle_bound", "Turns.weights_total", "Turns.weighted_start",
    "Turns.phase_shift", "Turns.weighted_end", "Turns.cost_nonneg",
    "Turns.HasLength.lower", "Turns.phase_norm", "Turns.speed_point",
    "Turns.HasLength.translate", "Turns.speed_generator", "Turns.dpoint",
    "Turns.cost_smul", "Turns.length_smul", "Turns.point_length",
    "Turns.Width.scaled", "Turns.point_zero", "Turns.sum_smul_zero",
    "Turns.HasLength.between", "Turns.minimizing", "Turns.integral_length",
    "Turns.Minimizing.integral", "Turns.rise_cost", "Turns.lift_width",
    "Turns.value_ray", "Turns.rise", "matrix_rise",
    "Weyl.wall_fract", "Weyl.later_card", "Weyl.next_order",
    "Weyl.complete", "Weyl.shift_level", "Weyl.level_expansion",
    "Weyl.period", "Weyl.residue_zero", "Weyl.period_term",
    "Weyl.theta_decomposition", "Weyl.theta_dual", "Weyl.independent",
    "Weyl.expand", "Weyl.untwisted_column", "Weyl.transformed_det",
    "Weyl.osc_add", "Weyl.osc_sub", "Weyl.osc_zero",
    "Weyl.norm_osc", "Weyl.osc_period", "Weyl.osc_integral",
    "Weyl.recover", "Weyl.xi_zero", "Weyl.term_split",
    "Weyl.osc_sum", "Weyl.mode_sum", "Weyl.mode_summable",
    "Weyl.slice_sum", "Weyl.degree_sum", "Weyl.scale_formula",
    "Weyl.center", "Weyl.simple_wave", "Weyl.discrete_sum",
    "Weyl.slice_eq", "Weyl.remove_damp", "Weyl.root_pow",
    "Weyl.root_order", "Weyl.root_ne", "Weyl.average",
    "Weyl.discrete_total", "Weyl.extract", "Weyl.split_entry",
    "Weyl.mode_formula", "Weyl.product_perm", "Weyl.orbit_formula",
    "Weyl.orbit_sum", "Weyl.factorials_pos", "Weyl.constant_pos",
    "Weyl.square_factors", "Weyl.scale_identity", "Weyl.multiplier_ne",
    "Weyl.leading_eq", "Weyl.cancel_exp", "Weyl.spectral_identity",
    "Weyl.sector_sum", "Weyl.trace_identity", "Weyl.poisson",
    "Weyl.reciprocal", "Weyl.summable", "Weyl.heat_eq",
    "Weyl.Initial.mul", "Weyl.Initial.prod", "Weyl.osc_deriv",
    "Weyl.osc_iter", "Weyl.half_pair", "Weyl.difference_initial",
    "Weyl.poly_degree", "Weyl.det_basis", "Weyl.poly_eval",
    "Weyl.vandermonde_product", "Weyl.zeta_power", "Weyl.row_expansion",
    "Weyl.osc_smooth", "Weyl.row_transform", "Weyl.row_initial",
    "Weyl.order_diag", "Weyl.order_off", "Weyl.confluent",
    "Weyl.phase_pairs", "Weyl.pair_total", "Weyl.denominator",
    "Weyl.denominator_ne", "Weyl.character_ratio", "Weyl.jet_origin",
    "Weyl.normal_origin", "Weyl.character_origin", "Weyl.density_eq",
    "Weyl.density_spec", "Weyl.density_conjugate", "Weyl.singular",
    "Weyl.permute_summand", "spectral_rise",
    "Weyl.weight_perm", "Weyl.weight_shift", "Weyl.weight_bound",
    "Weyl.weight_sum", "Weyl.wave_norm", "Weyl.alternant_sum",
    "Weyl.oscillation_zpow", "Weyl.alternant_wall", "Weyl.character_clear",
    "Weyl.cube_unit", "Weyl.chart_sum", "Weyl.wave_chart",
    "Weyl.osc_conj", "Weyl.waves_chart", "Weyl.wave_integral",
    "Weyl.waves_integral", "Weyl.series_sum", "Weyl.signed_wave",
    "Weyl.series_sector", "Weyl.kernel_clear", "Weyl.representative",
    "Weyl.representative_unique", "Weyl.test_norm", "Weyl.test_cont",
    "Weyl.test_int", "Weyl.test_integral", "Weyl.test_series",
    "Weyl.test_series_int", "Weyl.test_series_integral", "Weyl.scalar_int",
    "Weyl.scalar_integral", "Weyl.signedTest_int", "Weyl.signedTest_integral",
    "Weyl.character_trivial", "Weyl.dimension_trivial", "Weyl.stair_sums",
    "Weyl.casimir_trivial", "Weyl.density_chart", "Weyl.pair_clear",
    "Weyl.pair_signed", "Weyl.pair_int", "Weyl.moment_eq",
    "Weyl.mass", "Weyl.moment_initial", "Weyl.moment_heat",
    "Weyl.moment_semigroup", "Weyl.diff_row", "Weyl.det_add_lower",
    "Weyl.osc_wall", "Weyl.cluster_det", "Weyl.quotient_mul",
    "Weyl.quotient_limit", "Weyl.quotient_bound", "Weyl.separated_limit",
    "Weyl.slide_sum", "Weyl.slide_limit", "Weyl.osc_perturb",
    "Weyl.perturb_det", "Weyl.slide_det", "Weyl.jetFactor_ne",
    "Weyl.jetWeight_mode", "Weyl.jetWeight_sum", "Weyl.majorant_sum",
    "Weyl.separated_bound", "Weyl.shifted_limit", "Weyl.divided_limit",
    "Weyl.divided_exact", "Weyl.dividedKernel_limit", "Weyl.dividedKernel_exact",
    "Weyl.recover_walls", "Weyl.cube_closed", "Weyl.cube_ae",
    "Weyl.cube_int", "Weyl.cube_pos", "Weyl.frame_sum",
    "Weyl.frame_cont", "Weyl.region_compact", "Weyl.region_sum",
    "Weyl.chart_mem", "Weyl.frame_int", "Weyl.sym_int",
    "Weyl.sym_integral", "Weyl.sym_mono", "Weyl.sym_pos",
    "Weyl.peak_gap", "Weyl.peak_bound", "Weyl.peak_impossible",
    "Weyl.phase_norm", "Weyl.phase_self", "Weyl.phase_bounds",
    "Weyl.phase_unique", "Weyl.peak_cont", "Weyl.peak_nonneg",
    "Weyl.peak_positive", "Weyl.peak_equal", "Weyl.wave_add",
    "Weyl.wave_neg", "Weyl.wave_cont", "Weyl.wave_single",
    "Weyl.Orthogonal.add", "Weyl.Orthogonal.scale", "Weyl.Orthogonal.shift",
    "Weyl.Orthogonal.sum_all", "Weyl.Orthogonal.constant", "Weyl.Orthogonal.match_term",
    "Weyl.Orthogonal.peak_mul", "Weyl.Orthogonal.peak_pow", "Weyl.Orthogonal.zero_at",
    "Weyl.delta_perm", "Weyl.wave_reindex", "Weyl.anti_projection",
    "Weyl.anti_orthogonal", "Weyl.numerator_eq", "Weyl.numerator_cont",
    "Weyl.numerator_phase", "Weyl.delta_phase", "Weyl.kernel_perm",
    "Weyl.zeta_phase", "Weyl.region_rep", "Weyl.chart_cont",
    "Weyl.alternant_cont", "Weyl.residual_tests", "Weyl.uniqueness",
    "Weyl.groupPoint_cont", "Weyl.chart_fixed", "Weyl.groupPoint_phase",
    "Weyl.perm_unitary", "Weyl.point_perm", "Weyl.class_perm",
    "Weyl.evolution", "Weyl.momentOf_clear", "Weyl.identify",
    "Weyl.density_tests", "Weyl.heat_unique", "heat_obstruction",
    "Weyl.nodes_det", "Weyl.prev_nodes", "Weyl.step_nodes",
    "Weyl.step_row", "Weyl.height_ge", "Weyl.exponent_le",
    "Weyl.exponent_cast", "Weyl.last_nodes", "Weyl.uniform_phase",
    "Weyl.table_nodes", "Weyl.polynomial_clear", "Weyl.step_cont",
    "Weyl.polynomial_cont", "Weyl.step_bound", "Weyl.power_bound",
    "Weyl.table_bound", "Weyl.polynomial_bound", "Weyl.height_sq",
    "Weyl.absorb", "Weyl.exp_bound", "Weyl.weight_drop",
    "Weyl.unitary_compact", "Weyl.rep_coordinates", "Weyl.point_cont",
    "Weyl.descend", "Weyl.polySector_cont", "Weyl.polyHeat_cont",
    "Weyl.polySector_clear", "Weyl.polyHeat_eq", "Weyl.density_cont",
    "Weyl.solution", "Weyl.solution_unique",
    "Central.trace", "Central.centered", "Central.sum_shifts",
    "Central.complete", "Central.no_wall", "Central.orders_turns",
    "Central.parity", "Central.normal_turns", "Central.evaluation",
    "Central.expansion", "Central.numerator", "Central.wrapped",
    "Central.diagonal", "Central.foot", "Central.multiplier_pos",
    "Central.density_edge", "Central.density_edge_pos", "Central.spatial",
    "Central.mixed", "Central.projection", "Central.corrected_eq",
    "Central.score_eq", "Central.score_event", "Central.ratio_eq",
    "Central.left_segment", "Central.left_spatial", "Central.left_ratios",
    "Central.right_segment", "Central.right_spatial", "Central.right_ratios",
    "Torus.tile_unique", "Torus.tile_domain", "Torus.translate",
    "Torus.integral_deriv", "Torus.direction_cont", "Torus.direction_smooth",
    "Torus.second_cont", "Torus.radial_cont", "Torus.along",
    "Torus.direction_periodic", "Torus.rate_unit", "Torus.rate_ones",
    "Torus.wave_shift", "Torus.wave_period", "Torus.wave_line",
    "Torus.test_period", "Torus.translate_coeff", "Torus.coefficient_deriv",
    "Torus.direction_coeff", "Torus.second_coeff", "Torus.freq_sq",
    "Torus.multiplier", "Torus.casimir_relative", "Torus.casimir_permute",
    "Torus.coefficient_radial", "Torus.polynomial_character", "Torus.polynomial_phase",
    "Torus.initial_moments", "Torus.evolve", "Torus.chart_period",
    "Torus.profile_periodic", "Torus.moment_as_sum", "Torus.moments",
    "Torus.tests", "Torus.identify",
    "Geometric.secondOn_eq", "Geometric.trajectory_zero", "Geometric.trajectory_deriv",
    "Geometric.square_eq", "Geometric.Extension.conjugate", "Geometric.orbit_zero",
    "Geometric.orbit_deriv", "Geometric.orbit_accel", "Geometric.Extension.orbit_constant",
    "Geometric.Extension.square_by_bracket", "Geometric.off_skew", "Geometric.point_left",
    "Geometric.point_right", "Geometric.off_left", "Geometric.off_right",
    "Geometric.off_product", "Geometric.off_sub", "Geometric.diag_sub",
    "Geometric.zeta_conj", "Geometric.distinct", "Geometric.fraction_conj",
    "Geometric.drift_formula", "Geometric.matched", "Geometric.matched_velocity",
    "Geometric.pair_scalars", "Geometric.pair_acceleration", "Geometric.chart_smooth",
    "Geometric.point_smooth", "Geometric.angular_smooth", "Geometric.chart_line",
    "Geometric.point_line", "Geometric.direction_angular", "Geometric.direction_add",
    "Geometric.chart_difference", "Geometric.generator_unit", "Geometric.generator_diff",
    "Geometric.angular_accel", "Geometric.rotation_square", "Geometric.plane_smooth",
    "Geometric.plane_line", "Geometric.planes_smooth", "Geometric.planes_d",
    "Geometric.planes_dd", "Geometric.planes_radial", "Geometric.den_planes",
    "Geometric.den_smooth", "Geometric.den_radial", "Geometric.pair_formula",
    "Geometric.sine_formula", "Geometric.regular_of_ne", "Geometric.log_product",
    "Geometric.factor_deriv", "Geometric.direction_mul", "Geometric.second_product",
    "Geometric.radial_product", "Geometric.den_direction", "Geometric.diff_unit",
    "Geometric.diff_ones", "Geometric.direction_sum", "Geometric.inner_diff",
    "Geometric.inner_sum", "Geometric.inner_scale", "Geometric.inner_field",
    "Geometric.cross_den", "Geometric.along_second", "Geometric.diagonal_square",
    "Geometric.diagonal_lap", "Geometric.pair_lap", "Geometric.radial_identity_regular",
    "Geometric.square_cont", "Geometric.laplace_cont", "Geometric.regular_slide",
    "Geometric.regular_extension", "Geometric.radial_identity", "Geometric.Extension.continuous",
    "Geometric.Flow.profile_eq", "Geometric.Flow.radial_eq", "Geometric.Flow.equation",
    "Geometric.Flow.value", "Geometric.concentration_bound", "Geometric.concentration",
    "Geometric.total_eq", "Geometric.sample_cont", "Geometric.sample_nonneg",
    "Geometric.den_exists", "Geometric.total_pos", "Geometric.Flow.conservation",
    "Geometric.phase_one", "Geometric.sample_pair", "Geometric.OffPole.sample_limit",
    "Geometric.OffPole.source", "Geometric.scaled_total", "Geometric.scaled_moment",
    "Geometric.OffPole.scaled", "Geometric.Flow.scaled_source", "Geometric.Flow.scaled_tests",
    "Geometric.Flow.proportional", "Geometric.rises_of_scale", "geometric_rise",
    "Geometric.pairing_symm", "Geometric.tangent_turn", "Geometric.tangent_rotate",
    "Geometric.Tangent.entry", "Geometric.Tangent.diag", "Geometric.Tangent.sum",
    "Geometric.Tangent.coordinate", "Geometric.pairing_generator", "Geometric.pairing_unit",
    "Geometric.Tangent.ones", "Geometric.Tangent.piece_eq", "Geometric.upper",
    "Geometric.lower", "Geometric.Tangent.reconstruct", "Geometric.axis_eq",
    "Geometric.Tangent.axis_arg", "Geometric.Tangent.project_eq", "Geometric.contract_congr",
    "Geometric.contract_linear", "Geometric.Frame.contract_eq", "Geometric.laplace_contract",
    "Geometric.Frame.laplace", "Geometric.Tangent.path", "Geometric.Frame.operator_eq",
    "Geometric.ClassicalFlow.flow", "Geometric.ClassicalFlow.proportional", "Geometric.speed_trace",
    "Geometric.speed_left", "Geometric.speed_right", "Geometric.Tangent.speed",
    "Geometric.balanced_sum", "Geometric.tangent_balanced", "Geometric.Tangent.pair_balanced",
    "Geometric.Tangent.linear_balanced", "Geometric.Tangent.sum_balanced", "Geometric.tangent_canonical",
    "Geometric.pairing_smul", "Geometric.normalized_eq", "Geometric.normalized_sum",
    "Geometric.canonical_frame", "Geometric.not_nonincreasing", "intrinsic_rise",
    "geometric_failure",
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


def audit_imports(filename: str = "ImportAudit.lean",
                  libraries: tuple[str, ...] = ("FirstFoot",)) -> None:
    """Audit the entire project, including declarations outside the named reports."""
    report = run("lake", "env", "lean", filename)
    expected = set(libraries) | {
        ".".join(p.relative_to(LEAN).with_suffix("").parts)
        for lib in libraries for p in (LEAN / lib).rglob("*.lean")
    }
    names = re.findall(r"^imported (\S+)\s*$", report, re.M)
    if len(names) != len(expected) or set(names) != expected:
        raise SystemExit(f"{filename} module mismatch {sorted(set(names) ^ expected)[:15]}")
    summary = re.search(
        rf"^{len(names)} modules, (\d+) declarations, (\d+) theorem entries\s+"
        rf"(\d+) reachable constants, only {re.escape(AXIOMS)}\s*$", report, re.M
    )
    if not summary:
        raise SystemExit("Missing or incomplete kernel dependency report")
    roots, theorems, visited = map(int, summary.groups())
    if not 0 < theorems <= roots <= visited:
        raise SystemExit("Inconsistent kernel dependency counts")
    print(summary.group().strip())


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true",
                        help="also replay FirstFoot and all imports in a fresh Lean kernel")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="backslashreplace")
    print(run("lake", "env", "lean", "--version").strip())
    print(run("lake", "build", "FirstFoot", "ProofAudit").strip().splitlines()[-1])
    audit_imports()
    audit("FirstFootAudit.lean", "HeatKernel.FirstFoot", REQUIRED)
    audit("FirstFootStatement.lean", "FirstFootStatement",
          {"existence", "cdf", "coefficients", "original_cdf", "conclusion", "mixed", "slope_and_rise",
           "interior_values", "wrapped_sum", "wrapped_symmetries", "wrapped_rise", "wrapped_interval",
           "segment_distribution", "segment_derivatives", "segment_ratios",
           "total_change", "exact_limits", "slope_limits"})
    audit("GapStatement.lean", "GapStatement", {"rates"})
    audit("MatrixStatement.lean", "MatrixStatement", {"angles", "interval", "integral"})
    audit("SpectralStatement.lean", "SpectralStatement",
          {"term_eq", "characters", "ordering", "spectral", "poisson", "main"})
    audit("HeatStatement.lean", "HeatStatement",
          {"torus", "mass", "eigenvalue", "evolution", "semigroup", "exists_solution",
           "unique", "main"})
    audit("GeometricStatement.lean", "GeometricStatement",
          {"operator", "radial", "equation", "normalized", "conserved", "source", "proportional",
           "ambient", "speed", "frame", "squares", "main"})
    audit("CentralStatement.lean", "CentralStatement",
          {"point", "profile", "mixed", "projection", "left", "right", "left_ratios", "right_ratios"})
    audit("ArcStatement.lean", "ArcStatement", {"terminal", "ranking"})
    audit("IndexedStatement.lean", "IndexedStatement", {"law", "projection", "comparison", "rectangle"})
    audit("SharpStatement.lean", "SharpStatement",
          {"coefficient", "right_law", "endpoints", "left", "right", "middle",
           "left_ratio_exact", "right_ratio_exact"})
    audit("CycleStatement.lean", "CycleStatement",
          {"cdf", "projection", "heat_time", "middle", "signed", "comparison", "cycle", "limits"})
    audit("IntegerStatement.lean", "IntegerStatement",
          {"cdf", "symmetries", "raw", "ordered", "cycle_mass", "total", "difference"})
    if args.fresh:
        print(run("lake", "env", "leanchecker", "--fresh", "--verbose", "FirstFoot").strip())
        print("Fresh kernel replay passed.")


if __name__ == "__main__":
    main()
