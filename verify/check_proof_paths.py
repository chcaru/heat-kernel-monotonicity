"""Confirm the named dependency paths behind the public Lean statements.

Each arrow in ROUTES is an actual reference in a theorem proof expression.
The checks inspect values, not declaration signatures, imports or source text.
They show how the packaged arguments fit together. A dependency by itself
does not establish that a lemma is logically necessary. For full kernel
replay and axiom reports see check_first_foot.py, check_matrix_heat.py,
check_metric_heat.py and check_common_ray.py.
"""

from __future__ import annotations

import subprocess

from check_first_foot import LEAN, run

# Paths are written from consequence to ingredient. Unqualified paths start
# in HeatKernel.FirstFoot. Each branch must lead back to a stated root.
ROUTES = """
FirstFootStatement.existence DualHeat.lower_exists_unique
FirstFootStatement.original_cdf paper_cdf L₁_cdf L₁_spec first_law_exists_unique first_foot
paper_cdf Edge.tail_derivative
FirstFootStatement.conclusion mean_lt_one
FirstFootStatement.conclusion first_mean_of_law
FirstFootStatement.conclusion L₁_spec
KernelStatement.main MatrixHeat.rise spectral_rise matrix_rise radial_examples
radial_examples spatial_negative spatial_strictAntiOn mixed_neg mean_lt_one
mixed_neg mixed_identity Mixed.mixed
mean_lt_one first_mean_of_law first_foot first_segment left_segment indexed_turn
indexed_turn DualHeat.lower_exists_unique
indexed_turn DualHeat.all_turns
indexed_turn ThetaRows.indexed_products Gaussian.Data.indexed_cdf Gaussian.Data.indexed_centered
Gaussian.Data.indexed_centered Wronskians.Data.shifted_law Motion.indexed_bilinear Motion.indexed_contour
Motion.indexed_contour Contour.graph
Motion.indexed_contour Motion.indexed_minor Motion.conditional_at Motion.indexed_signs
Motion.indexed_minor Motion.eta_pos
Motion.indexed_minor Motion.MinorIdentity.recover
Motion.indexed_minor Motion.local_mean Motion.exact_split Motion.weighted_cost
Motion.local_mean Motion.splitCost_nonneg
Motion.weighted_cost Motion.local_sum Motion.extended_weighted dot_nonneg BlockSigns.total
Motion.extended_weighted Motion.layer_result Motion.layer_pair Layers.loss_cost Layers.loss_drop Pressure.allocate
Motion.layer_result Motion.layer_scalar Motion.scalar BlockCost.Budget.total
radial_examples Radial.witnesses Radial.radial_derivative Radial.displaced_rate
Radial.witnesses SlopeLimit.rising
matrix_rise Lattice.rising_interval Lattice.universal_agrees
matrix_rise Turns.rise Turns.minimizing Turns.HasLength.between Turns.HasLength.lower
spectral_rise Weyl.density_eq Weyl.heat_eq Weyl.poisson Weyl.scale_identity
Weyl.poisson Weyl.trace_identity
MatrixHeat.rise MatrixHeat.arc_distance MatrixHeat.distance_segment MatrixHeat.least_segment
KernelStatement.main MatrixHeat.heat_from MatrixHeat.equation MatrixHeat.classical MatrixHeat.field_flow
MatrixHeat.field_flow MatrixHeat.field_heat MatrixHeat.block_heat MatrixHeat.chi_eigen
MatrixHeat.heat_from MatrixHeat.haar_source MatrixHeat.haar_mass MatrixHeat.weyl_real MatrixHeat.weyl
MatrixHeat.haar_source MatrixHeat.density_nonneg MatrixHeat.rho_nonneg
MatrixHeat.haar_source MatrixHeat.concentrate
KernelStatement.main MatrixHeat.From.unique MatrixHeat.Fundamental.unique MatrixHeat.Fundamental.reflection
MatrixHeat.Fundamental.reflection MatrixHeat.Fundamental.reproduce MatrixHeat.Fundamental.dual_limit
MatrixHeat.Fundamental.dual_limit MatrixHeat.varying MatrixHeat.moving
MatrixHeat.Fundamental.reproduce MatrixHeat.dual_eq MatrixHeat.dual_deriv MatrixHeat.balance MatrixHeat.regular_green
MatrixHeat.main MatrixHeat.rise
MatrixHeat.main MatrixHeat.heat_pos MatrixHeat.density_pos MatrixHeat.analytic_path
MatrixHeat.main MatrixHeat.heat_convolution MatrixHeat.semigroup
MetricStatement.main MetricHeat.rise MatrixHeat.rise
MetricStatement.main MetricHeat.coordinates_exist MetricHeat.Axes.dimension MetricHeat.canonical_total
MetricHeat.Axes.dimension MetricHeat.frame_totals
MetricHeat.coordinates_exist MetricHeat.axes_exist MetricHeat.real_basis
MetricStatement.main MetricHeat.intrinsic_heat MatrixHeat.heat_from
MetricHeat.intrinsic_heat MetricHeat.in_coordinates MetricHeat.Axes.regular_iff MetricHeat.glue_extension
MetricHeat.Axes.regular_iff MetricHeat.Axes.Regular.local_extension MetricHeat.Axes.write_coord
MetricHeat.in_coordinates MetricHeat.Axes.all_frames MetricHeat.Axes.beltrami_eq MetricHeat.Axes.contract
MetricHeat.Axes.beltrami_eq MetricHeat.slope_complex
MetricHeat.Axes.contract MetricHeat.Axes.component MetricHeat.Axes.flux_derivative MetricHeat.densityInv_deriv
MetricHeat.Axes.flux_derivative MetricHeat.Axes.metric_even MetricHeat.Axes.column_adjoint
MetricHeat.densityInv_deriv MetricHeat.deriv_even
MetricHeat.Axes.component MetricHeat.slope_along
MetricStatement.main MetricHeat.Kernel.unique MatrixHeat.From.unique
MetricHeat.Kernel.unique MetricHeat.Kernel.in_frame MetricHeat.Axes.all_frames
MetricStatement.geometry MetricHeat.Axes.lie MetricHeat.Axes.manifold MetricHeat.Axes.transition
MetricStatement.geometry MetricHeat.Axes.compatible MetricHeat.Axes.isRiemannian
MetricStatement.geometry MetricHeat.Axes.left MetricHeat.Axes.restrict MetricHeat.Axes.natural
MetricStatement.geometry MetricHeat.Axes.right MetricHeat.dot_right
MetricStatement.coefficients MetricHeat.Axes.metric_eq MetricHeat.Axes.chain
MetricStatement.coefficients MetricHeat.Axes.metric_posDef MetricHeat.Axes.positive MetricHeat.Axes.nonneg
MetricStatement.equation MetricHeat.Axes.regular_atlas MetricHeat.Axes.contMDiff_iff
MetricStatement.any_solution MetricHeat.failure MetricHeat.Rising.failure
MetricHeat.failure MetricHeat.Kernel.unique
MetricHeat.rise MetricHeat.Axes.isometry MetricHeat.Axes.distance MetricHeat.Axes.standardDistance
MetricHeat.Axes.standardDistance MetricHeat.Axes.arcEDist MetricHeat.Axes.distance_le
MetricHeat.Axes.distance_le MetricHeat.Axes.path_eq MetricHeat.Axes.enorm_deriv MetricHeat.Axes.chain
MetricHeat.Axes.distance_le MetricHeat.closedLength Turns.integral_length
MetricHeat.Axes.arcEDist MatrixHeat.arc_distance
MetricHeat.Axes.arcEDist MetricHeat.Axes.arcLength MetricHeat.Axes.speedArc MetricHeat.arc_unit
MetricHeat.Axes.speedArc MetricHeat.Axes.enorm_deriv
MetricHeat.Axes.speedArc MetricHeat.Axes.smoothArc MetricHeat.Axes.from_ambient
CommonStatement.main CommonRay.common CommonRay.matrix_bound CommonRay.lifted CommonRay.select_interval CommonRay.select_endpoint CommonRay.strict_edge CommonRay.finite_edge profile_negative spatial_negative
CommonStatement.main MetricHeat.Axes.speedArc
CommonStatement.main MetricHeat.Kernel.unique
CommonStatement.main MetricHeat.intrinsic_heat
CommonRay.common MetricHeat.Axes.distance
CommonRay.common MetricHeat.Axes.isometry
CommonRay.lifted Turns.minimizing
CommonRay.select_interval CommonRay.uniform_lower
CommonRay.select_interval CommonRay.radial_cont CommonRay.rate_cont CommonRay.linear_cont CommonRay.sum_regular MatrixHeat.neighborhood
CommonRay.sum_regular MatrixHeat.smaller_bound
CommonRay.sum_regular CommonRay.sector_sum MatrixHeat.term_summable
CommonRay.select_endpoint CommonRay.edge_cont CommonRay.rate_cont
CommonRay.select_endpoint CommonRay.radial_identity CommonRay.by_finite
CommonRay.radial_identity CommonRay.finite_identity CommonRay.at_wall Radial.radial_derivative
CommonRay.finite_identity CommonRay.at_edge SlopeLimit.profile_slope
CommonRay.finite_edge CommonRay.finite_agrees CommonRay.flat_difference CommonRay.flat_heat CommonRay.scale_mode
CommonRay.finite_agrees Weyl.heat_eq
CommonRay.strict_edge CommonRay.infinity_edge CommonRay.cosine_slope
CommonRay.infinity_edge CommonRay.flat_limit CommonRay.infinity_mode CommonRay.at_gap CommonRay.modes CommonRay.classes CommonRay.split_excess
CommonRay.classes CommonRay.step_min CommonRay.step_energy
CommonRay.modes CommonRay.step_mode CommonRay.first_character CommonRay.first_alt CommonRay.alternate_spikes
CommonRay.step_mode CommonRay.last_character CommonRay.last_alt CommonRay.shift_alt
CommonRay.infinity_edge CommonRay.multiplicity_pos CommonRay.sample CommonRay.step_min
CommonStatement.short_time CommonRay.varadhan CommonRay.upper_rate CommonRay.intrinsic CommonRay.log_coordinates CommonRay.short_shift CommonRay.short_box
CommonRay.intrinsic CommonRay.turn_minimizing Turns.minimizing
CommonRay.intrinsic CommonRay.arc_midpoint MetricHeat.Axes.distance
CommonRay.upper_rate CommonRay.upper CommonRay.upper_level CommonRay.error_bound Lattice.summation
CommonRay.varadhan CommonRay.lower_rate CommonRay.lower_everywhere CommonRay.lower_ball CommonRay.local_lower CommonRay.interior_limit CommonRay.level_asymptotic CommonRay.principal_det CommonRay.principal_transform
CommonRay.level_asymptotic CommonRay.tail_level Lattice.separation
CommonRay.lower_everywhere CommonRay.lower_twice CommonRay.midpoints CommonRay.intrinsic
CommonRay.lower_twice CommonRay.propagate MatrixHeat.heat_convolution
CommonRay.propagate CommonRay.integral_grows
CommonStatement.criterion CommonRay.criterion CommonRay.shared_forces CommonRay.ordered_pair CommonRay.earlier CommonRay.lower_rate
CommonRay.earlier CommonRay.upper_rate
CommonRay.criterion CommonRay.infimum CommonRay.common
CommonStatement.comparison CommonRay.pair_criterion CommonRay.pair_forces CommonRay.earlier
CommonRay.pair_criterion CommonRay.infimum
CommonStatement.countable CommonRay.countable CommonRay.criterion
CommonStatement.finite_pairs CommonRay.finite_pairs CommonRay.earlier
CommonStatement.gradient CommonRay.gradient CommonRay.hessian CommonRay.unit_bending CommonRay.adapted_frame
CommonRay.hessian CommonRay.bending_upper CommonRay.differences
CommonRay.hessian CommonRay.diagonal_rate CommonRay.half_convex MatrixHeat.product
CommonRay.gradient CommonRay.slope_sq
CommonStatement.mixtures CommonRay.positive CommonRay.positive_edge CommonRay.mean_endpoint CommonRay.mean_foot CommonRay.finite_edge
CommonRay.mean_endpoint CommonRay.mean_identity CommonRay.radial_identity
CommonRay.positive_edge CommonRay.near_end CommonRay.mixture_deriv CommonRay.derivative_bounds CommonRay.early_velocity CommonRay.gradient
CommonRay.early_velocity CommonRay.damped_heat MatrixHeat.gaussian_time
CommonRay.derivative_bounds CommonRay.velocity_decay CommonRay.groupDiff_eq CommonRay.groupDiff_deriv CommonRay.family_deriv CommonRay.sum_regular
CommonStatement.increasing MetricHeat.Axes.speedArc
CommonStatement.finite CommonRay.finite_mixture CommonRay.positive
CommonStatement.fractional CommonRay.fractional CommonRay.positive
CommonRay.fractional CommonRay.power_admissible CommonRay.power_integral
CommonStatement.fractional CommonRay.potential_int CommonRay.centered
CommonStatement.mean_zero CommonRay.potential_mean CommonRay.paired_potential CommonRay.paired_integrable CommonRay.paired_bound CommonRay.density_decay
CommonRay.paired_bound MatrixHeat.heat_mass
CommonStatement.green CommonRay.green CommonRay.pairing_deriv MatrixHeat.regular_green
CommonRay.pairing_deriv MetricHeat.Axes.all_frames
CommonRay.pairing_deriv CommonRay.beltrami_zero_mean
CommonRay.green CommonRay.paired_potential
CommonRay.green CommonRay.pairing_limit
CommonRay.green CommonRay.pairing_source MatrixHeat.heat_from
CommonStatement.multiplier CommonRay.multiplier CommonRay.pairing_eigen CommonRay.pairing_deriv
CommonRay.multiplier CommonRay.paired_potential
CommonStatement.mixtures CommonRay.Admissible.of_moment CommonRay.damp_le_power
CommonStatement.curvature CommonRay.curvature CommonRay.curvature_sq CommonRay.shifted_second CommonRay.shifted_first CommonRay.correlation CommonRay.overlap MatrixHeat.product
CommonRay.curvature_sq CommonRay.gradient
CommonRay.curvature_sq CommonRay.haar_square
CommonRay.shifted_second MatrixHeat.haar_deriv
CommonStatement.maximal CommonRay.maximal CommonRay.near_zero_test CommonRay.lower_rate
CommonRay.near_zero_test CommonRay.distance_test CommonRay.common
CommonRay.maximal CommonRay.far_test CommonRay.common
CommonRay.maximal CommonRay.mixture_integrable CommonRay.kernel_bounds CommonRay.early_heat CommonRay.damped_heat
CommonRay.kernel_bounds CommonRay.density_decay
CommonStatement.off_pole CommonRay.maximal
CommonStatement.off_pole CommonRay.positive
CommonStatement.schedule_geometry CommonRay.rational_segment CommonRay.axis_segment Turns.minimizing
CommonRay.rational_segment CommonRay.onAxis_val Turns.exponential
CommonRay.axis_segment MetricHeat.Axes.distance
CommonRay.axis_segment MetricHeat.Axes.isometry
CommonStatement.schedule_times CommonRay.schedule_times CommonRay.time_terminal CommonRay.endpoint_rate CommonRay.strict_edge
CommonRay.schedule_times CommonRay.Terminal.rational CommonRay.Terminal.works CommonRay.mono
CommonRay.Terminal.works CommonRay.approaching
CommonRay.Terminal.rational CommonRay.spacing_limit
CommonRay.endpoint_rate CommonRay.uniform_lower
CommonRay.endpoint_rate CommonRay.radial_identity
CommonRay.time_terminal CommonRay.triangular
CommonRay.time_terminal CommonRay.loss CommonRay.second
CommonRay.time_terminal CommonRay.axis_far CommonRay.axis_rate CommonRay.rate_from CommonRay.groupDiff_cont CommonRay.linear_cont
CommonRay.rate_from CommonRay.groupDiff_eq
CommonRay.axis_rate CommonRay.axis_affine CommonRay.lift_line
CommonRay.axis_far CommonRay.shifted_second
CommonStatement.schedule_mixture CommonRay.schedule_mixture CommonRay.Terminal.single CommonRay.Terminal.rational
CommonRay.schedule_mixture CommonRay.maximal
CommonRay.schedule_mixture CommonRay.mix_terminal CommonRay.mean_rate CommonRay.mean_foot
CommonRay.mean_rate CommonRay.mean_identity
CommonRay.mean_rate CommonRay.mean_cont CommonRay.derivative_bounds
CommonRay.mix_terminal CommonRay.triangular
CommonRay.mix_terminal CommonRay.mean_loss CommonRay.loss
CommonRay.mean_loss CommonRay.mixture_deriv
CommonRay.mix_terminal CommonRay.strip CommonRay.onAxis_cont
CommonRay.mix_terminal CommonRay.guard CommonRay.axis_early CommonRay.early_curvature CommonRay.damped_heat
CommonRay.early_curvature CommonRay.slow_diagonal MatrixHeat.diagonal_limit
CommonRay.axis_early CommonRay.below_curvature CommonRay.curvature
CommonRay.guard CommonRay.axis_far
CommonStatement.schedule_finite CommonRay.schedule_finite CommonRay.raw_terminal CommonRay.Terminal.affine CommonRay.onAxis_ne Radial.minimal_path
CommonRay.onAxis_ne Turns.least_log
CommonRay.schedule_finite CommonRay.Terminal.single
CommonRay.raw_terminal CommonRay.mix_terminal
CommonRay.raw_terminal CommonRay.finite_admissible CommonRay.Admissible.of_moment
CommonStatement.schedule_fractional CommonRay.schedule_fractional CommonRay.potential_terminal CommonRay.mix_terminal
CommonRay.schedule_fractional CommonRay.Terminal.single
CommonRay.potential_terminal CommonRay.Terminal.affine
CommonRay.potential_terminal CommonRay.potential_eq
CommonRay.potential_terminal CommonRay.power_admissible CommonRay.Admissible.of_moment
CommonStatement.schedule CommonRay.time_terminal
CommonStatement.schedule CommonRay.mix_terminal
CommonStatement.schedule CommonRay.maximal
CommonStatement.schedule CommonRay.Terminal.works
"""
ROOTS = {
    "CommonStatement.main",
    "CommonStatement.short_time",
    "CommonStatement.criterion",
    "CommonStatement.comparison",
    "CommonStatement.countable",
    "CommonStatement.finite_pairs",
    "CommonStatement.gradient",
    "CommonStatement.increasing",
    "CommonStatement.mixtures",
    "CommonStatement.finite",
    "CommonStatement.fractional",
    "CommonStatement.mean_zero",
    "CommonStatement.green",
    "CommonStatement.multiplier",
    "CommonStatement.curvature",
    "CommonStatement.maximal",
    "CommonStatement.off_pole",
    "CommonStatement.schedule_geometry",
    "CommonStatement.schedule_times",
    "CommonStatement.schedule_mixture",
    "CommonStatement.schedule_finite",
    "CommonStatement.schedule_fractional",
    "CommonStatement.schedule",
    "KernelStatement.main",
    "MetricStatement.main",
    "MetricStatement.geometry",
    "MetricStatement.equation",
    "MetricStatement.coefficients",
    "MetricStatement.any_solution",
    "FirstFootStatement.existence",
    "FirstFootStatement.original_cdf",
    "FirstFootStatement.conclusion",
    "MatrixHeat.main",
}


def name(x: str) -> str:
    if x.startswith(("FirstFootStatement.", "KernelStatement.", "MetricStatement.", "CommonStatement.")):
        return x
    return "HeatKernel.FirstFoot." + x


def paths() -> list[tuple[str, str]]:
    edges = []
    seen = set(ROOTS)
    for row in ROUTES.strip().splitlines():
        parts = row.split()
        if len(parts) < 2 or parts[0] not in seen:
            raise ValueError(f"unconnected path {row}")
        edges.extend(zip(parts, parts[1:]))
        seen.update(parts)
    if len(edges) != len(set(edges)):
        raise ValueError("repeated arrows")
    return edges


def inspect_reader(reader: str, arrows: list[tuple[str, str]]) -> None:
    # Keep the entire reader verbatim. The extra command runs after its
    # theorems and never becomes part of a library or changes its proofs.
    text = (LEAN / (reader + ".lean")).read_text(encoding="utf-8")
    pairs = ",\n      ".join(f"(`{name(src)}, `{name(dst)})" for src, dst in arrows)
    marker = f"Verified {len(arrows)} direct theorem references"
    code = (
        """
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let arrows : List (Name × Name) :=
    ["""
        + pairs
        + """]
  for (src, dst) in arrows do
    let some (.thmInfo proof) := env.checked.get.find? src
      | throwError "no source theorem {src}"
    let some (.thmInfo _) := env.checked.get.find? dst
      | throwError "no target theorem {dst}"
    unless proof.value.getUsedConstants.contains dst do
      throwError "{src} does not use {dst} directly"
  IO.println s!"Verified {arrows.length} direct theorem references"
"""
    )
    outcome = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=LEAN,
        input=text + "\n" + code,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        encoding="utf-8",
    )
    if (
        outcome.returncode
        or marker not in outcome.stdout.splitlines()
        or "warning:" in outcome.stdout
    ):
        raise SystemExit(outcome.stdout)
    print(f"{reader} and dependencies. {marker}.")


def main() -> None:
    print(run("lake", "build", "CommonRay").strip().splitlines()[-1])
    edges = paths()
    groups = {"FirstFootStatement": [], "KernelStatement": [], "MetricStatement": [],
              "CommonStatement": []}
    for a, b in edges:
        reader = ("FirstFootStatement" if a.startswith("FirstFootStatement.") else
                  "CommonStatement" if a.startswith(("CommonStatement.", "CommonRay.")) else
                  "MetricStatement" if a.startswith(("MetricStatement.", "MetricHeat.")) else
                  "KernelStatement")
        groups[reader].append((a, b))
    for reader, arrows in groups.items():
        inspect_reader(reader, arrows)
    print(f"All {len(edges)} direct proof references checked.")


if __name__ == "__main__":
    main()
