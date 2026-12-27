"""Confirm the named dependency paths behind the public Lean statements.

Each arrow in ROUTES is an actual reference in a theorem proof expression.
The checks inspect values, not declaration signatures, imports or source text.
They show how the packaged arguments fit together. A dependency by itself
does not establish that a lemma is logically necessary. For full kernel
replay and axiom reports see check_first_foot.py, check_matrix_heat.py,
check_metric_heat.py, check_common_ray.py, check_small_ranks.py and check_analytic_mix.py.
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
DegreeStatement.main SmallRanks.main SmallRanks.degree SmallRanks.strict SmallRanks.Straight.strict SmallRanks.ray_strict
DegreeStatement.at_time SmallRanks.degree
DegreeStatement.any_solution SmallRanks.any_kernel MetricHeat.Kernel.unique
SmallRanks.any_kernel SmallRanks.degree
DegreeStatement.times DegreeStatement.at_time
DegreeStatement.all_segments DegreeStatement.at_time
DegreeStatement.all_segments SmallRanks.strict
DegreeStatement.strict SmallRanks.strict
DegreeStatement.midpoint SmallRanks.Halfway.unique SmallRanks.Halfway.diagonal SmallRanks.saturated
DegreeStatement.midpoint SmallRanks.Halfway.reflect
DegreeStatement.shape SmallRanks.Straight.shape SmallRanks.Straight.velocity SmallRanks.Straight.continuation
DegreeStatement.shape SmallRanks.UnitInterval.restrict SmallRanks.UnitInterval.dist
DegreeStatement.maximum SmallRanks.peak_strict
DegreeStatement.diagonal SmallRanks.ray_strict
SmallRanks.main MetricHeat.coordinates_exist
SmallRanks.main MetricHeat.intrinsic_heat
SmallRanks.main MetricHeat.Kernel.unique
SmallRanks.main MetricHeat.rise
SmallRanks.degree MetricHeat.rise
SmallRanks.degree MetricHeat.Rising.failure
SmallRanks.degree SmallRanks.decreasing SmallRanks.strict
SmallRanks.degree SmallRanks.strict_implies
SmallRanks.strict SmallRanks.UnitInterval.restrict
SmallRanks.Straight.strict SmallRanks.Straight.shape SmallRanks.forced_width CommonRay.short_shift
SmallRanks.forced_width CommonRay.has_width
SmallRanks.forced_width SmallRanks.exact_cost CommonRay.arc_midpoint
SmallRanks.exact_cost CommonRay.turn_minimizing
SmallRanks.Straight.strict Weyl.density_conjugate
SmallRanks.Straight.velocity CommonRay.intrinsic
SmallRanks.Straight.continuation SmallRanks.fill_interval
SmallRanks.Straight.continuation SmallRanks.Straight.half SmallRanks.Halfway.diagonal
SmallRanks.Straight.continuation SmallRanks.propagate
SmallRanks.Straight.continuation SmallRanks.Straight.extend SmallRanks.Halfway.reflect SmallRanks.Halfway.diagonal
SmallRanks.Straight.extend SmallRanks.increment
SmallRanks.Halfway.diagonal SmallRanks.column_bound SmallRanks.view_length CommonRay.intrinsic
SmallRanks.column_bound Turns.HasLength.angle_bound
SmallRanks.saturated SmallRanks.column_energy SmallRanks.angle_energy SmallRanks.triangle_angle SmallRanks.im_angle SmallRanks.cos_angle
SmallRanks.saturated SmallRanks.column_diagonal Turns.unit_column
SmallRanks.saturated SmallRanks.equal_phase SmallRanks.triangle_angle
SmallRanks.saturated SmallRanks.angle_squared Turns.square_cost
SmallRanks.ray_strict SmallRanks.analytic_diagonal MatrixHeat.analytic_path
SmallRanks.analytic_diagonal Turns.exponential
SmallRanks.ray_strict SmallRanks.peak_strict SmallRanks.heat_drop SmallRanks.product_heat MatrixHeat.heat_convolution
SmallRanks.peak_strict SmallRanks.equal_pole SmallRanks.separates_poles SmallRanks.action_chi
SmallRanks.equal_pole SmallRanks.bump_top MatrixHeat.gap_zero
SmallRanks.equal_pole SmallRanks.bump_mode
SmallRanks.ray_strict SmallRanks.ordered SmallRanks.pair_sorted SmallRanks.pair_radial SmallRanks.pair_order
SmallRanks.ordered SmallRanks.triple_sorted SmallRanks.triple_radial SmallRanks.triple_order
SmallRanks.ordered SmallRanks.unsort SmallRanks.diag_perm Weyl.density_conjugate
SmallRanks.pair_order SmallRanks.pair_starter SmallRanks.pair_trace
SmallRanks.pair_order SmallRanks.pair_reduction SmallRanks.pair_delta Geometric.sine_formula
SmallRanks.pair_reduction SmallRanks.pair_separated SmallRanks.oscillation_angle
SmallRanks.pair_order SmallRanks.gauge_two SmallRanks.flat_two SmallRanks.Flat.sine
SmallRanks.pair_order SmallRanks.slice_order
SmallRanks.triple_order SmallRanks.slice_order
SmallRanks.triple_order SmallRanks.triple_reduction SmallRanks.triple_delta Geometric.sine_formula
SmallRanks.triple_reduction SmallRanks.triple_separated SmallRanks.oscillation_angle
SmallRanks.triple_order SmallRanks.mirror_density SmallRanks.diag_neg MatrixHeat.inversion
SmallRanks.triple_order SmallRanks.triple_starter SmallRanks.triangle_cos
SmallRanks.triple_starter SmallRanks.vertical
SmallRanks.triple_starter SmallRanks.triple_trace
SmallRanks.triple_order SmallRanks.gauge_three SmallRanks.hor_slope SmallRanks.ratio_diff
SmallRanks.gauge_three SmallRanks.ver_slope SmallRanks.ratio_diff
SmallRanks.gauge_three SmallRanks.deriv_three_x
SmallRanks.gauge_three SmallRanks.deriv_three_y
SmallRanks.gauge_three SmallRanks.strength_order
SmallRanks.gauge_three SmallRanks.flat_three SmallRanks.Flat.sine
SmallRanks.gauge_three SmallRanks.three_positive
SmallRanks.gauge_three SmallRanks.three_zero
SmallRanks.slice_order SmallRanks.point_source SmallRanks.detect SmallRanks.power_gap
SmallRanks.detect SmallRanks.positive_integral
SmallRanks.point_source SmallRanks.subtract_integrals
SmallRanks.point_source SmallRanks.heat_at_one MatrixHeat.heat_symm
SmallRanks.point_source SmallRanks.bump_top
SmallRanks.slice_order SmallRanks.bump_mode MatrixHeat.Waves.pow
SmallRanks.bump_mode MatrixHeat.peak_waves
SmallRanks.bump_mode MatrixHeat.Waves.realize
SmallRanks.slice_order SmallRanks.Starter.pow
SmallRanks.slice_order SmallRanks.extend_test SmallRanks.Reduction.start_mode SmallRanks.Reduction.heat_mode SmallRanks.Separated.alt
SmallRanks.Reduction.heat_mode MatrixHeat.chi_clear
SmallRanks.Separated.alt Weyl.alternant_sum
SmallRanks.Separated.alt Torus.casimir_permute
SmallRanks.Separated.alt SmallRanks.Separated.mode
SmallRanks.Reduction.start_mode SmallRanks.action_chi SmallRanks.real_class_mode MatrixHeat.chi_eigen
SmallRanks.action_chi SmallRanks.eigen_mean MatrixHeat.average_deriv
SmallRanks.eigen_mean MatrixHeat.haar_source
SmallRanks.slice_order SmallRanks.Extension.evolution SmallRanks.Flat.even
SmallRanks.slice_order SmallRanks.Evolution.along SmallRanks.Evolution.rectangle SmallRanks.Evolution.angular
SmallRanks.Evolution.rectangle SmallRanks.line_le
SmallRanks.Evolution.angular SmallRanks.Evolution.base SmallRanks.zero_even
SmallRanks.Evolution.angular SmallRanks.nonpositive SmallRanks.attain SmallRanks.strip_compact
SmallRanks.nonpositive SmallRanks.Top.horizontal SmallRanks.folded
SmallRanks.nonpositive SmallRanks.Top.vertical SmallRanks.Top.maximum
SmallRanks.Evolution.angular SmallRanks.defect_cont
SmallRanks.Evolution.angular SmallRanks.Gauge.no_x SmallRanks.defect_comparison SmallRanks.compare
SmallRanks.Evolution.angular SmallRanks.Gauge.no_y SmallRanks.defect_comparison
SmallRanks.defect_comparison SmallRanks.Flat.subMultiple
SmallRanks.compare SmallRanks.subtract_product SmallRanks.curvature Parabolic.rise
SmallRanks.compare MatrixHeat.time_min
SmallRanks.compare SmallRanks.Flat.heat SmallRanks.tone_t
SmallRanks.Flat.heat SmallRanks.dx_tone SmallRanks.tone_x
SmallRanks.Flat.heat SmallRanks.dy_tone SmallRanks.tone_y
SmallRanks.Flat.heat SmallRanks.tone_twice
DegreeStatement.convergence SmallRanks.local_criterion SmallRanks.LocalTest.centering SmallRanks.LocalTest.admissible SmallRanks.LocalTest.moment
DegreeStatement.global_test SmallRanks.local_criterion
DegreeStatement.maximal SmallRanks.absolute_criterion SmallRanks.LocalTest.admissible
SmallRanks.absolute_criterion CommonRay.mixture_integrable
SmallRanks.local_criterion SmallRanks.OffPole.localTest SmallRanks.approach Turns.same_phase
SmallRanks.local_criterion SmallRanks.Centering.offPole SmallRanks.Centering.formula CommonRay.mixture_integrable
SmallRanks.LocalTest.moment SmallRanks.early_gap SmallRanks.close_early CommonRay.upper_rate
SmallRanks.close_early CommonRay.lower_rate
SmallRanks.close_early SmallRanks.damp_zoom
SmallRanks.LocalTest.moment SmallRanks.separate_at_infinity SmallRanks.compact_gap
SmallRanks.separate_at_infinity CommonRay.group_cont
SmallRanks.separate_at_infinity SmallRanks.scaled_gap CommonRay.group_difference
SmallRanks.separate_at_infinity SmallRanks.scale_bound
SmallRanks.separate_at_infinity SmallRanks.all_gaps CommonRay.either
SmallRanks.all_gaps CommonRay.flat_limit
SmallRanks.all_gaps SmallRanks.trace_gap
SmallRanks.all_gaps MatrixHeat.gap_zero
SmallRanks.all_gaps SmallRanks.peak_strict
SmallRanks.LocalTest.moment SmallRanks.ConvergesAt.change_of_origin
SmallRanks.LocalTest.moment SmallRanks.envelope_late
DegreeStatement.mixtures SmallRanks.classify_local SmallRanks.classify_centered SmallRanks.classify_mixture
SmallRanks.classify_local SmallRanks.LocalTest.centering
SmallRanks.classify_local SmallRanks.Centering.offPole
SmallRanks.classify_centered SmallRanks.Centering.formula
SmallRanks.classify_centered SmallRanks.Classification.affine SmallRanks.StrictOff.affine SmallRanks.UnitInterval.away SmallRanks.UnitInterval.dist
SmallRanks.Classification.affine CommonRay.Increases.affine
SmallRanks.classify_mixture SmallRanks.classify SmallRanks.not_ordered
SmallRanks.classify_mixture CommonRay.positive
SmallRanks.classify_mixture SmallRanks.small_mixture CommonRay.negative_mean
SmallRanks.small_mixture SmallRanks.strict
SmallRanks.small_mixture CommonRay.mixture_integrable
DegreeStatement.finite SmallRanks.classify_finite CommonRay.finite_admissible
SmallRanks.classify_finite SmallRanks.classify_centered
DegreeStatement.fractional SmallRanks.classify_power SmallRanks.classify_mixture
SmallRanks.classify_power CommonRay.power_admissible
SmallRanks.classify_power CommonRay.potential_eq
DegreeStatement.green DegreeStatement.fractional
RegularityStatement.main SmallRanks.LocalTest.centering
RegularityStatement.main AnalyticMix.along_iff AnalyticMix.sequence_test
AnalyticMix.along_iff MatrixHeat.su_top_group
RegularityStatement.main SmallRanks.Centering.formula
RegularityStatement.main AnalyticMix.translated AnalyticMix.analytic_group AnalyticMix.analytic_manifold AnalyticMix.transition_at MetricHeat.localCoord_center
AnalyticMix.translated AnalyticMix.in_coordinates MetricHeat.localCoord_center
AnalyticMix.analytic_group AnalyticMix.group_map MetricHeat.coord_analytic
AnalyticMix.analytic_group AnalyticMix.inclusion MetricHeat.Axes.contMDiff_iff
AnalyticMix.inclusion AnalyticMix.real_patch
AnalyticMix.transition_at AnalyticMix.transition_to MetricHeat.coord_analytic
AnalyticMix.transition_to AnalyticMix.real_patch
AnalyticMix.transition_at AnalyticMix.transition_from MetricHeat.Axes.center_mem
AnalyticMix.transition_from MetricHeat.localCoord_center
AnalyticMix.transition_from MetricHeat.Axes.patch_zero
AnalyticMix.transition_from MetricHeat.Axes.transition
AnalyticMix.transition_from AnalyticMix.reverse_chart
AnalyticMix.transition_from AnalyticMix.transition_to
AnalyticMix.transition_at MetricHeat.Axes.patch_continuous
AnalyticMix.transition_at MetricHeat.Axes.write_coord
RegularityStatement.main AnalyticMix.centered AnalyticMix.canonical AnalyticMix.short_part AnalyticMix.early_control AnalyticMix.first_bound CommonRay.Bounds.initial
AnalyticMix.centered AnalyticMix.patch_ne MetricHeat.Axes.patch_continuous
AnalyticMix.patch_ne MetricHeat.Axes.patch_zero
AnalyticMix.centered SmallRanks.Centering.formula
AnalyticMix.canonical AnalyticMix.long_part AnalyticMix.late_control AnalyticMix.anchored_bound AnalyticMix.anchored_joint AnalyticMix.anchor_joint CommonRay.sector_cont
AnalyticMix.long_part AnalyticMix.real_integral AnalyticMix.analytic_integral AnalyticMix.rate_pos
AnalyticMix.real_integral AnalyticMix.embed_bound AnalyticMix.embed_apply
AnalyticMix.analytic_integral AnalyticMix.convergence_radius AnalyticMix.coeff_bound AnalyticMix.step_estimate
AnalyticMix.convergence_radius AnalyticMix.rate_pos
AnalyticMix.analytic_integral AnalyticMix.coeff_integrable AnalyticMix.coeff_cont AnalyticMix.coeff_bound
AnalyticMix.coeff_integrable AnalyticMix.coeff_bound
AnalyticMix.analytic_integral AnalyticMix.coeff_bound
AnalyticMix.analytic_integral AnalyticMix.diagonal_series
AnalyticMix.long_part AnalyticMix.late_smooth AnalyticMix.anchor_smooth AnalyticMix.sector_smooth MatrixHeat.neighborhood
AnalyticMix.late_smooth AnalyticMix.patch_smooth
AnalyticMix.sector_smooth MatrixHeat.normal_sum
AnalyticMix.sector_smooth MatrixHeat.term_smooth
AnalyticMix.sector_smooth CommonRay.shade_small
AnalyticMix.long_part AnalyticMix.late_joint AnalyticMix.scaled_joint AnalyticMix.anchored_joint AnalyticMix.patch_smooth
AnalyticMix.late_joint AnalyticMix.scalar_joint CommonRay.Bounds.joint
AnalyticMix.scalar_joint CommonRay.kernel_bounds
AnalyticMix.scaled_joint AnalyticMix.atTime_joint
AnalyticMix.long_part CommonRay.Admissible.moment
AnalyticMix.long_part AnalyticMix.late_real CommonRay.group_difference
AnalyticMix.late_real AnalyticMix.patch_real MetricHeat.Axes.patch_val
AnalyticMix.late_real AnalyticMix.ratio_identity CommonRay.factor_pos
AnalyticMix.late_control CommonRay.density_decay
AnalyticMix.late_control AnalyticMix.ratio_pos CommonRay.factor_pos
AnalyticMix.canonical AnalyticMix.patch_ne
AnalyticMix.canonical CommonRay.mixture_integrable
AnalyticMix.canonical CommonRay.Admissible.support
AnalyticMix.short_part AnalyticMix.real_integral
AnalyticMix.short_part AnalyticMix.early_smooth MatrixHeat.field_smooth
AnalyticMix.early_smooth AnalyticMix.patch_smooth
AnalyticMix.short_part AnalyticMix.early_joint AnalyticMix.patch_smooth
AnalyticMix.early_joint MatrixHeat.kernel_smooth
AnalyticMix.short_part CommonRay.Admissible.moment
AnalyticMix.short_part AnalyticMix.early_real AnalyticMix.patch_real
AnalyticMix.early_real MatrixHeat.field_value
AnalyticMix.early_control AnalyticMix.early_joint
AnalyticMix.early_control CommonRay.damp_pos
AnalyticMix.first_bound CommonRay.kernel_bounds
AnalyticMix.first_bound MetricHeat.Axes.patch_continuous
AnalyticMix.first_bound MetricHeat.Axes.patch_zero
AnalyticMix.first_bound AnalyticMix.patch_bounded MatrixHeat.gauge_cont
AnalyticMix.patch_bounded AnalyticMix.patch_smooth
AnalyticMix.first_bound AnalyticMix.field_growth AnalyticMix.rough_bound AnalyticMix.field_comparison AnalyticMix.part_mass AnalyticMix.sector_mass Weyl.summable
AnalyticMix.field_growth AnalyticMix.absorb MatrixHeat.damped_diagonal
AnalyticMix.absorb MatrixHeat.half_time
AnalyticMix.absorb MatrixHeat.frameCost_pos
AnalyticMix.rough_bound Weyl.factorials_pos
AnalyticMix.field_comparison AnalyticMix.total_mass Turns.point_zero
AnalyticMix.total_mass Weyl.density_spec
AnalyticMix.part_mass MatrixHeat.term_summable
AnalyticMix.part_mass MatrixHeat.term_bound
AnalyticMix.part_mass Weyl.weight_bound
AnalyticMix.sector_mass AnalyticMix.mode_mass Weyl.vandermonde_product
AnalyticMix.mode_mass Weyl.character_origin
AnalyticMix.first_bound AnalyticMix.small_height
AnalyticMix.first_bound AnalyticMix.lift_bound AnalyticMix.slice AnalyticMix.embed_apply
AnalyticMix.lift_bound AnalyticMix.propagated AnalyticMix.boosted AnalyticMix.boundary AnalyticMix.real_barrier
AnalyticMix.propagated AnalyticMix.boost_norm
AnalyticMix.propagated AnalyticMix.real_barrier
AnalyticMix.boosted AnalyticMix.boost_norm
AnalyticMix.lift_bound AnalyticMix.embed_bound
AnalyticMix.first_bound AnalyticMix.early_smooth
AnalyticMix.first_bound AnalyticMix.early_real
RegularityStatement.main SmallRanks.classify_centered
RegularityStatement.main AnalyticMix.extension_iff AnalyticMix.no_extension AnalyticMix.punctured SmallRanks.approach
AnalyticMix.extension_iff AnalyticMix.infinite_limit AnalyticMix.decomposition AnalyticMix.at_pole AnalyticMix.diagonal_test AnalyticMix.diagonal_bounds CommonRay.Bounds.joint
AnalyticMix.infinite_limit AnalyticMix.pole_divergence AnalyticMix.divergent
AnalyticMix.pole_divergence AnalyticMix.punctured
AnalyticMix.pole_divergence AnalyticMix.early_measurable CommonRay.Bounds.joint
AnalyticMix.early_measurable CommonRay.kernel_bounds
AnalyticMix.pole_divergence AnalyticMix.short_iff
AnalyticMix.pole_divergence CommonRay.mixture_integrable
AnalyticMix.pole_divergence MatrixHeat.density_nonneg
AnalyticMix.pole_divergence Weyl.density_cont
AnalyticMix.pole_divergence AnalyticMix.diagonal_test AnalyticMix.early_measurable
AnalyticMix.diagonal_test MatrixHeat.density_pos
AnalyticMix.infinite_limit AnalyticMix.large_cont CommonRay.density_decay
AnalyticMix.large_cont CommonRay.Bounds.measurable
AnalyticMix.large_cont CommonRay.kernel_bounds
AnalyticMix.large_cont CommonRay.Admissible.moment
AnalyticMix.large_cont Weyl.density_cont
AnalyticMix.decomposition CommonRay.mixture_integrable
AnalyticMix.decomposition AnalyticMix.split CommonRay.Admissible.support
AnalyticMix.at_pole AnalyticMix.short_iff
AnalyticMix.at_pole AnalyticMix.tail_integrable CommonRay.density_decay
AnalyticMix.tail_integrable CommonRay.Admissible.moment
AnalyticMix.tail_integrable CommonRay.Bounds.measurable
AnalyticMix.tail_integrable CommonRay.kernel_bounds
AnalyticMix.at_pole CommonRay.Admissible.support
AnalyticMix.diagonal_bounds CommonRay.kernel_bounds
AnalyticMix.diagonal_bounds AnalyticMix.positive_bounds
AnalyticMix.diagonal_bounds MatrixHeat.leading_pos
AnalyticMix.diagonal_bounds MatrixHeat.diagonal_limit
AnalyticMix.diagonal_bounds MatrixHeat.density_pos
AnalyticMix.diagonal_bounds AnalyticMix.scale_cancel
AnalyticMix.extension_iff AnalyticMix.Extends.of_continuous
AnalyticMix.extension_iff AnalyticMix.finite_continuous AnalyticMix.decomposition
AnalyticMix.finite_continuous AnalyticMix.small_cont AnalyticMix.early_measurable
AnalyticMix.small_cont MatrixHeat.density_pos
AnalyticMix.small_cont SmallRanks.peak_strict
AnalyticMix.small_cont AnalyticMix.diagonal_test
AnalyticMix.small_cont Weyl.density_cont
AnalyticMix.finite_continuous AnalyticMix.large_cont
RegularityStatement.main AnalyticMix.finite_continuous
RegularityStatement.main AnalyticMix.finite_max AnalyticMix.integrable_everywhere AnalyticMix.centering_at_pole AnalyticMix.at_pole
AnalyticMix.finite_max CommonRay.negative_mean
AnalyticMix.finite_max CommonRay.Admissible.nonzero
AnalyticMix.finite_max CommonRay.Admissible.support
AnalyticMix.finite_max SmallRanks.peak_strict
AnalyticMix.integrable_everywhere SmallRanks.Centering.formula
RegularityStatement.main AnalyticMix.to_diagonal MatrixHeat.su_top_group
RegularityStatement.main AnalyticMix.infinite_limit
RegularityStatement.criterion AnalyticMix.along_iff
RegularityStatement.criterion SmallRanks.local_criterion
RegularityStatement.criterion CommonRay.Admissible.moment
RegularityStatement.atlas AnalyticMix.analytic_group
RegularityStatement.atlas AnalyticMix.inclusion
RegularityStatement.analytic AnalyticMix.translated
RegularityStatement.analytic AnalyticMix.centered
RegularityStatement.coordinate AnalyticMix.centered
RegularityStatement.order SmallRanks.classify_centered
RegularityStatement.absolute AnalyticMix.centering_at_pole
RegularityStatement.extension AnalyticMix.extension_iff
RegularityStatement.finite AnalyticMix.integrable_everywhere
RegularityStatement.finite AnalyticMix.finite_continuous
RegularityStatement.finite MatrixHeat.su_top_group
RegularityStatement.finite AnalyticMix.finite_max
RegularityStatement.closed_segments AnalyticMix.full_order SmallRanks.UnitInterval.away
RegularityStatement.closed_segments SmallRanks.classify_centered
RegularityStatement.closed_segments AnalyticMix.finite_max
RegularityStatement.divergence AnalyticMix.to_diagonal
RegularityStatement.divergence AnalyticMix.infinite_limit
RegularityStatement.mellin CommonRay.potential_int
RegularityStatement.mellin AnalyticMix.translated
RegularityStatement.mellin AnalyticMix.mellin_analytic AnalyticMix.centered
AnalyticMix.mellin_analytic AnalyticMix.power_centering CommonRay.power_admissible
AnalyticMix.power_centering CommonRay.power_integral
AnalyticMix.power_centering CommonRay.offset_measurable
AnalyticMix.mellin_analytic AnalyticMix.power_eq CommonRay.power_measurable
AnalyticMix.power_eq CommonRay.power_finite
AnalyticMix.power_eq CommonRay.power_ae
RegularityStatement.mellin SmallRanks.classify_power
RegularityStatement.threshold AnalyticMix.at_identity AnalyticMix.centering_at_pole
AnalyticMix.at_identity AnalyticMix.power_centering
AnalyticMix.at_identity AnalyticMix.power_test CommonRay.power_measurable
AnalyticMix.at_identity CommonRay.power_ae
AnalyticMix.at_identity CommonRay.power_measurable
AnalyticMix.at_identity CommonRay.power_finite
RegularityStatement.threshold AnalyticMix.mellin_extension AnalyticMix.no_extension
AnalyticMix.mellin_extension AnalyticMix.mellin_divergence AnalyticMix.infinite_limit
AnalyticMix.mellin_divergence AnalyticMix.power_centering
AnalyticMix.mellin_divergence AnalyticMix.power_test
AnalyticMix.mellin_divergence AnalyticMix.power_eq
AnalyticMix.mellin_extension AnalyticMix.Extends.of_continuous
AnalyticMix.mellin_extension AnalyticMix.mellin_continuous AnalyticMix.power_eq
AnalyticMix.mellin_continuous AnalyticMix.finite_continuous
AnalyticMix.mellin_continuous AnalyticMix.power_centering
AnalyticMix.mellin_continuous AnalyticMix.power_test
RegularityStatement.threshold AnalyticMix.mellin_continuous
RegularityStatement.threshold AnalyticMix.mellin_divergence
RegularityStatement.green RegularityStatement.mellin
RegularityStatement.green AnalyticMix.to_diagonal
RegularityStatement.green AnalyticMix.green_divergence AnalyticMix.mellin_divergence
"""
ROOTS = {
    "RegularityStatement.main",
    "RegularityStatement.criterion",
    "RegularityStatement.atlas",
    "RegularityStatement.analytic",
    "RegularityStatement.coordinate",
    "RegularityStatement.order",
    "RegularityStatement.absolute",
    "RegularityStatement.extension",
    "RegularityStatement.finite",
    "RegularityStatement.closed_segments",
    "RegularityStatement.divergence",
    "RegularityStatement.mellin",
    "RegularityStatement.threshold",
    "RegularityStatement.green",
    "DegreeStatement.main",
    "DegreeStatement.at_time",
    "DegreeStatement.any_solution",
    "DegreeStatement.times",
    "DegreeStatement.all_segments",
    "DegreeStatement.strict",
    "DegreeStatement.midpoint",
    "DegreeStatement.shape",
    "DegreeStatement.maximum",
    "DegreeStatement.diagonal",
    "DegreeStatement.convergence",
    "DegreeStatement.global_test",
    "DegreeStatement.maximal",
    "DegreeStatement.mixtures",
    "DegreeStatement.finite",
    "DegreeStatement.fractional",
    "DegreeStatement.green",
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
    if x.startswith(("FirstFootStatement.", "KernelStatement.", "MetricStatement.",
                     "CommonStatement.", "DegreeStatement.", "RegularityStatement.")):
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
    print(run("lake", "build", "AnalyticMix").strip().splitlines()[-1])
    edges = paths()
    groups = {"FirstFootStatement": [], "KernelStatement": [], "MetricStatement": [],
              "CommonStatement": [], "DegreeStatement": [], "RegularityStatement": []}
    for a, b in edges:
        reader = ("FirstFootStatement" if a.startswith("FirstFootStatement.") else
                  "RegularityStatement" if a.startswith(("RegularityStatement.", "AnalyticMix.")) else
                  "DegreeStatement" if a.startswith(("DegreeStatement.", "SmallRanks.")) else
                  "CommonStatement" if a.startswith(("CommonStatement.", "CommonRay.")) else
                  "MetricStatement" if a.startswith(("MetricStatement.", "MetricHeat.")) else
                  "KernelStatement")
        groups[reader].append((a, b))
    for reader, arrows in groups.items():
        inspect_reader(reader, arrows)
    print(f"All {len(edges)} direct proof references checked.")


if __name__ == "__main__":
    main()
