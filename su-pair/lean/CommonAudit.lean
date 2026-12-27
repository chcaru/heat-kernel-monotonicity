import CommonRay

open HeatKernel.FirstFoot

-- Adapt
#print axioms CommonRay.perpendicular_apply
#print axioms CommonRay.perpendicular_tangent
#print axioms CommonRay.perpendicular_pair
#print axioms CommonRay.adapted_frame
#print axioms CommonRay.unit_projection

-- Arc
#print axioms CommonRay.rescale
#print axioms CommonRay.mono
#print axioms CommonRay.common

-- Bounds
#print axioms CommonRay.guardTerm_nonneg
#print axioms CommonRay.guardTerm_sum
#print axioms CommonRay.guard_bound
#print axioms CommonRay.table_sum
#print axioms CommonRay.table_nonneg
#print axioms CommonRay.table_bound

-- Conjugation
#print axioms CommonRay.turn_group
#print axioms CommonRay.turn_length
#print axioms CommonRay.turn_ray
#print axioms CommonRay.turn_minimizing

-- Control
#print axioms CommonRay.envelope_pos
#print axioms CommonRay.kernel_bounds
#print axioms CommonRay.derivative_bounds
#print axioms CommonRay.Bounds.initial
#print axioms CommonRay.Bounds.middle
#print axioms CommonRay.Bounds.control

-- Coordinates
#print axioms CommonRay.short_box
#print axioms CommonRay.short_shift
#print axioms CommonRay.width_difference
#print axioms CommonRay.has_width
#print axioms CommonRay.log_coordinates

-- Criterion
#print axioms CommonRay.pair_forces
#print axioms CommonRay.shared_forces
#print axioms CommonRay.infimum
#print axioms CommonRay.criterion
#print axioms CommonRay.pair_criterion

-- CurvatureDecay
#print axioms CommonRay.haar_square
#print axioms CommonRay.cost_nonnegative
#print axioms CommonRay.curvature_sq
#print axioms CommonRay.curvature

-- Decay
#print axioms CommonRay.error_bound
#print axioms CommonRay.error_rate
#print axioms CommonRay.upper_level
#print axioms CommonRay.tail_level

-- Differences
#print axioms CommonRay.cyclic
#print axioms CommonRay.overlap
#print axioms CommonRay.overlap_sum
#print axioms CommonRay.differences
#print axioms CommonRay.half_convex

-- Directions
#print axioms CommonRay.first
#print axioms CommonRay.second
#print axioms CommonRay.ray_start
#print axioms CommonRay.ray_product
#print axioms CommonRay.ray_neg
#print axioms CommonRay.peak_bending
#print axioms CommonRay.bending_upper

-- Dyadic
#print axioms CommonRay.dyadic
#print axioms CommonRay.diagonal_rate

-- EarlyCurvature
#print axioms CommonRay.early_curvature
#print axioms CommonRay.below_curvature
#print axioms CommonRay.local_upper
#print axioms CommonRay.axis_early

-- EdgeLine
#print axioms CommonRay.axis_tangent
#print axioms CommonRay.edge_tangent
#print axioms CommonRay.endpoint_val
#print axioms CommonRay.endpoint_cont
#print axioms CommonRay.minimal_edge
#print axioms CommonRay.endpoint_ne
#print axioms CommonRay.lift_line
#print axioms CommonRay.endpoint_line

-- Eigen
#print axioms CommonRay.eigen_zero_mean
#print axioms CommonRay.pairing_eigen
#print axioms CommonRay.multiplier

-- Families
#print axioms CommonRay.countable
#print axioms CommonRay.finite_pairs

-- FarCurvature
#print axioms CommonRay.axis_affine
#print axioms CommonRay.axis_cont
#print axioms CommonRay.axis_cost
#print axioms CommonRay.rate_from
#print axioms CommonRay.axis_rate
#print axioms CommonRay.axis_far

-- FarTest
#print axioms CommonRay.far_test

-- Fractional
#print axioms CommonRay.potential_int
#print axioms CommonRay.potential_eq
#print axioms CommonRay.fractional
#print axioms CommonRay.green_integral

-- Frequency
#print axioms CommonRay.spread
#print axioms CommonRay.translate
#print axioms CommonRay.strict_level
#print axioms CommonRay.stair_val
#print axioms CommonRay.prefix_sum
#print axioms CommonRay.step_energy
#print axioms CommonRay.step_min

-- Fubini
#print axioms CommonRay.power_formula
#print axioms CommonRay.paired_potential
#print axioms CommonRay.potential_mean

-- Gradient
#print axioms CommonRay.slope_sq
#print axioms CommonRay.gradient

-- Green
#print axioms CommonRay.pairing_source
#print axioms CommonRay.pairing_limit
#print axioms CommonRay.pairing_int
#print axioms CommonRay.green

-- Growth
#print axioms CommonRay.integral_grows
#print axioms CommonRay.zoom_pair
#print axioms CommonRay.propagate

-- Guard
#print axioms CommonRay.compare_fast
#print axioms CommonRay.guard

-- Hessian
#print axioms CommonRay.unit_bending
#print axioms CommonRay.bending_scale
#print axioms CommonRay.hessian

-- Intrinsic
#print axioms CommonRay.arc_midpoint
#print axioms CommonRay.intrinsic
#print axioms CommonRay.midpoints

-- Large
#print axioms CommonRay.convert_scale
#print axioms CommonRay.density_decay
#print axioms CommonRay.velocity_decay

-- Limit
#print axioms CommonRay.projection_bounds
#print axioms CommonRay.projection_center
#print axioms CommonRay.lift_cosine
#print axioms CommonRay.cosine_slope
#print axioms CommonRay.infinity_edge
#print axioms CommonRay.by_finite
#print axioms CommonRay.radial_identity

-- Local
#print axioms CommonRay.level_asymptotic
#print axioms CommonRay.zoom_pos
#print axioms CommonRay.short_identity
#print axioms CommonRay.scaled_limit
#print axioms CommonRay.upper
#print axioms CommonRay.interior_limit
#print axioms CommonRay.leading_ne
#print axioms CommonRay.local_lower

-- LocalDecay
#print axioms CommonRay.damp_pos
#print axioms CommonRay.damp_double
#print axioms CommonRay.damped_heat
#print axioms CommonRay.early_heat
#print axioms CommonRay.early_velocity

-- Matrix
#print axioms CommonRay.density_ray
#print axioms CommonRay.lift_cost
#print axioms CommonRay.lifted
#print axioms CommonRay.matrix_bound

-- Maximal
#print axioms CommonRay.maximal

-- Measure
#print axioms CommonRay.envelope_measurable
#print axioms CommonRay.damp_le_power
#print axioms CommonRay.Admissible.of_moment
#print axioms CommonRay.offset_measurable
#print axioms CommonRay.Bounds.measurable
#print axioms CommonRay.Bounds.majorant
#print axioms CommonRay.Bounds.integrable
#print axioms CommonRay.Bounds.average_cont
#print axioms CommonRay.negative_mean

-- Midpoint
#print axioms CommonRay.cost_small
#print axioms CommonRay.local_minimal
#print axioms CommonRay.lower_ball
#print axioms CommonRay.lower_twice
#print axioms CommonRay.lower_everywhere
#print axioms CommonRay.lower_rate
#print axioms CommonRay.upper_rate

-- Minimum
#print axioms CommonRay.sorted
#print axioms CommonRay.excess
#print axioms CommonRay.step_anti
#print axioms CommonRay.split_excess
#print axioms CommonRay.classes

-- Mixture
#print axioms CommonRay.mixture_integrable
#print axioms CommonRay.mixture_cont
#print axioms CommonRay.speed_integrable
#print axioms CommonRay.mean_cont
#print axioms CommonRay.ray_cont
#print axioms CommonRay.mixture_deriv

-- MixWedge
#print axioms CommonRay.mean_rate
#print axioms CommonRay.mean_loss
#print axioms CommonRay.mix_terminal

-- Modes
#print axioms CommonRay.shift_mode
#print axioms CommonRay.cosine_zero
#print axioms CommonRay.step_mode
#print axioms CommonRay.gap_pos
#print axioms CommonRay.modes
#print axioms CommonRay.low_constant
#print axioms CommonRay.at_gap
#print axioms CommonRay.sample

-- NearZero
#print axioms CommonRay.distance_test
#print axioms CommonRay.near_zero_test

-- Newton
#print axioms CommonRay.linear_nonzero
#print axioms CommonRay.actual_wall
#print axioms CommonRay.linear_initial
#print axioms CommonRay.principal_initial
#print axioms CommonRay.principal_expansion
#print axioms CommonRay.principal_jet
#print axioms CommonRay.principal_transform
#print axioms CommonRay.amplitude_ne
#print axioms CommonRay.principal_det

-- Offsets
#print axioms CommonRay.Increases.affine
#print axioms CommonRay.weight_measurable
#print axioms CommonRay.weight_unit
#print axioms CommonRay.center_int
#print axioms CommonRay.centered
#print axioms CommonRay.finite_admissible
#print axioms CommonRay.finite_mixture

-- Overlap
#print axioms CommonRay.speed_cont
#print axioms CommonRay.correlation
#print axioms CommonRay.shifted_first
#print axioms CommonRay.shifted_second

-- Pairing
#print axioms CommonRay.paired_cont
#print axioms CommonRay.paired_slice
#print axioms CommonRay.paired_bound
#print axioms CommonRay.paired_integrable

-- Plot
#print axioms CommonRay.lift_smooth
#print axioms CommonRay.plot_smooth
#print axioms CommonRay.rate_cont
#print axioms CommonRay.directional
#print axioms CommonRay.edge_cont
#print axioms CommonRay.radial_cont
#print axioms CommonRay.edge_deriv
#print axioms CommonRay.radial_deriv

-- Positive
#print axioms CommonRay.near_end
#print axioms CommonRay.increasing_arc
#print axioms CommonRay.positive_edge
#print axioms CommonRay.positive

-- Power
#print axioms CommonRay.rayVolume_ne
#print axioms CommonRay.rayVolume_pos
#print axioms CommonRay.power_measurable
#print axioms CommonRay.power_finite
#print axioms CommonRay.power_nonzero
#print axioms CommonRay.power_ae
#print axioms CommonRay.weight_le
#print axioms CommonRay.power_integral
#print axioms CommonRay.power_admissible

-- Rapid
#print axioms CommonRay.slow_diagonal
#print axioms CommonRay.gradient_rapid
#print axioms CommonRay.velocity_joint
#print axioms CommonRay.velocity_cont

-- Schedule
#print axioms CommonRay.Terminal.single
#print axioms CommonRay.schedule_times
#print axioms CommonRay.schedule_mixture
#print axioms CommonRay.schedule_finite
#print axioms CommonRay.schedule_fractional

-- Selection
#print axioms CommonRay.finite_edge
#print axioms CommonRay.strict_edge
#print axioms CommonRay.uniform_lower
#print axioms CommonRay.select_endpoint
#print axioms CommonRay.select_interval

-- Series
#print axioms CommonRay.approaching
#print axioms CommonRay.Terminal.works
#print axioms CommonRay.spacing_pos
#print axioms CommonRay.spacing_limit
#print axioms CommonRay.Terminal.rational

-- Signs
#print axioms CommonRay.edge_velocity
#print axioms CommonRay.axis_velocity
#print axioms CommonRay.mean_identity
#print axioms CommonRay.mean_foot
#print axioms CommonRay.mean_endpoint

-- Straight
#print axioms CommonRay.onAxis_ne
#print axioms CommonRay.axis_segment
#print axioms CommonRay.rational_segment

-- Strip
#print axioms CommonRay.onAxis_val
#print axioms CommonRay.onAxis_cont
#print axioms CommonRay.strip
#print axioms CommonRay.loss

-- Test
#print axioms CommonRay.beltrami_cont
#print axioms CommonRay.beltrami_zero_mean
#print axioms CommonRay.pairing_sub
#print axioms CommonRay.pairing_deriv

-- Time
#print axioms CommonRay.either
#print axioms CommonRay.shade_cont
#print axioms CommonRay.shade_small
#print axioms CommonRay.scale_mode
#print axioms CommonRay.infinity_mode
#print axioms CommonRay.coeff_nonneg
#print axioms CommonRay.coefficient_sum
#print axioms CommonRay.multiplicity_pos

-- TimeWedge
#print axioms CommonRay.endpoint_rate
#print axioms CommonRay.time_terminal

-- Trace
#print axioms CommonRay.wave_spike
#print axioms CommonRay.alternate_spikes
#print axioms CommonRay.vanish
#print axioms CommonRay.shift_alt
#print axioms CommonRay.first_alt
#print axioms CommonRay.last_alt
#print axioms CommonRay.clear_extension
#print axioms CommonRay.character_shift
#print axioms CommonRay.trace_cont
#print axioms CommonRay.first_character
#print axioms CommonRay.last_character
#print axioms CommonRay.real_trace
#print axioms CommonRay.step_dimension

-- Transfers
#print axioms CommonRay.Terminal.affine
#print axioms CommonRay.raw_terminal
#print axioms CommonRay.potential_terminal

-- Uniform
#print axioms CommonRay.sector_sum
#print axioms CommonRay.sum_regular
#print axioms CommonRay.family_deriv
#print axioms CommonRay.linear_cont

-- UniformValue
#print axioms CommonRay.sector_cont
#print axioms CommonRay.group_cont
#print axioms CommonRay.group_eq
#print axioms CommonRay.group_difference
#print axioms CommonRay.compact_bound

-- UniformVelocity
#print axioms CommonRay.groupDiff_cont
#print axioms CommonRay.groupDiff_deriv
#print axioms CommonRay.groupDiff_eq

-- Values
#print axioms CommonRay.by_sector
#print axioms CommonRay.by_diff
#print axioms CommonRay.flat_limit
#print axioms CommonRay.flat_heat
#print axioms CommonRay.factor_pos
#print axioms CommonRay.flat_difference

-- Varadhan
#print axioms CommonRay.varadhan
#print axioms CommonRay.earlier
#print axioms CommonRay.ordered_pair

-- Wall
#print axioms CommonRay.trace_ray
#print axioms CommonRay.finite_agrees
#print axioms CommonRay.from_left
#print axioms CommonRay.at_wall
#print axioms CommonRay.at_edge
#print axioms CommonRay.finite_identity

-- Wedge
#print axioms CommonRay.triangular
