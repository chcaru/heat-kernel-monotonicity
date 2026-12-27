import MatrixHeat

open HeatKernel.FirstFoot

-- Adjoint
#print axioms MatrixHeat.turn_cancel
#print axioms MatrixHeat.turn_tangent
#print axioms MatrixHeat.turn_pairing
#print axioms MatrixHeat.turn_frame
#print axioms MatrixHeat.Cyclic.invariant
#print axioms MatrixHeat.Cyclic.square
#print axioms MatrixHeat.Cyclic.laplace
-- Approximation
#print axioms MatrixHeat.Waves.conjugate
#print axioms MatrixHeat.entry_mem
#print axioms MatrixHeat.separates
#print axioms MatrixHeat.approximate
-- AtIdentity
#print axioms MatrixHeat.haar_amgm
#print axioms MatrixHeat.at_identity
-- Block
#print axioms MatrixHeat.block_heat
#print axioms MatrixHeat.laplace_add
#print axioms MatrixHeat.laplace_zero
#print axioms MatrixHeat.laplace_mul
#print axioms MatrixHeat.laplace_sum
#print axioms MatrixHeat.field_heat
-- Center
#print axioms MatrixHeat.entry_step
#print axioms MatrixHeat.entry_vanish
#print axioms MatrixHeat.entry_diagonal
#print axioms MatrixHeat.unmoved
-- Compact
#print axioms MatrixHeat.su_compact
-- Companion
#print axioms MatrixHeat.companion_mul
#print axioms MatrixHeat.chi_mul
#print axioms MatrixHeat.evals_det
#print axioms MatrixHeat.companion_lead
#print axioms MatrixHeat.companion_evals
#print axioms MatrixHeat.evals_power
#print axioms MatrixHeat.chi_clear
-- Concentrate
#print axioms MatrixHeat.compact_control
#print axioms MatrixHeat.concentrate
-- Curve
#print axioms MatrixHeat.curve
#print axioms MatrixHeat.block_smooth
#print axioms MatrixHeat.weight_derivative
#print axioms MatrixHeat.block_time
#print axioms MatrixHeat.block_square
-- Dense
#print axioms MatrixHeat.Invariant.perm
#print axioms MatrixHeat.norm_average
#print axioms MatrixHeat.dense
-- Diagonal
#print axioms MatrixHeat.leading_pos
#print axioms MatrixHeat.dimension_count
#print axioms MatrixHeat.scale_product
#print axioms MatrixHeat.diagonal_identity
#print axioms MatrixHeat.diagonal_limit
-- Differentiation
#print axioms MatrixHeat.haar_deriv
#print axioms MatrixHeat.Along.mean_zero
-- Dual
#print axioms MatrixHeat.dual_deriv
#print axioms MatrixHeat.dual_eq
-- Eigen
#print axioms MatrixHeat.chi_real_smooth
#print axioms MatrixHeat.alt_eigen
#print axioms MatrixHeat.chi_eigen_point
#print axioms MatrixHeat.chi_eigen
-- Entry
#print axioms MatrixHeat.envelope_nonneg
#print axioms MatrixHeat.envelope_sum
#print axioms MatrixHeat.entry_bound
-- Equation
#print axioms MatrixHeat.Regular.cont
#print axioms MatrixHeat.operator_lift
#print axioms MatrixHeat.regular_green
#print axioms MatrixHeat.equation
-- Evaluation
#print axioms MatrixHeat.chi_conjugate
#print axioms MatrixHeat.chi_point
#print axioms MatrixHeat.chi_coordinates
#print axioms MatrixHeat.chi_id
-- Expectation
#print axioms MatrixHeat.regular_rate
#print axioms MatrixHeat.average_deriv
#print axioms MatrixHeat.average_le
-- Exponential
#print axioms MatrixHeat.exponential_bound
#print axioms MatrixHeat.tilt_average
-- Finite
#print axioms MatrixHeat.Test.smooth
#print axioms MatrixHeat.Test.cyclic
#print axioms MatrixHeat.evolve_solution
#print axioms MatrixHeat.Test.solves
#print axioms MatrixHeat.Test.nonneg
#print axioms MatrixHeat.Test.initial
-- Flow
#print axioms MatrixHeat.joint_smooth
#print axioms MatrixHeat.extend
#print axioms MatrixHeat.field_time
#print axioms MatrixHeat.insert_cont
#print axioms MatrixHeat.field_flow
#print axioms MatrixHeat.classical
-- Fundamental
#print axioms MatrixHeat.fundamental
#print axioms MatrixHeat.Equation.uniform
-- Gaussian
#print axioms MatrixHeat.shift_gap
#print axioms MatrixHeat.gaussian
#print axioms MatrixHeat.gaussian_time
-- Green
#print axioms MatrixHeat.mean_laplace
#print axioms MatrixHeat.laplace_pair
#print axioms MatrixHeat.green
#print axioms MatrixHeat.energy
-- Growth
#print axioms MatrixHeat.gauge_cont
#print axioms MatrixHeat.one_le_gauge
#print axioms MatrixHeat.entry_le_gauge
#print axioms MatrixHeat.power_le
#print axioms MatrixHeat.chi_bound
#print axioms MatrixHeat.weighted_growth
-- Haar
#print axioms MatrixHeat.haar_integrable
-- Harmonic
#print axioms MatrixHeat.log_exists
#print axioms MatrixHeat.harmonic_diff
#print axioms MatrixHeat.harmonic_constant
-- Integration
#print axioms MatrixHeat.jacobian_nonneg
#print axioms MatrixHeat.jacobian_cont
#print axioms MatrixHeat.jacobian_mass
#print axioms MatrixHeat.jacobian_int
#print axioms MatrixHeat.diagonalMean_const
#print axioms MatrixHeat.diagonalMean_mode
#print axioms MatrixHeat.haar_mode
#print axioms MatrixHeat.Test.integrate
-- Lengths
#print axioms MatrixHeat.translated_length
#print axioms MatrixHeat.least_segment
#print axioms MatrixHeat.distance_segment
#print axioms MatrixHeat.arc_start
#print axioms MatrixHeat.arc_distance
-- LiftEstimate
#print axioms MatrixHeat.major_sum
#print axioms MatrixHeat.major_nonneg
#print axioms MatrixHeat.major_bound
#print axioms MatrixHeat.lift_cost
#print axioms MatrixHeat.lift_bound
-- LiftSum
#print axioms MatrixHeat.remainder_bound
#print axioms MatrixHeat.remainder_limit
#print axioms MatrixHeat.level_limit
#print axioms MatrixHeat.wrap_limit
-- Line
#print axioms MatrixHeat.LocalSeries.diff
#print axioms MatrixHeat.LocalSeries.real_deriv
#print axioms MatrixHeat.LocalSeries.real_second
-- Linearity
#print axioms MatrixHeat.trajectory_smooth
#print axioms MatrixHeat.square_lin
#print axioms MatrixHeat.laplace_lin
#print axioms MatrixHeat.second_lin
#print axioms MatrixHeat.radial_lin
-- Localized
#print axioms MatrixHeat.rho_perm
#print axioms MatrixHeat.sym_sample
#print axioms MatrixHeat.peak_test
-- Maximum
#print axioms MatrixHeat.Solution.nonneg
-- Minimum
#print axioms MatrixHeat.re_deriv
#print axioms MatrixHeat.time_min
#print axioms MatrixHeat.curve_min
#print axioms MatrixHeat.laplace_min
-- Normal
#print axioms MatrixHeat.smaller_bound
#print axioms MatrixHeat.normal_sum
-- Orthogonality
#print axioms MatrixHeat.relative_stair
#print axioms MatrixHeat.delta_coeff
#print axioms MatrixHeat.delta_orthogonal
#print axioms MatrixHeat.delta_zero
#print axioms MatrixHeat.delta_pair
#print axioms MatrixHeat.delta_mass
-- Paired
#print axioms MatrixHeat.partner_growth
#print axioms MatrixHeat.paired_value
#print axioms MatrixHeat.paired_sum
#print axioms MatrixHeat.paired_bound
-- Pole
#print axioms MatrixHeat.gap_cont
#print axioms MatrixHeat.gap_class
#print axioms MatrixHeat.gap_diag
#print axioms MatrixHeat.gap_nonneg
#print axioms MatrixHeat.gap_zero
#print axioms MatrixHeat.jacobian_density
#print axioms MatrixHeat.haar_mass
#print axioms MatrixHeat.gap_limit
#print axioms MatrixHeat.haar_source
-- Positive
#print axioms MatrixHeat.peak_detect
#print axioms MatrixHeat.rho_nonneg
#print axioms MatrixHeat.density_nonneg
-- Radial
#print axioms MatrixHeat.Cyclic.class_eq
#print axioms MatrixHeat.Cyclic.component
#print axioms MatrixHeat.Cyclic.radial
#print axioms MatrixHeat.diagonal_extension
-- Rapid
#print axioms MatrixHeat.damped_limit
#print axioms MatrixHeat.damped_diagonal
#print axioms MatrixHeat.half_time
#print axioms MatrixHeat.rapid
#print axioms MatrixHeat.off_pole
-- Reproduction
#print axioms MatrixHeat.Fundamental.dual_limit
#print axioms MatrixHeat.Fundamental.reproduce
-- Sample
#print axioms MatrixHeat.rho_cont
#print axioms MatrixHeat.chart_rho
#print axioms MatrixHeat.weight_real
#print axioms MatrixHeat.sample_mode
#print axioms MatrixHeat.sample_add
#print axioms MatrixHeat.sample_mul
-- Series
#print axioms MatrixHeat.neighborhood
#print axioms MatrixHeat.term_summable
#print axioms MatrixHeat.part_smooth
#print axioms MatrixHeat.kernel_smooth
#print axioms MatrixHeat.field_smooth
#print axioms MatrixHeat.field_value
-- Shifted
#print axioms MatrixHeat.shifted_integral
#print axioms MatrixHeat.shifted_bound
-- Joint
#print axioms MatrixHeat.spaceTime_smooth
#print axioms MatrixHeat.spaceTime_value
#print axioms MatrixHeat.paired_limit
#print axioms MatrixHeat.off_diagonal
-- Smooth
#print axioms MatrixHeat.entry_smooth
#print axioms MatrixHeat.det_smooth
#print axioms MatrixHeat.coeff_smooth
#print axioms MatrixHeat.companion_smooth
#print axioms MatrixHeat.power_smooth
#print axioms MatrixHeat.chi_smooth
-- Source
#print axioms MatrixHeat.phase_limit
#print axioms MatrixHeat.point_source
-- Spread
#print axioms MatrixHeat.spread_cont
#print axioms MatrixHeat.spread_nonneg
#print axioms MatrixHeat.spread_zero
#print axioms MatrixHeat.spread_perm
#print axioms MatrixHeat.spread_waves
#print axioms MatrixHeat.spread_mode
#print axioms MatrixHeat.law_cont
#print axioms MatrixHeat.law_nonneg
#print axioms MatrixHeat.law_mass
#print axioms MatrixHeat.sample_law
#print axioms MatrixHeat.spread_limit
-- Strict
#print axioms MatrixHeat.analytic_path
#print axioms MatrixHeat.nonzero_somewhere
#print axioms MatrixHeat.product_zero
#print axioms MatrixHeat.density_pos
-- Symmetric
#print axioms MatrixHeat.sym_cont
#print axioms MatrixHeat.Waves.alternate
#print axioms MatrixHeat.sign_square
#print axioms MatrixHeat.Waves.symmetrize
#print axioms MatrixHeat.Waves.realize
-- Terms
#print axioms MatrixHeat.damp_real
#print axioms MatrixHeat.norm_damp
#print axioms MatrixHeat.term_smooth
#print axioms MatrixHeat.term_bound
-- Tilt
#print axioms MatrixHeat.tilt_regular
#print axioms MatrixHeat.tilt_pos
#print axioms MatrixHeat.tilt_one
#print axioms MatrixHeat.project_deriv
#print axioms MatrixHeat.tilt_deriv
#print axioms MatrixHeat.tilt_square
-- TiltBound
#print axioms MatrixHeat.directionCost_pos
#print axioms MatrixHeat.frameCost_pos
#print axioms MatrixHeat.project_bound
#print axioms MatrixHeat.tilt_bound
-- Trace
#print axioms MatrixHeat.adjTrace
#print axioms MatrixHeat.speed_star
#print axioms MatrixHeat.speed_scale
#print axioms MatrixHeat.trace_square
#print axioms MatrixHeat.cauchy
#print axioms MatrixHeat.speed_gap
-- Translation
#print axioms MatrixHeat.rate_translate
#print axioms MatrixHeat.Equation.translate
#print axioms MatrixHeat.Equation.rate_cont
#print axioms MatrixHeat.balance
-- TwoPoint
#print axioms MatrixHeat.heat_from
#print axioms MatrixHeat.From.unique
#print axioms MatrixHeat.heat_pos
#print axioms MatrixHeat.heat_symm
#print axioms MatrixHeat.heat_mass
#print axioms MatrixHeat.heat_convolution
-- Uniqueness
#print axioms MatrixHeat.Fundamental.reflection
#print axioms MatrixHeat.Fundamental.unique
#print axioms MatrixHeat.inversion
#print axioms MatrixHeat.product
#print axioms MatrixHeat.semigroup
-- Varying
#print axioms MatrixHeat.moving
#print axioms MatrixHeat.varying
-- Velocity
#print axioms MatrixHeat.diff_cont
#print axioms MatrixHeat.along_diff
#print axioms MatrixHeat.along_square
#print axioms MatrixHeat.Along.mul
#print axioms MatrixHeat.Along.conjugate
#print axioms MatrixHeat.integral_square
#print axioms MatrixHeat.parts
-- Waves
#print axioms MatrixHeat.Waves.cont
#print axioms MatrixHeat.Waves.one
#print axioms MatrixHeat.Waves.sum
#print axioms MatrixHeat.Waves.shift
#print axioms MatrixHeat.Waves.mul
#print axioms MatrixHeat.Waves.pow
#print axioms MatrixHeat.den_waves
#print axioms MatrixHeat.peak_waves
-- WeylFormula
#print axioms MatrixHeat.near_diagonal
#print axioms MatrixHeat.near_haar
#print axioms MatrixHeat.weyl
#print axioms MatrixHeat.weyl_real
-- MatrixHeat
#print axioms MatrixHeat.rise
#print axioms MatrixHeat.obstruction
#print axioms MatrixHeat.main
