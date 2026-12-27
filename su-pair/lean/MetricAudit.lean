import MetricHeat

open HeatKernel.FirstFoot

-- Arc
#print axioms MetricHeat.speed_scale
#print axioms MetricHeat.arc_deriv
#print axioms MetricHeat.arc_unit
#print axioms MetricHeat.Axes.smoothArc
#print axioms MetricHeat.Axes.speedArc

-- Atlas
#print axioms MetricHeat.Axes.metric_posDef
#print axioms MetricHeat.Axes.transition
#print axioms MetricHeat.Axes.manifold
#print axioms MetricHeat.Axes.contMDiff_iff
#print axioms MetricHeat.Axes.regular_atlas
#print axioms MetricHeat.Axes.inclusion

-- Axes
#print axioms MetricHeat.speed_zero
#print axioms MetricHeat.pairing_self
#print axioms MetricHeat.real_basis
#print axioms MetricHeat.axes_exist

-- Chain
#print axioms MetricHeat.Axes.chain
#print axioms MetricHeat.Axes.smoothPatch

-- Chart
#print axioms MetricHeat.Axes.patch_val
#print axioms MetricHeat.Axes.patch_zero
#print axioms MetricHeat.Axes.patch_line
#print axioms MetricHeat.Axes.patch_smooth
#print axioms MetricHeat.Axes.patch_continuous
#print axioms MetricHeat.left_unit
#print axioms MetricHeat.right_unit
#print axioms MetricHeat.localCoord_center
#print axioms MetricHeat.localCoord_smooth
#print axioms MetricHeat.Axes.read_patch
#print axioms MetricHeat.Axes.write_coord

-- Closed
#print axioms MetricHeat.speed_continuous
#print axioms MetricHeat.velocity
#print axioms MetricHeat.closedSpeed
#print axioms MetricHeat.closedLength

-- Coefficients
#print axioms MetricHeat.mix_apply
#print axioms MetricHeat.mix_direction
#print axioms MetricHeat.Axes.mix_tangent
#print axioms MetricHeat.Axes.readOff_mix
#print axioms MetricHeat.Axes.mix_readOff

-- Coordinates
#print axioms MetricHeat.Axes.inner
#print axioms MetricHeat.Axes.metric_eq
#print axioms MetricHeat.Axes.enorm_deriv

-- Density
#print axioms MetricHeat.det_diff
#print axioms MetricHeat.inv_diff
#print axioms MetricHeat.deriv_even
#print axioms MetricHeat.densityInv_one
#print axioms MetricHeat.densityInv_deriv

-- Dimension
#print axioms MetricHeat.parseval
#print axioms MetricHeat.frame_totals
#print axioms MetricHeat.diagonal_size
#print axioms MetricHeat.norm_pair
#print axioms MetricHeat.off_sum
#print axioms MetricHeat.canonical_total
#print axioms MetricHeat.Axes.dimension
#print axioms MetricHeat.coordinates_exist

-- Distance
#print axioms MetricHeat.Axes.arcLength
#print axioms MetricHeat.Axes.arcEDist

-- EMetric
#print axioms MetricHeat.Axes.continuousMetric
#print axioms MetricHeat.Axes.isRiemannian
#print axioms MetricHeat.Axes.standardDistance

-- Equation
#print axioms MetricHeat.Kernel.in_frame
#print axioms MetricHeat.in_coordinates
#print axioms MetricHeat.kernel_iff
#print axioms MetricHeat.intrinsic_heat
#print axioms MetricHeat.Kernel.unique
#print axioms MetricHeat.Kernel.independent
#print axioms MetricHeat.intrinsic_rise

-- Extension
#print axioms MetricHeat.two_le_smooth
#print axioms MetricHeat.Axes.regular_of_extension
#print axioms MetricHeat.Axes.Regular.local_extension
#print axioms MetricHeat.glue_extension
#print axioms MetricHeat.Axes.regular_iff

-- Gram
#print axioms MetricHeat.dot_swap
#print axioms MetricHeat.dot_combine
#print axioms MetricHeat.resolve
#print axioms MetricHeat.Axes.velocity_formula
#print axioms MetricHeat.Axes.velocity_norm
#print axioms MetricHeat.Axes.nonneg
#print axioms MetricHeat.Axes.positive

-- Group
#print axioms MetricHeat.Axes.from_ambient
#print axioms MetricHeat.Axes.lie

-- Invariant
#print axioms MetricHeat.dot_right
#print axioms MetricHeat.Axes.natural
#print axioms MetricHeat.Axes.restrict
#print axioms MetricHeat.Axes.left
#print axioms MetricHeat.Axes.right

-- Isometry
#print axioms MetricHeat.Axes.compatible
#print axioms MetricHeat.Axes.isometry

-- Laplacian
#print axioms MetricHeat.Axes.component
#print axioms MetricHeat.Axes.contract
#print axioms MetricHeat.Axes.beltrami_eq
#print axioms MetricHeat.Axes.all_frames

-- Logarithm
#print axioms MetricHeat.exp_smooth
#print axioms MetricHeat.exp_strict
#print axioms MetricHeat.log_near_zero
#print axioms MetricHeat.exp_near_one
#print axioms MetricHeat.log_one
#print axioms MetricHeat.log_smooth
#print axioms MetricHeat.skew_det
#print axioms MetricHeat.small_skew
#print axioms MetricHeat.log_tangent

-- Metric
#print axioms MetricHeat.dot_self
#print axioms MetricHeat.dot_left
#print axioms MetricHeat.dot_adjoint
#print axioms MetricHeat.dot_tangent
#print axioms MetricHeat.Axes.metric_center
#print axioms MetricHeat.Axes.metric_translate
#print axioms MetricHeat.Axes.metric_even
#print axioms MetricHeat.Axes.metric_diff
#print axioms MetricHeat.Axes.det_positive
#print axioms MetricHeat.Axes.flux_derivative

-- Neighborhood
#print axioms MetricHeat.log_analytic
#print axioms MetricHeat.coord_analytic
#print axioms MetricHeat.Axes.base_mem
#print axioms MetricHeat.Axes.origin_mem
#print axioms MetricHeat.Axes.nearBase_spec
#print axioms MetricHeat.Axes.nearOrigin_spec
#print axioms MetricHeat.Axes.coord_continuous
#print axioms MetricHeat.Axes.center_mem

-- Partials
#print axioms MetricHeat.slope_along
#print axioms MetricHeat.slope_complex

-- Path
#print axioms MetricHeat.Axes.ambientPath
#print axioms MetricHeat.Axes.path_eq
#print axioms MetricHeat.Axes.distance_le

-- Pullback
#print axioms MetricHeat.smooth_flip
#print axioms MetricHeat.smooth_gram
#print axioms MetricHeat.smooth_pull

-- Push
#print axioms MetricHeat.dotL_apply
#print axioms MetricHeat.Axes.push
#print axioms MetricHeat.Axes.push_norm
#print axioms MetricHeat.sum_squares_pos
#print axioms MetricHeat.bounded_squares

-- Riemann
#print axioms MetricHeat.Axes.pull_self

-- Space
#print axioms MetricHeat.Axes.join
#print axioms MetricHeat.Axes.finite
#print axioms MetricHeat.Axes.distance

-- Velocity
#print axioms MetricHeat.axis_derivative
#print axioms MetricHeat.Axes.column_derivative
#print axioms MetricHeat.Axes.column_center
#print axioms MetricHeat.Axes.column_translate
#print axioms MetricHeat.Axes.patch_adjoint
#print axioms MetricHeat.Axes.column_adjoint
#print axioms MetricHeat.Axes.column_diff

-- MetricHeat
#print axioms MetricHeat.rise
#print axioms MetricHeat.Rising.failure
#print axioms MetricHeat.failure
#print axioms MetricHeat.main
